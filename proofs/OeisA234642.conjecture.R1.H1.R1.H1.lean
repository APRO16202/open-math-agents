import OMAReductions.R_OeisA234642_conjecture_R1_H1_R1
import Mathlib

open OeisA234642 in
theorem OMA.solution : OMA.R_OeisA234642_conjecture_R1_H1_R1.H1 := by
  intro m hm hpp
  rcases hpp with rfl | hpp
  · exact ⟨3, by decide, show 0 < Nat.totient 3 ∧ 3 % Nat.totient 3 = 1 by decide⟩
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ] at hm
    exact (Nat.not_even_iff_odd.mpr hm) (even_two.mul_left _)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  refine ⟨p ^ (k + 1), hodd.pow, ?_⟩
  have htot : (p ^ (k + 1)).totient = p ^ k * (p - 1) := Nat.totient_prime_pow_succ hp k
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hlt : p ^ k < p ^ k * (p - 1) := by
    calc p ^ k = p ^ k * 1 := (mul_one _).symm
      _ < p ^ k * (p - 1) := Nat.mul_lt_mul_of_pos_left (by omega) hpk
  refine ⟨by rw [htot]; omega, ?_⟩
  rw [htot]
  have hsplit : p ^ (k + 1) = p ^ k * (p - 1) + p ^ k := by
    rw [pow_succ]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp [mul_add]
  rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
