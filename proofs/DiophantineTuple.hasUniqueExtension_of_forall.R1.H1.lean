import OMAReductions.R_DiophantineTuple_hasUniqueExtension_of_forall_R1
import Mathlib

open DiophantineTuple in
theorem OMA.solution : OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1.H1 := by
  intro a b c hcard ht
  obtain ⟨hnz, hsq⟩ := ht
  have ha : a ≠ 0 := hnz a (by simp)
  have hb : b ≠ 0 := hnz b (by simp)
  have hc : c ≠ 0 := hnz c (by simp)
  have hab : a ≠ b := by
    intro h; subst h
    have : ({a, a, c} : Finset ℕ).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_two
    omega
  have hac : a ≠ c := by
    intro h; subst h
    have : ({a, b, a} : Finset ℕ).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_two
    omega
  have hbc : b ≠ c := by
    intro h; subst h
    have : ({a, b, b} : Finset ℕ).card ≤ 2 := by
      rw [show ({a, b, b} : Finset ℕ) = {a, b} by simp]
      exact Finset.card_le_two
    omega
  obtain ⟨r, hr⟩ := hsq a (by simp) b (by simp) hab
  obtain ⟨s, hs⟩ := hsq a (by simp) c (by simp) hac
  obtain ⟨t, htt⟩ := hsq b (by simp) c (by simp) hbc
  have hsqrt : Nat.sqrt ((a * b + 1) * (a * c + 1) * (b * c + 1)) = r * s * t := by
    rw [hr, hs, htt, show r * r * (s * s) * (t * t) = (r * s * t) * (r * s * t) by ring]
    exact Nat.sqrt_eq _
  have hd : regularExtension a b c = a + b + c + 2 * a * b * c + 2 * (r * s * t) := by
    rw [regularExtension, hsqrt]
  set d := regularExtension a b c with hd_def
  have hrZ : ((a : ℤ) * b + 1) = r * r := by exact_mod_cast hr
  have hsZ : ((a : ℤ) * c + 1) = s * s := by exact_mod_cast hs
  have htZ : ((b : ℤ) * c + 1) = t * t := by exact_mod_cast htt
  have hdZ : (d : ℤ) = a + b + c + 2 * a * b * c + 2 * (r * s * t) := by exact_mod_cast hd
  have sqa : IsSquare (a * d + 1) := ⟨a * t + r * s, by
    zify; rw [hdZ]
    linear_combination (a : ℤ) ^ 2 * htZ + (s : ℤ) ^ 2 * hrZ + ((a : ℤ) * b + 1) * hsZ⟩
  have sqb : IsSquare (b * d + 1) := ⟨b * s + r * t, by
    zify; rw [hdZ]
    linear_combination (b : ℤ) ^ 2 * hsZ + (t : ℤ) ^ 2 * hrZ + ((a : ℤ) * b + 1) * htZ⟩
  have sqc : IsSquare (c * d + 1) := ⟨c * r + s * t, by
    zify; rw [hdZ]
    linear_combination (c : ℤ) ^ 2 * hrZ + (t : ℤ) ^ 2 * hsZ + ((a : ℤ) * c + 1) * htZ⟩
  have hdpos : max a (max b c) < d := by
    rw [hd]
    have : 0 < a := Nat.pos_of_ne_zero ha
    have : 0 < b := Nat.pos_of_ne_zero hb
    have : 0 < c := Nat.pos_of_ne_zero hc
    omega
  refine ⟨⟨?_, ?_⟩, hdpos⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    · exact ha
    · exact hb
    · exact hc
    · omega
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
      rw [hx, hy] at hxy ⊢
    all_goals first
      | exact absurd rfl hxy
      | exact sqa | exact sqb | exact sqc
      | (rw [mul_comm]; exact sqa) | (rw [mul_comm]; exact sqb) | (rw [mul_comm]; exact sqc)
      | exact hsq _ (by simp) _ (by simp) hxy
