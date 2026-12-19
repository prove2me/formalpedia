-- Prove2me | solution 1 for mo_135387
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T13:40:25.040847+00:00
-- url     : https://prove2.me/submissions/0506caf6-147e-4c0d-85a6-80b19b1d6e75

import Mathlib
set_option autoImplicit false

namespace Mo135387

lemma pow_form (k : ℕ) : ∃ a b c d : ℕ, 5 ≤ a ∧ 1 ≤ d ∧
    (!![(5:ℂ), 2; 2, 1] ^ (k+1) : Matrix (Fin 2) (Fin 2) ℂ) = !![(a:ℂ), b; c, d] := by
  induction k with
  | zero => exact ⟨5, 2, 2, 1, le_refl _, le_refl _, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, c, d, ha, hd, h⟩ := ih
    refine ⟨5*a+2*b, 2*a+b, 5*c+2*d, 2*c+d, by omega, by omega, ?_⟩
    rw [pow_succ, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem main : ∀ U V : Matrix (Fin 2) (Fin 2) ℂ, U = !![1, 2; 0, 1] → V = !![1, 0; 2, 1] →
      U * V = !![5, 2; 2, 1] ∧ ∀ k : ℕ, 0 < k → ¬ IsNilpotent ((U * V) ^ k - 1) := by
  intro U V hU hV
  have hUV : U * V = !![5, 2; 2, 1] := by
    subst hU hV
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  refine ⟨hUV, fun k hk hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨a, b, c, d, ha, hd, h⟩ := pow_form m
  rw [hUV, h] at hn
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  have e : (!![(a:ℂ), b; c, d] - 1 : Matrix (Fin 2) (Fin 2) ℂ) = !![(a:ℂ)-1, b; c, (d:ℂ)-1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [e] at ht
  simp [Matrix.trace, Fin.sum_univ_two] at ht
  have : ((a:ℂ) - 1 + ((d:ℂ) - 1)) = (((a + d : ℕ) : ℂ) - 2) := by push_cast; ring
  rw [this, sub_eq_zero] at ht
  have h2 : a + d = 2 := by exact_mod_cast ht
  omega

end Mo135387

theorem solution : ∀ U V : Matrix (Fin 2) (Fin 2) ℂ, U = !![1, 2; 0, 1] → V = !![1, 0; 2, 1] →
      U * V = !![5, 2; 2, 1] ∧ ∀ k : ℕ, 0 < k → ¬ IsNilpotent ((U * V) ^ k - 1) :=
  Mo135387.main
