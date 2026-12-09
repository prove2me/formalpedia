-- Prove2me | solution 1 for HKOT23.FiniteSampler.two_coordinate_givens_rotation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T01:15:27.689052+00:00
-- url     : https://prove2.me/submissions/7adbf050-b3db-429c-9b03-9dbf0d928cc1

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix Complex
open scoped ComplexConjugate

theorem solution (a b : ℂ) :
    ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      U.val *ᵥ ![a,b] = ![(Real.sqrt (Complex.normSq a+Complex.normSq b) : ℂ),0] := by
  let t := Real.sqrt (Complex.normSq a+Complex.normSq b)
  have ht2 : t^2 = Complex.normSq a+Complex.normSq b :=
    Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  by_cases ht : t = 0
  · have H : Complex.normSq a+Complex.normSq b = 0 := by simpa [ht] using ht2.symm
    have H₁ : Complex.normSq a = 0 := by linarith [Complex.normSq_nonneg a,Complex.normSq_nonneg b]
    have H₂ : Complex.normSq b = 0 := by linarith [Complex.normSq_nonneg a,Complex.normSq_nonneg b]
    have ha := Complex.normSq_eq_zero.mp H₁
    have hb := Complex.normSq_eq_zero.mp H₂
    exact ⟨1,by simp [ha,hb,← show Real.sqrt (Complex.normSq a+Complex.normSq b) = t from rfl,ht]⟩
  have hc : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have ht2C : (t:ℂ)^2 = (Complex.normSq a:ℂ)+(Complex.normSq b:ℂ) := by exact_mod_cast ht2
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    !![conj a/(t:ℂ),conj b/(t:ℂ);-b/(t:ℂ),a/(t:ℂ)]
  have conj_div_t (z : ℂ) : conj (z/(t:ℂ)) = conj z/(t:ℂ) := by simp
  have hnormA : a * conj a = (Complex.normSq a:ℂ) := Complex.mul_conj _
  have hnormB : b * conj b = (Complex.normSq b:ℂ) := Complex.mul_conj _
  have hu : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_,?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [U,Fin.sum_univ_two,Matrix.mul_apply,Matrix.star_apply,
          Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
          Matrix.cons_val_fin_one,Matrix.empty_val',Matrix.one_apply,
          conj_div_t,map_neg,starRingEnd_self_apply] <;> norm_num <;>
        field_simp [hc] <;> first | linear_combination hnormA+hnormB-ht2C | ring
    · rw [show U.det = _ from Matrix.det_fin_two_of ..]
      field_simp [hc]
      linear_combination hnormA+hnormB-ht2C
  refine ⟨⟨U,hu⟩,?_⟩
  change U *ᵥ ![a,b] = ![(t:ℂ),0]
  funext i
  fin_cases i <;> simp [U,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> field_simp [hc] <;>
    first | linear_combination hnormA+hnormB-ht2C | ring
