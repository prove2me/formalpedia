-- Prove2me | solution 1 for GlobalTheory.FlagPoly.TestClass.testClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:43.141226+00:00
-- url     : https://prove2.me/submissions/65bebd09-3892-4858-84d2-c26da10ad283

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSumStatement
import Definitions.hex_a8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClassDegreeComputations
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_FlagPoly_TestClass_shF_sum
import Theorems.hex_9c.hex_7c.Thm_GlobalTheory_FlagPoly_TestClass_totF_sum
import Theorems.hex_2b.hex_0a.Thm_GlobalTheory_FlagPoly_TestClass_degFl_lamA_mul
import Theorems.hex_14.hex_69.Thm_GlobalTheory_FlagPoly_TestClass_lamA_homog
import Theorems.hex_70.hex_c1.Thm_GlobalTheory_FlagPoly_TestClass_sum_fibExp
import Theorems.hex_3d.hex_6f.Thm_GlobalTheory_FlagPoly_TestClass_fibPt_homog
import Theorems.hex_8d.hex_5a.Thm_Formalism_DegreeFormula_PPowSum_degFl_C_mul
import Theorems.hex_31.hex_8e.Thm_GlobalTheory_T_shift_functional_power_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.TestClass
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.TestClass
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) [Nonempty ι] (j : ℕ), 1 ≤ j → j < N → let I : ℝ := ∑ τ : ι, degFl ι N (pLow j τ 1 * curveCl ι N j); (∑ σ : ι, shF j σ (∑ τ : ι, pSum τ 2 * curveCl ι N j)) = 2 * I ∧ (∀ σ : ι, totF σ (∑ τ : ι, pSum τ 2 * curveCl ι N j) = 0) ∧ degFl ι N (lamA ι N j ^ dimGr ι N j * fibPt ι N j) = -2 * I ∧ degFl ι N (-lamA ι N j * curveCl ι N j) = 2 * I ∧ (curveCl ι N j).IsHomogeneous (dimFl ι N - 1) := by
  intro ι _ _ N _ j hj hjN I
  have hpos : 1 ≤ dimGr ι N j := by
    unfold dimGr
    exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos hj (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [shF_sum, Finset.sum_congr rfl
      (fun τ _ => (GlobalTheory.T.shift_functional_power_sum ι N j 2 (curveCl ι N j) σ τ (by norm_num)).1)]
    simp
  · intro σ
    rw [totF_sum]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [(GlobalTheory.T.shift_functional_power_sum ι N j 2 (curveCl ι N j) σ τ (by norm_num)).2]
    simp
  · have : lamA ι N j ^ dimGr ι N j * fibPt ι N j = lamA ι N j * curveCl ι N j := by
      unfold curveCl
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]
    rw [this, degFl_lamA_mul]
  · have : -lamA ι N j * curveCl ι N j = C (-1 : ℝ) * (lamA ι N j * curveCl ι N j) := by
      rw [map_neg, map_one]; ring
    rw [this, PPowSum.degFl_C_mul, degFl_lamA_mul]; ring
  · unfold curveCl
    have := ((lamA_homog (ι := ι) (N := N) j).pow (dimGr ι N j - 1)).mul (fibPt_homog j)
    convert this using 1
    have h := congrArg (Fintype.card ι * ·) (sum_fibExp (N := N) j hjN.le)
    simp only [mul_add] at h
    unfold dimFl
    unfold dimGr at hpos ⊢
    omega
end GlobalTheory.FlagPoly.TestClass
