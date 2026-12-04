-- Prove2me | solution 1 for GlobalTheory.FGDepth.CharBound.detDepth_le_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:04:50.05827+00:00
-- url     : https://prove2.me/submissions/e30bd31c-5fc4-49f5-b9fc-366c34bdc766

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename
import Theorems.hex_9b.hex_d8.Thm_GlobalTheory_FGDepth_CharBound_isInt_prod_rename
import Theorems.hex_da.hex_7a.Thm_GlobalTheory_FGDepth_CharBound_coeff_mvExp_lin
import Theorems.hex_6f.hex_d7.Thm_GlobalTheory_FGDepth_CharBound_derivAt0_eq_eval
import Theorems.hex_39.hex_e1.Thm_GlobalTheory_FGDepth_CharBound_eval_detPow
import Theorems.hex_11.hex_1b.Thm_GlobalTheory_FGDepth_CharBound_subst_col
import Theorems.hex_cc.hex_c3.Thm_GlobalTheory_FGDepth_CharBound_lin_sum
import Theorems.hex_9c.hex_35.Thm_Formalism_L2_Th1_C_mvExp_sum
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_1e.hex_3c.Thm_GlobalTheory_T_formalGroupExp_twoSided_inverse_unique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply



set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.CharBound
noncomputable section
variable {C : Type} [Field C]
variable [CharZero C]
namespace GlobalTheory.FGDepth.CharBound
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (i d c : ℕ)
    (G : LogFGL v d) (u : Fin i → Fin d → C) (l : Fin i → Fin d → C), (∀ b, IsCharLog G (l b)) →
    detDepth G u c ≤ toE (v ((Matrix.det (Matrix.of fun a b => ∑ e, l b e * u a e)) ^ c)) := by
  intro C _ _ v i d c G u l hl
  choose χ hχi hχc using hl
  have hf := isInt_prod_rename v i d χ hχi
  have key : subst (expAlong (fun _ : Fin i => G) (fun _ => u))
      (∏ b, subst (fun e : Fin d =>
        (X (⟨b, e⟩ : Σ _ : Fin i, Fin d) : MvPowerSeries (Σ _ : Fin i, Fin d) C)) (χ b)) =
      Formalism.L2.Th1.C.mvExp (∑ x : (Σ _ : Fin i, Fin i), (∑ e, l x.1 e * u x.2 e) • (X x : MvPowerSeries (Σ _ : Fin i, Fin i) C)) := by
    have hexp := (GlobalTheory.T.formalGroupExp_twoSided_inverse_unique C v d G).1
    have hEA : HasSubst (expAlong (fun _ : Fin i => G) (fun _ => u)) :=
      hasSubst_of_constantCoeff_zero fun x => constantCoeff_subst_eq_zero
        (hasSubst_of_constantCoeff_zero fun e => by simp) (fun e => by simp) (hexp.1 x.2)
    rw [← coe_substAlgHom hEA, map_prod, ← lin_sum, Formalism.L2.Th1.C.mvExp_sum _ _ (fun b _ => by simp)]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [coe_substAlgHom, subst_col v G u b (l b) (χ b) (hχc b)]
  unfold detDepth depth
  refine le_trans (iInf_le _ ⟨_, hf⟩) (le_of_eq ?_)
  dsimp only
  rw [key, derivAt0_eq_eval _ _ (fun x : (Σ _ : Fin i, Fin i) => (Matrix.of fun a b => ∑ e, l b e * u a e) x.2 x.1)
    (fun α => by rw [coeff_mvExp_lin]; rfl), eval_detPow]
end GlobalTheory.FGDepth.CharBound
