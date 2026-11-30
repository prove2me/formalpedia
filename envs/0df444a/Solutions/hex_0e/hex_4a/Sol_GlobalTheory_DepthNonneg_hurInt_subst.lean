-- Prove2me | solution 1 for GlobalTheory.DepthNonneg.hurInt_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:55:29.493986+00:00
-- url     : https://prove2.me/submissions/5590904c-08b2-4c86-be4b-54a4fe298874

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Theorems.hex_cc.hex_38.Thm_GlobalTheory_DepthNonneg_hurInt_finsuppProd
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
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
open GlobalTheory GlobalTheory.DepthNonneg
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
namespace GlobalTheory.DepthNonneg
theorem _root_.solution {σ τ : Type} [Fintype τ] {a : σ → MvPowerSeries τ C} (hS : HasSubst a)
    (ha : ∀ s, HurInt v (a s)) {f : MvPowerSeries σ C} (hf : MvIsInt v f) :
    HurInt v (subst a f) := by
  intro α
  rw [coeff_subst hS]
  refine finsum_induction (fun x => (mfact α : C) * x ∈ intSub v) (by simp)
    (fun x y hx hy => by rw [mul_add]; exact Subring.add_mem _ hx hy) (fun d => ?_)
  simp only [smul_eq_mul]
  rw [mul_left_comm]
  exact Subring.mul_mem _ (hf d) (hurInt_finsuppProd a ha d α)
end GlobalTheory.DepthNonneg
