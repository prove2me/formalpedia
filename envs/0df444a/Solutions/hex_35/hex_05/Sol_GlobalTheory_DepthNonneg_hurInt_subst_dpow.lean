-- Prove2me | solution 1 for GlobalTheory.DepthNonneg.hurInt_subst_dpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:58:50.092994+00:00
-- url     : https://prove2.me/submissions/2f52f1e3-7fd6-4734-8f19-caac9c757735

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Theorems.hex_1c.hex_cf.Thm_P2M_GlobalTheory_DepthNonneg_hurInt_finsuppProd__8999f2a032ad
import Theorems.hex_7a.hex_f8.Thm_GlobalTheory_DepthNonneg_pow_eq_dpow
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
variable [CharZero C]
namespace GlobalTheory.DepthNonneg
theorem _root_.solution {σ τ : Type} [Fintype τ] {ℓ : σ → MvPowerSeries τ C} (hS : HasSubst ℓ)
    (hℓ : ∀ s n, HurInt v (dpow n (ℓ s))) {h : MvPowerSeries σ C} (hh : HurInt v h) :
    HurInt v (subst ℓ h) := by
  intro α
  rw [coeff_subst hS]
  refine finsum_induction (fun x => (mfact α : C) * x ∈ intSub v) (by simp)
    (fun x y hx hy => by rw [mul_add]; exact Subring.add_mem _ hx hy) (fun d => ?_)
  simp only [smul_eq_mul]
  have hp : (d.prod fun s e => ℓ s ^ e) =
      MvPowerSeries.C (mfact d : C) * d.prod fun s e => dpow e (ℓ s) := by
    simp only [pow_eq_dpow]
    rw [mfact, map_finsuppProd, ← Finsupp.prod_mul]
  rw [hp, coeff_C_mul]
  have : (mfact α : C) * (coeff d h * (mfact d * coeff α (d.prod fun s e => dpow e (ℓ s)))) =
      (mfact d * coeff d h) * (mfact α * coeff α (d.prod fun s e => dpow e (ℓ s))) := by ring
  rw [this]
  exact Subring.mul_mem _ (hh d) (hurInt_finsuppProd' _ (fun s e => hℓ s e) d α)
end GlobalTheory.DepthNonneg
