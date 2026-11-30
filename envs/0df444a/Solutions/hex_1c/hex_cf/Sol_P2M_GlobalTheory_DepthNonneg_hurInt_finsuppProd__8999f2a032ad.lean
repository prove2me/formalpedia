-- Prove2me | solution 1 for P2M_GlobalTheory_DepthNonneg_hurInt_finsuppProd__8999f2a032ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:26:39.301505+00:00
-- url     : https://prove2.me/submissions/1d2e5893-292f-422e-847e-b8d6013e9947

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Theorems.hex_ef.hex_e6.Thm_GlobalTheory_DepthNonneg_hurInt_one
import Theorems.hex_35.hex_22.Thm_GlobalTheory_DepthNonneg_hurInt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthNonneg
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
namespace GlobalTheory.DepthNonneg
theorem _root_.solution {σ τ : Type} [Fintype τ] (g : σ → ℕ → MvPowerSeries τ C)
    (hg : ∀ s e, HurInt v (g s e)) (d : σ →₀ ℕ) : HurInt v (d.prod g) :=
  Finset.prod_induction _ (HurInt v) (fun _ _ h1 h2 => hurInt_mul h1 h2) hurInt_one
    (fun s _ => hg s _)
end GlobalTheory.DepthNonneg
