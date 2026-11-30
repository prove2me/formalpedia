-- Prove2me | solution 1 for P2M_CompanionTheory_RgExh_Dec_L_WyKR_kr_one_apply__5d2e6f001cd0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:03:37.531914+00:00
-- url     : https://prove2.me/submissions/a4152469-8ca6-4e4c-b57b-aa093e12dd92

import Definitions.hex_ae.hex_39.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CoefFam
import Definitions.hex_35.hex_27.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CommuteOmTensRho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.WyKR
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {X : GMod n}
namespace CompanionTheory.RgExh.Dec.L.WyKR
theorem _root_.solution (k : S7.KG ε) (b d : Fin n) :
    ∑ i, (S7.toMK k)ᴴ b i * S7.toMK k i d = if b = d then 1 else 0 := by
  have h := congrFun (congrFun (kr_unit k).1 b) d
  rwa [Matrix.mul_apply, Matrix.one_apply] at h
end CompanionTheory.RgExh.Dec.L.WyKR
