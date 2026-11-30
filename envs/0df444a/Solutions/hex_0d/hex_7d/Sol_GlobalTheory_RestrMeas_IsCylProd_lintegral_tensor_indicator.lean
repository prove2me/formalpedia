-- Prove2me | solution 1 for GlobalTheory.RestrMeas.IsCylProd.lintegral_tensor_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:20.202122+00:00
-- url     : https://prove2.me/submissions/303abbb5-bc2b-4389-9159-629e81bf5810

import Mathlib
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Theorems.hex_35.hex_bf.Thm_GlobalTheory_RestrMeas_finprod_eq_zero_of_notMem
import Theorems.hex_57.hex_1d.Thm_GlobalTheory_RestrMeas_measurableSet_level
import Theorems.hex_40.hex_7e.Thm_GlobalTheory_RestrMeas_IsCylProd_setLIntegral_tensor
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.RestrMeas
variable {X W V : Type} {Ya : W → Type} {Yf : V → Type} {pa : ∀ w, X → Ya w} {pf : ∀ v, X → Yf v}
  {K : ∀ v, Set (Yf v)}
variable [MeasurableSpace X] [∀ w, MeasurableSpace (Ya w)] [∀ v, MeasurableSpace (Yf v)] [Countable V]
variable [Fintype W] {μa : ∀ w, Measure (Ya w)} {μf : ∀ v, Measure (Yf v)} {μ : Measure X}
  [∀ w, SigmaFinite (μa w)] [∀ v, SigmaFinite (μf v)]
variable (h : IsCylProd pa pf K μa μf μ) (ha : ∀ w, Measurable (pa w)) (hf : ∀ v, Measurable (pf v))
  (hK : ∀ v, MeasurableSet (K v))
include h ha hf hK
variable {fa : ∀ w, Ya w → ℝ≥0∞} {ff : ∀ v, Yf v → ℝ≥0∞}
namespace GlobalTheory.RestrMeas
namespace IsCylProd
theorem _root_.solution (hX : ∀ x, ∀ᶠ v in cofinite, pf v x ∈ K v) {S : Finset V}
    (hS : ∀ v ∉ S, μf v (K v) = 1) (h1 : ∀ v ∉ S, ff v = (K v).indicator 1)
    (hfa : ∀ w, AEMeasurable (fa w) (μa w)) (hff : ∀ v ∈ S, AEMeasurable (ff v) (μf v)) :
    ∫⁻ x, (∏ w, fa w (pa w x)) * ∏ᶠ v, ff v (pf v x) ∂μ =
      (∏ w, ∫⁻ y, fa w y ∂μa w) * ∏ v ∈ S, ∫⁻ y, ff v y ∂μf v := by
  rw [← h.setLIntegral_tensor ha hf hK hS (fun v hv y hy => by rw [h1 v hv, indicator_of_mem hy, Pi.one_apply]) hfa hff,
    ← lintegral_indicator (measurableSet_level hf hK S)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ {x | ∀ v ∉ S, pf v x ∈ K v}
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, finprod_eq_zero_of_notMem h1 (hX x) hx, mul_zero]
end IsCylProd
end GlobalTheory.RestrMeas
