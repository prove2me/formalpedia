-- Prove2me | solution 1 for GlobalTheory.GaugeEx.ModDet.modu_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:32:11.543743+00:00
-- url     : https://prove2.me/submissions/aa81ca80-ea0d-4e69-9d3b-01452114d6d1

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_5e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VectorTupleProductMeasureTwoSidedAction
import Theorems.hex_22.hex_37.Thm_GlobalTheory_GaugeEx_ModDet_modu_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx Matrix
open scoped TensorProduct NNReal ENNReal Pointwise Kronecker
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.ModDet
variable {S : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [LocallyCompactSpace S]
namespace GlobalTheory.GaugeEx.ModDet
theorem _root_.solution {a b : S} (ha : IsUnit a) (hb : IsUnit b) : modu S (a * b) = modu S a * modu S b := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  rw [← Units.val_mul, modu_coe, modu_coe, modu_coe, map_mul]
end GlobalTheory.GaugeEx.ModDet
