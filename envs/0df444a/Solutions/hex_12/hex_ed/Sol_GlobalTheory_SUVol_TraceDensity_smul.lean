-- Prove2me | solution 1 for GlobalTheory.SUVol.TraceDensity.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:23:42.942977+00:00
-- url     : https://prove2.me/submissions/ae68cd60-2f0e-43b6-9abb-954c5399faa5

import Mathlib
import Definitions.hex_da.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompactDualHaar_372789bc53a272b8
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol
open MeasureTheory Filter Topology Matrix Metric Set
open scoped ENNReal NNReal
variable {ι : Type} {r : ℕ} {H : ι → Matrix (Fin r) (Fin r) ℂ}
namespace GlobalTheory.SUVol
namespace TraceDensity
theorem _root_.solution [Fintype ι] [MeasurableSpace (suGrp H)] {m : Measure (suGrp H)} {c : ℝ≥0∞}
    (h : TraceDensity H m c) (a : ℝ≥0) : TraceDensity H (a • m) (a * c) := by
  obtain ⟨n, b, h⟩ := h
  refine ⟨n, b, ?_⟩
  rw [mul_assoc]
  refine (ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)).congr fun ε => ?_
  rw [Measure.coe_nnreal_smul_apply, mul_div_assoc]
end TraceDensity
end GlobalTheory.SUVol
