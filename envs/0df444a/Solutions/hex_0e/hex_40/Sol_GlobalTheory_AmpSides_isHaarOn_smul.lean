-- Prove2me | solution 1 for GlobalTheory.AmpSides.isHaarOn_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:17:18.856123+00:00
-- url     : https://prove2.me/submissions/d61dea2d-fc85-46ce-80da-097df5c37b34

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesProperties
import Definitions.hex_1b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAt
import Definitions.hex_72.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOnStatement
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgueStatement
import Definitions.hex_d6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWIrreducibleAndSchurAverage
import Definitions.hex_29.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOneSideOfGoodLocalData
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.AmpSides
open Filter Topology GlobalTheory.CWDeriv
variable {k r : ℕ}
namespace GlobalTheory.AmpSides
theorem _root_.solution {S : Set (Mat k r)} {μ : Measure (Mt k r)} (h : IsHaarOn S μ) {x : ℝ} (hx : 0 < x) :
    IsHaarOn S (ENNReal.ofReal x • μ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, fun h0 => h2 ?_, by rw [Measure.smul_apply, h3, smul_zero], fun s hs => by
    rw [Measure.map_smul, h4 s hs]⟩
  · exact inferInstanceAs (SigmaFinite (x.toNNReal • μ))
  · have h1 := Measure.measure_univ_eq_zero.2 h0
    rw [Measure.smul_apply, smul_eq_mul] at h1
    exact Measure.measure_univ_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (ENNReal.ofReal_pos.2 hx).ne')
end GlobalTheory.AmpSides
