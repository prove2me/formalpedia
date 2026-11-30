-- Prove2me | solution 1 for GlobalTheory.Amp.RadConj.meas_pTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:06:33.643139+00:00
-- url     : https://prove2.me/submissions/2ff82cbb-efb4-4f6d-9ae4-9d5a6a9ebb34

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_4e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRadicalEqTopSectionSplitStatement
import Definitions.hex_49.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFlagUnipotentEqStabilizerTimesSection
import Theorems.hex_80.hex_57.Thm_GlobalTheory_Amp_RadConj_cont_pTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RadConj
namespace GlobalTheory.Amp.RadConj
theorem _root_.solution (k r j : ℕ) : Measurable fun x : PTop k r j => (Matrix.of.symm (pTop k r j x) : Mt k r) :=
  (show Continuous (fun x : PTop k r j => (Matrix.of.symm (pTop k r j x) : Mt k r)) from cont_pTop k r j).measurable
end GlobalTheory.Amp.RadConj
