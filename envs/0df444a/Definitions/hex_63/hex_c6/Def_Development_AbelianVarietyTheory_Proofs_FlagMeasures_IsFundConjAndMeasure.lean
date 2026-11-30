-- Prove2me | Definitions.hex_63.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFundConjAndMeasure
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFundConjAndMeasure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:38:11.464001+00:00
-- url     : https://prove2.me/theorems/63c6e71a-d642-596a-8a53-fdfd0c15a174
-- title:
--   Is Fund Conj And Measure
-- statement:
--   Definitions and structural lemmas for Is Fund Conj And Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFundConjAndMeasure.lean

import Mathlib
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.DegVol.UnipConj
variable {k r : ℕ} {ι : Type}
end GlobalTheory.DegVol.UnipConj


