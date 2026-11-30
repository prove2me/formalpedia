-- Prove2me | Definitions.hex_1d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormStabilizerMeasureEqAnyNormalForm
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormStabilizerMeasureEqAnyNormalForm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:00:38.78805+00:00
-- url     : https://prove2.me/theorems/1d4b3442-8a41-5ed3-ad40-c00ef345c410
-- title:
--   Normal Form Stabilizer Measure Eq Any Normal Form
-- statement:
--   Definitions and structural lemmas for Normal Form Stabilizer Measure Eq Any Normal Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormStabilizerMeasureEqAnyNormalForm.lean

import Mathlib
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Definitions.hex_d4.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerMeasureNormalisationSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.Amp.StabHaar
end GlobalTheory.Amp.StabHaar


