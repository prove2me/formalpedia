-- Prove2me | Definitions.hex_8e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Reciprocity
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_Reciprocity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T19:31:16.683478+00:00
-- url     : https://prove2.me/theorems/8e0a25b2-906a-566c-91a1-2839a4b0920f
-- title:
--   Reciprocity
-- statement:
--   Definitions and structural lemmas for Reciprocity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/Reciprocity.lean

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GLm.Recip
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
end GlobalTheory.GLm.Recip


