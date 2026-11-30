-- Prove2me | Definitions.hex_d8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTail
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTail
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T20:09:10.219303+00:00
-- url     : https://prove2.me/theorems/d876232c-07e2-50d2-9ab1-9055b4f9139a
-- title:
--   Der Tail
-- statement:
--   Definitions and structural lemmas for Der Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerTail.lean

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_58.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BernsteinZelevinskyDerivativeGLnEqTwistedSumStatement
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
namespace GlobalTheory.GLm.DerTail
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.GLm.DerTail


