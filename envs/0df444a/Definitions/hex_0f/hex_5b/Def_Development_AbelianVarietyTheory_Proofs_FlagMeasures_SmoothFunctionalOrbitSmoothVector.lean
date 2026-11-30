-- Prove2me | Definitions.hex_0f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothFunctionalOrbitSmoothVector
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothFunctionalOrbitSmoothVector
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T03:49:48.801225+00:00
-- url     : https://prove2.me/theorems/0f5bd12e-e1bc-5f6d-a567-e872f38cdffc
-- title:
--   Smooth Functional Orbit Smooth Vector
-- statement:
--   Definitions and structural lemmas for Smooth Functional Orbit Smooth Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothFunctionalOrbitSmoothVector.lean

import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarCompactLtTop
import Definitions.hex_ca.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.SgInfOrb
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.SgInfOrb


