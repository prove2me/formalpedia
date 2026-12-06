-- Prove2me | Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T18:50:47.756081+00:00
-- url     : https://prove2.me/theorems/19251fab-0d90-5210-8b42-cdf2d66b480f
-- title:
--   Multi Centre
-- statement:
--   Definitions and structural lemmas for Multi Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/MultiCentre.lean

import Definitions.hex_b5.hex_14.Def_Development_AutomorphicArithmetic_DivisorFrames_MemAdjoinGelfandSupOfCommuteGlGenerators
import Definitions.hex_a9.hex_92.Def_Development_AutomorphicArithmetic_DivisorFrames_GelfandElementMemAdjoinCapelliCoeffs
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL
open scoped TensorProduct
namespace UpperTheory.V.Fb
variable {A ι : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
end UpperTheory.V.Fb


