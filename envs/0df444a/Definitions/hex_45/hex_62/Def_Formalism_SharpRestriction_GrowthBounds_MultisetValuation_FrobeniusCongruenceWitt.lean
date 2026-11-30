-- Prove2me | Definitions.hex_45.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FrobeniusCongruenceWitt
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FrobeniusCongruenceWitt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:50:37.569359+00:00
-- url     : https://prove2.me/theorems/456229aa-b671-5cff-9e4a-dc39dc7d4548
-- title:
--   Frobenius Congruence Witt
-- statement:
--   Definitions and structural lemmas for Frobenius Congruence Witt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FrobeniusCongruenceWitt.lean

import Definitions.hex_30.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TwoSumsCondition
import Definitions.hex_95.hex_cd.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF altF)
variable {p : ℕ} [hp : Fact p.Prime]
end Formalism.MainNotions.FormalGroupSystem.Pf


