-- Prove2me | Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:03:07.786394+00:00
-- url     : https://prove2.me/theorems/0aa3e0a0-1eb9-5b24-9de6-b7ff42cbb069
-- title:
--   Invariant Projection Extremal Formula
-- statement:
--   Definitions and structural lemmas for Invariant Projection Extremal Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionExtremalFormula.lean

import Definitions.hex_6b.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalEigen
import Definitions.hex_15.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialPreservesDiagonalStable
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
import Definitions.hex_e1.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorLatticeScaledMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
end Formalism.MainNotions.G.GLWeightTheory


