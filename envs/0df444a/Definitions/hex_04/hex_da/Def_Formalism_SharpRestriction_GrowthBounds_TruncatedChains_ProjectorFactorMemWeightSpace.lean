-- Prove2me | Definitions.hex_04.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorFactorMemWeightSpace
-- name    : Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorFactorMemWeightSpace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:14:20.623793+00:00
-- url     : https://prove2.me/theorems/04dadeba-360a-52c4-8164-80de8207f078
-- title:
--   Projector Factor Mem Weight Space
-- statement:
--   Definitions and structural lemmas for Projector Factor Mem Weight Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorFactorMemWeightSpace.lean

import Definitions.hex_3c.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorCoeffSuccIndex
import Definitions.hex_34.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CommPow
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
namespace Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
section
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
end
end Formalism.MainNotions.G.ExtremalProjector


