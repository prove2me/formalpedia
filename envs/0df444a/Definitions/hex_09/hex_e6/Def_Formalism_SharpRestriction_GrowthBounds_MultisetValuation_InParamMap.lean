-- Prove2me | Definitions.hex_09.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InParamMap
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InParamMap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:29:51.030929+00:00
-- url     : https://prove2.me/theorems/09e6c4c3-01c1-4e71-9443-dddad417ac3d
-- title:
--   In Param Map
-- statement:
--   Definitions and structural lemmas for In Param Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InParamMap.lean

import Definitions.hex_0e.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntRPsubst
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
open Formalism.InvariantFactorPaths.G7 (lgF lamF)
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Gen
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']
end Gen
end Formalism.MainNotions.FormalGroupSystem.Pf


