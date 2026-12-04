-- Prove2me | Definitions.hex_1b.hex_3b.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_GammaSizeOfParameters
-- name    : Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_GammaSizeOfParameters
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:47:05.992737+00:00
-- url     : https://prove2.me/theorems/1b3b32a1-fc75-5ab4-8ccf-67ffb04c3190
-- title:
--   Gamma Size Of Parameters
-- statement:
--   Definitions and structural lemmas for Gamma Size Of Parameters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/GammaSizeOfParameters.lean

import Mathlib
import Definitions.hex_81.hex_d1.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBDGam
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
noncomputable section
namespace Formalism.L2.DIV.Cons
open Formalism.L2.DIV Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
end Formalism.L2.DIV.Cons


