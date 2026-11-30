-- Prove2me | Definitions.hex_f8.hex_f1.Def_Formalism_LocalToGlobal_UnitaryNorms_JointCut
-- name    : Formalism_LocalToGlobal_UnitaryNorms_JointCut
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T19:33:38.688617+00:00
-- url     : https://prove2.me/theorems/f8f1b228-4974-58d2-971d-b6b35e32a8d9
-- title:
--   Joint Cut
-- statement:
--   Definitions and structural lemmas for Joint Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/JointCut.lean

import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
def SameFrameN {D : D7} (T : HostTied D) (jE : D.host.E →+* Qb) : Prop := ∀ x, jE x = T.fr.j x
end Formalism.L2.Host


