-- Prove2me | Definitions.hex_5e.hex_0b.Def_Formalism_LocalToGlobal_GaloisLevelStructure_LinkChar
-- name    : Formalism_LocalToGlobal_GaloisLevelStructure_LinkChar
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:34:26.011163+00:00
-- url     : https://prove2.me/theorems/5e0b5788-3934-55d7-945f-f69534fc4f69
-- title:
--   Link Char
-- statement:
--   Definitions and structural lemmas for Link Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/LinkChar.lean

import Definitions.hex_28.hex_19.Def_Formalism_LocalToGlobal_GaloisLevelStructure_NGalTied
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2
def NGalTied.TupLink {D : Formalism.BasicNotions.D7} (G : NGalTied D) {C : Host.CharFrame D} {nch : Formalism.BasicNotions.NChoice D}
    (Tp : Host.TupTied D C nch) : Prop :=
  G.tup = Tp.tup
end Formalism.L2


