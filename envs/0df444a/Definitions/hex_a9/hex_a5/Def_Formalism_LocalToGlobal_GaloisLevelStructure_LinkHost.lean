-- Prove2me | Definitions.hex_a9.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_LinkHost
-- name    : Formalism_LocalToGlobal_GaloisLevelStructure_LinkHost
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T20:03:31.290807+00:00
-- url     : https://prove2.me/theorems/a9a5ba9d-8fc5-545a-be0d-fc410b6e9ab6
-- title:
--   Link Host
-- statement:
--   Definitions and structural lemmas for Link Host, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/LinkHost.lean

import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2
def OmFrame.Extends {D : Formalism.BasicNotions.D7} (fr : OmFrame D) (T : Host.Frame D.host) : Prop := ∀ x, fr.jE x = T.j x
end Formalism.L2


