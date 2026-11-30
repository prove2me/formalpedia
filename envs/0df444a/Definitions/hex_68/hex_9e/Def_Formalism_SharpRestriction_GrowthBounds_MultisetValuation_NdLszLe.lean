-- Prove2me | Definitions.hex_68.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdLszLe
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdLszLe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:20:10.931425+00:00
-- url     : https://prove2.me/theorems/689e9a5a-8fa2-52f9-a80a-fdb816b4ce93
-- title:
--   Nd Lsz Le
-- statement:
--   Definitions and structural lemmas for Nd Lsz Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NdLszLe.lean

import Definitions.hex_d4.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeNeedPrice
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
open Formalism.BasicNotions Finset
section Local
variable {p : ℕ} {G : Formalism.MainNotions.G.GAtP p} (Fl : Formalism.MainNotions.G.Fills G) (v : Fin G.P.nV)
end Local
end Formalism.MainNotions.FormalGroupSystem.Pf


