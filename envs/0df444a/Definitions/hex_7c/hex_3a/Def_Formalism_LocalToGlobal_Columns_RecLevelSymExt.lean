-- Prove2me | Definitions.hex_7c.hex_3a.Def_Formalism_LocalToGlobal_Columns_RecLevelSymExt
-- name    : Formalism_LocalToGlobal_Columns_RecLevelSymExt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T22:11:34.849476+00:00
-- url     : https://prove2.me/theorems/7c3a68fd-f4f3-58fc-adeb-4f8eebe45415
-- title:
--   Rec Level Sym Ext
-- statement:
--   Definitions and structural lemmas for Rec Level Sym Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymExt.lean

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
namespace Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
section SymExt
variable {κ : Type} [CommRing κ]
end SymExt
end Formalism.L2.Col


