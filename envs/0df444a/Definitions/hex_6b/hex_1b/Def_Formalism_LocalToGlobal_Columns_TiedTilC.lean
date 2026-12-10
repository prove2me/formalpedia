-- Prove2me | Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_Columns_TiedTilC
-- name    : Formalism_LocalToGlobal_Columns_TiedTilC
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T11:42:46.560454+00:00
-- url     : https://prove2.me/theorems/6b1be00d-fd48-5079-9bd4-b47a3b282322
-- title:
--   Tied Til C
-- statement:
--   Definitions and structural lemmas for Tied Til C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilC.lean

import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_Columns_TiedTilB
import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d)
end Formalism.L2.Col


