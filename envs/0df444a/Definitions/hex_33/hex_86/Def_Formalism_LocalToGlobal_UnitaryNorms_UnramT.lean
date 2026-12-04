-- Prove2me | Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
-- name    : Formalism_LocalToGlobal_UnitaryNorms_UnramT
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:48:35.286909+00:00
-- url     : https://prove2.me/theorems/33863043-6efb-5fe4-bb45-f17c440e9485
-- title:
--   Unram T
-- statement:
--   Definitions and structural lemmas for Unram T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/UnramT.lean

import Definitions.hex_1f.hex_64.Def_Formalism_LocalToGlobal_UnitaryNorms_RamificationIdxEqOneOfNotDvd
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal
namespace Formalism.L2.Host
open Formalism.BasicNotions Formalism.L2.Forms
section Gen
variable {E : Type*} [Field E] [NumberField E]
end Gen
variable {D : D7} {u : D.what₂.Word}
end Formalism.L2.Host


