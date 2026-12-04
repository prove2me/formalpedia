-- Prove2me | Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
-- name    : Formalism_LocalToGlobal_Columns_RowFormsNZa
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:45:16.502579+00:00
-- url     : https://prove2.me/theorems/6a586a5a-0b8f-5804-8b97-874d0107bfb3
-- title:
--   Row Forms NZa
-- statement:
--   Definitions and structural lemmas for Row Forms NZa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZa.lean

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Gen
end Formalism.L2.Col


