-- Prove2me | Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
-- name    : Formalism_LocalToGlobal_Columns_RecLevelLocP
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:43:53.165508+00:00
-- url     : https://prove2.me/theorems/ebf0ed3b-e006-5e47-a672-ef25c52b84ee
-- title:
--   Rec Level Loc P
-- statement:
--   Definitions and structural lemmas for Rec Level Loc P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocP.lean

import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
section Places
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E)
include hc
end Places
section Host
variable {X : Fields} {Pr : Primes X}
end Host
end Formalism.L2.Col


