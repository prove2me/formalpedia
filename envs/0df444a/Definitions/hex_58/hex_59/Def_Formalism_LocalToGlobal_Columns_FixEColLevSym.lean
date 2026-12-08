-- Prove2me | Definitions.hex_58.hex_59.Def_Formalism_LocalToGlobal_Columns_FixEColLevSym
-- name    : Formalism_LocalToGlobal_Columns_FixEColLevSym
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T04:09:24.705351+00:00
-- url     : https://prove2.me/theorems/5859a790-7b06-5b57-9eef-dfdc01a8bb04
-- title:
--   Fix ECol Lev Sym
-- statement:
--   Definitions and structural lemmas for Fix ECol Lev Sym, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FixEColLevSym.lean

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
section FE
variable {X : Fields} {Pr : Primes X} {R : Ranks}
end FE
end Formalism.L2.Col


