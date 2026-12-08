-- Prove2me | Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
-- name    : Formalism_LocalToGlobal_Columns_LastRowColLevSym
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T03:21:10.831909+00:00
-- url     : https://prove2.me/theorems/5175fefd-db35-5d8d-a2be-0a8a1695a64c
-- title:
--   Last Row Col Lev Sym
-- statement:
--   Definitions and structural lemmas for Last Row Col Lev Sym, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LastRowColLevSym.lean

import Definitions.hex_4e.hex_6f.Def_Formalism_LocalToGlobal_Columns_TopInvHolds
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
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
section LR
variable {X : Fields} {Pr : Primes X} {R : Ranks}
end LR
end Formalism.L2.Col


