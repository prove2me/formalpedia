-- Prove2me | Definitions.hex_f1.hex_5e.Def_Nikodym_Main
-- name    : Nikodym_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:23:53.404197+00:00
-- url     : https://prove2.me/theorems/f15ee19d-a1ed-5d37-89ff-98a30f575ec3
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Main.lean

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_98.hex_72.Def_Nikodym_LowerBound_Main
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
import Definitions.hex_bd.hex_c1.Def_Nikodym_Construction_Main
set_option autoImplicit true
open Real
namespace Nikodym
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}
end Nikodym


