-- Prove2me | Definitions.hex_98.hex_72.Def_Nikodym_LowerBound_Main
-- name    : Nikodym_LowerBound_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:38:19.012634+00:00
-- url     : https://prove2.me/theorems/98725013-eaaf-532a-9872-c80c21562955
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Main.lean

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_68.hex_fb.Def_Nikodym_LowerBound_CarrierBound
set_option autoImplicit true
namespace Nikodym.LowerBound
open Finset
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}
end Nikodym.LowerBound


