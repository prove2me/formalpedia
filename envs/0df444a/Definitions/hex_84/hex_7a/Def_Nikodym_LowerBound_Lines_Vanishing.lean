-- Prove2me | Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
-- name    : Nikodym_LowerBound_Lines_Vanishing
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:21:40.922735+00:00
-- url     : https://prove2.me/theorems/847a7694-4263-5373-91fb-4cc99687ef91
-- title:
--   Vanishing
-- statement:
--   Definitions and structural lemmas for Vanishing, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Vanishing.lean

import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
end Nikodym.LowerBound


