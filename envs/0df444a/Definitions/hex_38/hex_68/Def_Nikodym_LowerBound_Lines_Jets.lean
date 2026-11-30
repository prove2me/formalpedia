-- Prove2me | Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
-- name    : Nikodym_LowerBound_Lines_Jets
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:14:37.625877+00:00
-- url     : https://prove2.me/theorems/3868bccf-dc82-540f-b2e0-a40280e97587
-- title:
--   Jets
-- statement:
--   Definitions and structural lemmas for Jets, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Jets.lean

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
end Nikodym.LowerBound


