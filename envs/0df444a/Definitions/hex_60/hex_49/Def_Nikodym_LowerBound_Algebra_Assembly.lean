-- Prove2me | Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
-- name    : Nikodym_LowerBound_Algebra_Assembly
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:38:42.701371+00:00
-- url     : https://prove2.me/theorems/60492a18-1f36-575d-be8a-b84eddad07ca
-- title:
--   Assembly
-- statement:
--   Definitions and structural lemmas for Assembly, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Assembly.lean

import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
set_option autoImplicit true
namespace Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}
section Infinite
variable [Infinite K]
end Infinite
end Nikodym.LowerBound


