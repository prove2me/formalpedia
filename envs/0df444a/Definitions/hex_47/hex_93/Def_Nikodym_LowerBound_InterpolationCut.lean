-- Prove2me | Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
-- name    : Nikodym_LowerBound_InterpolationCut
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T21:10:59.123851+00:00
-- url     : https://prove2.me/theorems/4793efed-18a1-5330-8eae-02af235c8fe9
-- title:
--   Interpolation Cut
-- statement:
--   Definitions and structural lemmas for Interpolation Cut, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/InterpolationCut.lean

import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
import Definitions.hex_b0.hex_0b.Def_Nikodym_LowerBound_Hilbert_Gap
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
namespace Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable {E : Type*} [Fintype E]
namespace PrivateFamily
end PrivateFamily
end Nikodym.LowerBound


