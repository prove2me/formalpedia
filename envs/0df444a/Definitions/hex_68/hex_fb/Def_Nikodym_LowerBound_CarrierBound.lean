-- Prove2me | Definitions.hex_68.hex_fb.Def_Nikodym_LowerBound_CarrierBound
-- name    : Nikodym_LowerBound_CarrierBound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:31:32.461105+00:00
-- url     : https://prove2.me/theorems/68fbac1e-1093-55e4-bfc7-ba0b71be2382
-- title:
--   Carrier Bound
-- statement:
--   Definitions and structural lemmas for Carrier Bound, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/CarrierBound.lean

import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
import Definitions.hex_6a.hex_c8.Def_Nikodym_LowerBound_Counting_Components
import Definitions.hex_15.hex_6c.Def_Nikodym_LowerBound_Counting_Curves
set_option autoImplicit true
namespace Nikodym.LowerBound
open Finset
universe u
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]
end Nikodym.LowerBound


