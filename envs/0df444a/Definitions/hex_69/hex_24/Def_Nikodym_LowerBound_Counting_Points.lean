-- Prove2me | Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
-- name    : Nikodym_LowerBound_Counting_Points
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T17:39:15.02597+00:00
-- url     : https://prove2.me/theorems/6924186d-e3df-4539-8ccd-579c2f04c016
-- title:
--   Points
-- statement:
--   Definitions and structural lemmas for Points, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Points.lean

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
namespace Nikodym.LowerBound
open Finset Filter Topology
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
section Points
variable (H : AlgebraInterface K d) {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime)
variable [DecidablePred fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)]
include H hI
end Points
namespace PrivateFamily
variable {E : Type*} [Fintype E] (P : PrivateFamily F d E)
end PrivateFamily
end Nikodym.LowerBound


