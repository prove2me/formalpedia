-- Prove2me | Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
-- name    : Nikodym_LowerBound_Algebra_Transfer
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:45:46.340347+00:00
-- url     : https://prove2.me/theorems/b418f07e-a4a0-5a16-8ab9-66138f571de4
-- title:
--   Transfer
-- statement:
--   Definitions and structural lemmas for Transfer, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Transfer.lean

import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K (RatFunc K)) :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) (RatFunc K))
section MinimalPrimes
end MinimalPrimes
section Assembly
end Assembly
end Nikodym.LowerBound


