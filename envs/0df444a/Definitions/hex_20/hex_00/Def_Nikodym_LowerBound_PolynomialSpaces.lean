-- Prove2me | Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
-- name    : Nikodym_LowerBound_PolynomialSpaces
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:33:27.252732+00:00
-- url     : https://prove2.me/theorems/2000328c-e2d6-5484-87ef-24485b84f4e2
-- title:
--   Polynomial Spaces
-- statement:
--   Definitions and structural lemmas for Polynomial Spaces, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean

import Mathlib
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
section Counting
def exponentsLE (d t : ℕ) : Finset (Fin d →₀ ℕ) :=
  (range (t + 1)).biUnion fun k ↦ (univ : Finset (Fin d)).finsuppAntidiag k
end Counting
section RestrictTotalDegree
instance instModuleFiniteRestrictTotalDegree (t : ℕ) :
    Module.Finite K (restrictTotalDegree (Fin d) K t) :=
  inferInstance
end RestrictTotalDegree
end Nikodym.LowerBound


