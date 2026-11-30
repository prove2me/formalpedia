-- Prove2me | Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
-- name    : Nikodym_LowerBound_Algebra_FreeFiber
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:36:56.476417+00:00
-- url     : https://prove2.me/theorems/9742da92-ba6b-5603-a1e2-323aad9e0c29
-- title:
--   Free Fiber
-- statement:
--   Definitions and structural lemmas for Free Fiber, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial
section FractionRing
variable {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R] [Algebra S R]
  [FaithfulSMul S R]
attribute [local instance] FractionRing.liftAlgebra
end FractionRing
section Setting
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra
end Setting
end Nikodym.LowerBound


