-- Prove2me | Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
-- name    : Nikodym_LowerBound_Algebra_LinearNormalization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:24:52.941422+00:00
-- url     : https://prove2.me/theorems/82b44732-8b12-5d61-a44f-65e3b8859fdf
-- title:
--   Linear Normalization
-- statement:
--   Definitions and structural lemmas for Linear Normalization, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
section GradedRing
variable {ι σ A : Type*} [CommRing A] [AddCommMonoid ι] [LinearOrder ι]
  [IsOrderedCancelAddMonoid ι] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]
end GradedRing
section Components
variable {σ R : Type*} [CommSemiring R]
end Components
section LinearNormalization
variable {K : Type*} [Field K] {n : ℕ}
end LinearNormalization
end Nikodym.LowerBound


