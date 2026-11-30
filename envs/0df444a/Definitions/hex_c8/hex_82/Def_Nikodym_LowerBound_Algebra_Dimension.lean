-- Prove2me | Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
-- name    : Nikodym_LowerBound_Algebra_Dimension
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:55:10.762046+00:00
-- url     : https://prove2.me/theorems/c8825f29-40ae-53ed-b818-d95284b6772c
-- title:
--   Dimension
-- statement:
--   Definitions and structural lemmas for Dimension, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean

import Mathlib
set_option autoImplicit true
namespace Nikodym.LowerBound
open Ideal
section IntegralExtension
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
end IntegralExtension
section MvPolynomial
variable (K : Type*) [Field K]
end MvPolynomial
section AffineDomain
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
end AffineDomain
section Normalized
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] {s : ℕ}
  [Algebra (MvPolynomial (Fin s) K) A] [Algebra.IsIntegral (MvPolynomial (Fin s) K) A]
  [FaithfulSMul (MvPolynomial (Fin s) K) A] [IsNoetherianRing A]
end Normalized
section AffineDomain
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
end AffineDomain
section StrictInclusion
variable {R : Type*} [CommRing R]
end StrictInclusion
section PolynomialQuotient
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
end PolynomialQuotient
end Nikodym.LowerBound


