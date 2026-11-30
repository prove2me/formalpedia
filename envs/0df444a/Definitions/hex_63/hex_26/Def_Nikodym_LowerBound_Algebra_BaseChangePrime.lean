-- Prove2me | Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
-- name    : Nikodym_LowerBound_Algebra_BaseChangePrime
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:34:57.99282+00:00
-- url     : https://prove2.me/theorems/63263b3a-3f66-437d-b401-5d8687ba4361
-- title:
--   Base Change Prime
-- statement:
--   Definitions and structural lemmas for Base Change Prime, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChangePrime.lean

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
namespace Nikodym.LowerBound
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
namespace BaseChangePrime
variable {σ : Type*}
noncomputable def coeffProj (π : K' →ₗ[K] K) (g : MvPolynomial σ K') :
    MvPolynomial σ K :=
  ∑ m ∈ g.support, MvPolynomial.monomial m (π (MvPolynomial.coeff m g))
variable {τ : Type*}
end BaseChangePrime
section RatFunc
open Polynomial
instance infinite_ratFunc : Infinite (RatFunc K) :=
  Infinite.of_injective (algebraMap K[X] (RatFunc K)) (IsFractionRing.injective _ _)
attribute [local instance] MvPolynomial.algebraMvPolynomial
end RatFunc
end Nikodym.LowerBound


