-- Prove2me | Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
-- name    : GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:28:34.737127+00:00
-- url     : https://prove2.me/theorems/22494080-0ac8-58b9-9a93-e6bb3007be88
-- title:
--   Rational Diagonal
-- statement:
--   Definitions and structural lemmas for Rational Diagonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
namespace RationalSymbol
attribute [local instance] galCommGroup
section Infinite
variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
variable (L) [IsMulCommutative (L ≃ₐ[ℚ] L)]
end Infinite
section Symbol
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]
end Symbol
section Generators
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]
theorem prime_injective : Function.Injective prime := fun _ _ h ↦
  Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
theorem coprime_prime {v v' : HeightOneSpectrum (𝓞 ℚ)} (h : v ≠ v') :
    (prime v).Coprime (prime v') :=
  (Nat.coprime_primes Fact.out Fact.out).2 fun e ↦ h (prime_injective e)
def primeUnit {v v' : HeightOneSpectrum (𝓞 ℚ)} (h : v ≠ v') : ℤ_[prime v]ˣ :=
  (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (coprime_prime h))).unit
def primeRat (v : HeightOneSpectrum (𝓞 ℚ)) : ℚˣ :=
  Units.mk0 (prime v : ℚ) (Nat.cast_ne_zero.2 (Fact.out : (prime v).Prime).ne_zero)
def placeOf (p : Nat.Primes) : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p
variable {L}
variable (L)
end Generators
section Main
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]
end Main
end RationalSymbol
end
end GroundTheory.Global


