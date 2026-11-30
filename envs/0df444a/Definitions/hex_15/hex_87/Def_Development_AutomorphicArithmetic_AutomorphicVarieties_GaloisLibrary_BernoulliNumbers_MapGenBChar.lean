-- Prove2me | Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:02.42096+00:00
-- url     : https://prove2.me/theorems/15874a22-fdd4-414a-b56b-5b05893eb07a
-- title:
--   Map Gen BChar
-- statement:
--   Definitions and structural lemmas for Map Gen BChar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/BernoulliNumbers/MapGenBChar.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace UpperTheory.V.Bern
def bcoef (N k a : ℕ) : ℚ := (N : ℚ) ^ ((k : ℤ) - 1) * (Polynomial.bernoulli k).eval ((a : ℚ) / N)
def genB {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} (k : ℕ) (Φ : ZMod N → R) : R :=
  ∑ a ∈ Icc 1 N, Φ (a : ZMod N) * algebraMap ℚ R (bcoef N k a)
def primVal {R : Type*} [CommRing R] {N : ℕ} (χ : DirichletCharacter R N) (a : ℕ) : R :=
  χ.primitiveCharacter (a : ZMod χ.conductor)
def Bprim {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} (k : ℕ) (χ : DirichletCharacter R N) : R :=
  genB k (χ.primitiveCharacter : ZMod χ.conductor → R)
def Lprim {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  χ.primitiveCharacter.LFunction s
def charSet (Ω : Type*) [CommRing Ω] {N : ℕ} (P : Set (Subgroup (ZMod N)ˣ)) : Set (DirichletCharacter Ω N) :=
  {χ | χ.toUnitHom.ker ∈ P}
def parKer (N k : ℕ) : Set (Subgroup (ZMod N)ˣ) := {K | (-1 : (ZMod N)ˣ) ∈ K ↔ Even k}
def den (N k : ℕ) : ℕ := N * primorial (k + 1)
def bnd (N k : ℕ) : ℝ := 16 * (N : ℝ) ^ (k + 1) * (k.factorial : ℝ)
example : bcoef 1 1 1 = 1 / 2 := by norm_num [bcoef]
example : bcoef 3 1 1 - bcoef 3 1 2 = -1 / 3 := by norm_num [bcoef]
end UpperTheory.V.Bern
end


