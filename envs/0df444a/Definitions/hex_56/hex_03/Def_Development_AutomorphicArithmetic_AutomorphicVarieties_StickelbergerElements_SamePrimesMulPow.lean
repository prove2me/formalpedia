-- Prove2me | Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:41:40.368711+00:00
-- url     : https://prove2.me/theorems/5603e3b2-a98b-562a-a676-dce769d885e7
-- title:
--   Same Primes Mul Pow
-- statement:
--   Definitions and structural lemmas for Same Primes Mul Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/SamePrimesMulPow.lean

import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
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
namespace UpperTheory.V.Stk
open UpperTheory.V.Bern
def Ev (M k : ℕ) (b : ZMod M) : ℚ := bcoef M k b.val / k
def yCl {M : ℕ} (a : ℕ) (b : ZMod M) : ZMod M := (a : ZMod M)⁻¹ * b
def Eva (M k a : ℕ) (b : ZMod M) : ℚ := Ev M k b - (a : ℚ) ^ k * Ev M k (yCl a b)
def jv (M a : ℕ) (b : ZMod M) : ℤ := ((a : ℤ) * (yCl a b).val - b.val) / M
def Eone (M a : ℕ) (b : ZMod M) : ℤ := ((a : ℤ) - 1) / 2 - jv M a b
def dk (k : ℕ) : ℕ := 2 * k * primorial (k + 1)
def ck (l k : ℕ) : ℕ := padicValNat l (dk k)
def SamePrimes (N M : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ M → p ∣ N
section Elements
variable {M : ℕ} [NeZero M] {Γ : Type} [Group Γ]
def sumEl {R : Type} [CommRing R] (φ : (ZMod M)ˣ →* Γ) (f : ZMod M → R) : MonoidAlgebra R Γ :=
  ∑ b : (ZMod M)ˣ, MonoidAlgebra.single (φ b)⁻¹ (f b)
def yForm (k a : ℕ) (φ : (ZMod M)ˣ →* Γ) : MonoidAlgebra ℚ Γ := -sumEl φ (Eva M k a)
def xEl (a : ℕ) (φ : (ZMod M)ˣ →* Γ) : MonoidAlgebra ℤ Γ := -sumEl φ (Eone M a)
def ytEl (e a : ℕ) (φ : (ZMod M)ˣ →* Γ) : MonoidAlgebra ℤ Γ := -sumEl φ fun b => (b.val : ℤ) ^ e * Eone M a b
end Elements
section Maps
variable {G Γ : Type} [Group G] [Group Γ]
abbrev cf (R Γ : Type) [CommRing R] [Group Γ] : MonoidAlgebra ℤ Γ →+* MonoidAlgebra R Γ :=
  MonoidAlgebra.mapRingHom Γ (Int.castRingHom R)
def twHom {R : Type} [CommRing R] (κ : G →* Rˣ) (π : G →* Γ) (e : ℕ) : G →* MonoidAlgebra R Γ where
  toFun g := MonoidAlgebra.single (π g) (((κ g)⁻¹ ^ e : Rˣ) : R)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' g h := by simp [MonoidAlgebra.single_mul_single, mul_pow, mul_comm]
def tw {R : Type} [CommRing R] (κ : G →* Rˣ) (π : G →* Γ) (e : ℕ) : MonoidAlgebra ℤ G →+* MonoidAlgebra R Γ :=
  (MonoidAlgebra.lift ℤ (MonoidAlgebra R Γ) G (twHom κ π e)).toRingHom
end Maps
example : Eone 7 5 1 = 0 := by
  have h : ((5 : ℕ) : ZMod 7)⁻¹ = 3 := ZMod.inv_eq_of_mul_eq_one 7 _ _ (by decide)
  rw [Eone, jv, yCl, h]
  decide
end UpperTheory.V.Stk
end


