-- Prove2me | Definitions.hex_28.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_UnrCharAtOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_UnrCharAtOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:38.341234+00:00
-- url     : https://prove2.me/theorems/28fc3217-0b7f-581b-a84e-3326c8e73237
-- title:
--   Unr Char At Of
-- statement:
--   Definitions and structural lemmas for Unr Char At Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/UnrCharAtOf.lean

import Mathlib
import Definitions.hex_b7.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertiaGenAlt
import Definitions.hex_0d.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertSplitAlt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
namespace UpperTheory.Gal.UnramifiedFromSplittingCriterion
def RamSplit (E : Type) {Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    (H : Subgroup (G (maximalRealSubfield E) Ω)) : Prop :=
  ∀ (t : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (A : ValuationSubring Ω), IsPlaceOver A t →
    Ine (F := maximalRealSubfield E) A ≤ H ∨ ∀ g ∈ Dec (F := maximalRealSubfield E) A, Fixes E g
def MoveRoot : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (U : Subgroup (G ℚ Ω)), IsOpen (U : Set (G ℚ Ω)) →
    ∀ ℓ : ℕ, ℓ.Prime → ∃ (b : ℕ) (σ : G ℚ Ω), σ ∈ U ∧ ∀ ζ : Ω, IsPrimitiveRoot ζ (ℓ ^ b) → σ ζ ≠ ζ
def NormVal : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (U : Subgroup (G ℚ Ω)), IsOpen (U : Set (G ℚ Ω)) →
    ∀ q : ℕ, 1 < q → ∃ D : ℕ, 0 < D ∧ ∀ (z : Ω) (n c : ℕ), (∀ τ ∈ U, τ z = z) → z ^ n * (q : Ω) ^ c = 1 → n ∣ c * D
def KumMove : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (U : Subgroup (G ℚ Ω)), IsOpen (U : Set (G ℚ Ω)) →
    ∀ ℓ q : ℕ, ℓ.Prime → 1 < q → ∃ j : ℕ, ∀ k, j ≤ k → ∀ ζ y : Ω, IsPrimitiveRoot ζ (ℓ ^ k) → y ^ ℓ ^ j = (q : Ω) →
      ∃ σ ∈ U, σ ζ = ζ ∧ σ y ≠ y
def OrdPrime : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (ℓ k q B : ℕ), ℓ.Prime → 1 < q →
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ℓ ^ k ∣ orderOf (q : ZMod p) ∧ ∀ A : ValuationSubring Ω, A.valuation (p : Ω) < 1 →
      ∀ h : Ω ≃+* Ω, (∀ z, h z ∈ A ↔ z ∈ A) → ∀ y : E, h (algebraMap E Ω y) = algebraMap E Ω y
def CharOrd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ℓ k : ℕ) (a : (ZMod p)ˣ), ℓ.Prime → ℓ ^ (k + 1) ∣ orderOf a →
    ∃ lam : (ZMod p)ˣ →* ℂˣ, lam (-1) = 1 ∧ orderOf (lam a) = ℓ ^ k
def UnrCharAt (f : ℕ) : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))),
    ∃ r : G (maximalRealSubfield E) Ω →* ℂˣ, Good r.ker ∧ RamSplit E r.ker ∧
      ∀ A : ValuationSubring Ω, IsPlaceOver A v → Ine (F := maximalRealSubfield E) A ≤ r.ker ∧
        ∀ φ : G (maximalRealSubfield E) Ω, IsFrob A (normV v) φ → orderOf (r φ) = f
def UnrCharPP : Prop := ∀ ℓ k : ℕ, ℓ.Prime → UnrCharAt (ℓ ^ k)
def FreshSplit : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (U : Subgroup (G (maximalRealSubfield E) Ω)),
    IsOpen (U : Set (G (maximalRealSubfield E) Ω)) →
    ∀ T : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield E))), T.Finite → ∀ n : ℕ, 0 < n →
    ∃ ψ : G (maximalRealSubfield E) Ω →* ℂˣ, Good ψ.ker ∧ RamSplit E ψ.ker ∧ ψ ^ n = 1 ∧
      (∀ t ∈ T, ∀ A : ValuationSubring Ω, IsPlaceOver A t → ∀ g ∈ Dec (F := maximalRealSubfield E) A, ψ g = 1) ∧
      ∃ u ∉ T, ∀ A : ValuationSubring Ω, IsPlaceOver A u → Dec (F := maximalRealSubfield E) A ≤ U ∧
        ∃ τ ∈ Ine (F := maximalRealSubfield E) A, orderOf (ψ τ) = n
end UpperTheory.Gal.UnramifiedFromSplittingCriterion


