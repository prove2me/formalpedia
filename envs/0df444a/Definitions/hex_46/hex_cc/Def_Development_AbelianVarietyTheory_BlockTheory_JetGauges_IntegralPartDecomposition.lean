-- Prove2me | Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
-- name    : Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:14:29.966824+00:00
-- url     : https://prove2.me/theorems/46cc8486-0622-4fa9-bf69-c685c703bdc9
-- title:
--   Integral Part Decomposition
-- statement:
--   Definitions and structural lemmas for Integral Part Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/IntegralPartDecomposition.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors Classical
open Module UniqueFactorizationMonoid IsDedekindDomain
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
variable {ι : Type} [Fintype ι]
def ratBasis (b : Basis ι ℤ (𝓞 E)) : Basis ι ℚ E :=
  b.localizationLocalization ℚ ℤ⁰ E
def dualBasis (b : Basis ι ℤ (𝓞 E)) : Basis ι ℚ E :=
  (ratBasis b).traceDual
def evalAt (σ : E →+* C) : E ⊗[ℚ] C →ₐ[ℚ] C :=
  Algebra.TensorProduct.productMap σ.toRatAlgHom (AlgHom.id ℚ C)
def idem (b : Basis ι ℤ (𝓞 E)) (τ : E →+* C) : E ⊗[ℚ] C :=
  ∑ i, ((b i : 𝓞 E) : E) ⊗ₜ[ℚ] τ (dualBasis b i)
def integralMap (E : Type) [Field E] [NumberField E] (R : Subring C) :
    (𝓞 E) ⊗[ℤ] R →ₐ[ℤ] E ⊗[ℚ] C :=
  Algebra.TensorProduct.productMap
    ((Algebra.TensorProduct.includeLeftRingHom (R := ℚ) (A := E) (B := C)).comp
      (algebraMap (𝓞 E) E)).toIntAlgHom
    ((Algebra.TensorProduct.includeRight (R := ℚ) (A := E) (B := C)).toRingHom.comp
      R.subtype).toIntAlgHom
def integralPart (E : Type) [Field E] [NumberField E] (R : Subring C) : Subring (E ⊗[ℚ] C) :=
  (integralMap E R).toRingHom.range
def Induces (O : ValuationSubring C) (τ : E →+* C) (w : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ a : 𝓞 E, a ∈ w.asIdeal ↔ O.valuation (τ (a : E)) < 1
def placeEmbeddings (O : ValuationSubring C) (w : HeightOneSpectrum (𝓞 E)) :
    Finset (E →+* C) :=
  Finset.univ.filter fun τ => Induces O τ w
def placeIdem (b : Basis ι ℤ (𝓞 E)) (O : ValuationSubring C) (w : HeightOneSpectrum (𝓞 E)) :
    E ⊗[ℚ] C :=
  ∑ τ ∈ placeEmbeddings O w, idem b τ
def differentExp_vw (w : HeightOneSpectrum (𝓞 E)) : ℕ :=
  (normalizedFactors (differentIdeal ℤ (𝓞 E))).count w.asIdeal
def ramExp (p : ℕ) (w : HeightOneSpectrum (𝓞 E)) : ℕ :=
  (normalizedFactors (Ideal.span {(p : 𝓞 E)})).count w.asIdeal
def ValGeDifferent_vp (O : ValuationSubring C) (p : ℕ) (w : HeightOneSpectrum (𝓞 E)) (c : C) :
    Prop :=
  O.valuation c ^ ramExp p w ≤ O.valuation (p : C) ^ differentExp_vw w
def EvalClaim (b : Basis ι ℤ (𝓞 E)) (τ : E →+* C) : Prop :=
  evalAt τ (idem b τ) = 1 ∧ ∀ σ : E →+* C, σ ≠ τ → evalAt σ (idem b τ) = 0
def IdemClaim (b : Basis ι ℤ (𝓞 E)) (τ : E →+* C) : Prop :=
  IsIdempotentElem (idem b τ) ∧
    (∀ σ : E →+* C, σ ≠ τ → idem b σ * idem b τ = 0) ∧
    (∀ a : E, (a ⊗ₜ[ℚ] (1 : C)) * idem b τ = ((1 : E) ⊗ₜ[ℚ] τ a) * idem b τ) ∧
    ∑ σ : E →+* C, idem b σ = 1
def DifferentClaim (b : Basis ι ℤ (𝓞 E)) (τ : E →+* C) : Prop :=
  ∀ R : Subring C, (∀ a : 𝓞 E, τ (a : E) ∈ R) →
    ∀ δ ∈ differentIdeal ℤ (𝓞 E),
      ((1 : E) ⊗ₜ[ℚ] τ (δ : E)) * idem b τ ∈ integralPart E R
def DifferentClaim_vp (b : Basis ι ℤ (𝓞 E)) (τ : E →+* C) : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ O : ValuationSubring C, O.valuation (p : C) < 1 →
    ∀ w : HeightOneSpectrum (𝓞 E), Induces O τ w →
      ∀ c : C, ValGeDifferent_vp O p w c →
        ((1 : E) ⊗ₜ[ℚ] c) * idem b τ ∈ integralPart E O.toSubring
def PlaceClaim (C : Type) [Field C] [CharZero C] (b : Basis ι ℤ (𝓞 E)) : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ O : ValuationSubring C, O.valuation (p : C) < 1 →
    ∀ w : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ w.asIdeal →
      (placeEmbeddings O w).Nonempty ∧
      placeIdem b O w ∈ integralPart E O.toSubring ∧
      (∀ σ : E →+* C, Induces O σ w → evalAt σ (placeIdem b O w) = 1) ∧
      (∀ σ : E →+* C, ¬ Induces O σ w → evalAt σ (placeIdem b O w) = 0)
def IdempotentBound : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (C : Type) [Field C] [CharZero C] [IsAlgClosed C]
    (ι : Type) [Fintype ι] (b : Basis ι ℤ (𝓞 E)),
    (∀ τ : E →+* C, EvalClaim b τ ∧ IdemClaim b τ ∧ DifferentClaim b τ ∧ DifferentClaim_vp b τ) ∧
      PlaceClaim C b
end GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition


