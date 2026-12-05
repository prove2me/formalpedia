-- Prove2me | Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty
-- name    : WeilConjectures_ArtinApprox_ApproximationProperty
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:38.641168+00:00
-- url     : https://prove2.me/theorems/9846a7d7-896f-5efa-84fa-c6ecce9994bf
-- title:
--   Artin approximation properties of a ring
-- statement:
--   Let $A$ be a commutative ring and $I\subseteq A$ an ideal, with $I$-adic completion $\hat A$.
--   - `APIdeal A I`: for every finite system of polynomial equations $f\in A[Y_1,\dots,Y_N]^r$, every solution $\hat y\in\hat A^N$ and every $c$, there is a solution $y\in A^N$ with $y\equiv\hat y \bmod I^c\hat A$. For $A$ local, `AP A` is `APIdeal A 𝔪`.
--   - `AP₁Ideal A I` (resp. `AP₁ A`): for every finitely presented $A$-algebra $C$ and $A$-algebra map $\tau:C\to\hat A$, there is $\sigma:C\to A$ with the same reduction modulo $I$ (resp. to the residue field).
--   - `T_K K n` and `T_K' K n`: Artin approximation for henselian local $K$-subalgebras of $K[[x_1,\dots,x_n]]$ containing the variables, for solutions with zero constant term (resp. arbitrary).
--   - `ArtinApproxHyp K`: the henselization of every local ring essentially of finite type over $K$ with residue field finite over $K$ has property `APIdeal` for its maximal ideal.
--   - Complete rings have the approximation property (`apIdeal_of_isAdicComplete`).
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), Theorem 1.10 (perfect base field, closed points); the reduction to the forms `T_K` follows this project's plan; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization
import Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Artin approximation properties of a ring -/

noncomputable section

namespace WeilConjectures.ArtinApprox

open IsLocalRing MvPolynomial

universe u v

section Defs

variable (A : Type u) [CommRing A]

def APIdeal (I : Ideal A) : Prop :=
  ∀ (N r : ℕ) (f : Fin r → MvPolynomial (Fin N) A) (ŷ : Fin N → AdicCompletion I A),
    (∀ i, aeval ŷ (f i) = 0) → ∀ c : ℕ, ∃ y : Fin N → A, (∀ i, aeval y (f i) = 0) ∧
      ∀ j, algebraMap A (AdicCompletion I A) (y j) - ŷ j ∈
        (I ^ c).map (algebraMap A (AdicCompletion I A))

def AP [IsLocalRing A] : Prop :=
  APIdeal A (maximalIdeal A)

def AP₁Ideal (I : Ideal A) : Prop :=
  ∀ (C : Type u) [CommRing C] [Algebra A C] [Algebra.FinitePresentation A C]
    (τ : C →ₐ[A] AdicCompletion I A), ∃ σ : C →ₐ[A] A,
      (Ideal.Quotient.mkₐ A I).comp σ = (AdicCompletion.evalOneₐ I).comp τ

def AP₁ [IsLocalRing A] : Prop :=
  ∀ (C : Type u) [CommRing C] [Algebra A C] [Algebra.FinitePresentation A C]
    (τ : C →ₐ[A] AdicCompletion (maximalIdeal A) A), ∃ σ : C →ₐ[A] A,
      (residue A).comp σ.toRingHom =
        (AdicCompletion.evalOneₐ (maximalIdeal A)).toRingHom.comp τ.toRingHom

end Defs

section Implication

variable {A : Type u} [CommRing A]

theorem apIdeal_of_isAdicComplete (I : Ideal A) [IsAdicComplete I A] : APIdeal A I := by
  intro N r f ŷ hŷ c
  have hbij := AdicCompletion.of_bijective I A
  choose y hy using fun j ↦ hbij.2 (ŷ j)
  have hcomp : ∀ p : MvPolynomial (Fin N) A,
      algebraMap A (AdicCompletion I A) (aeval y p) = aeval ŷ p := by
    intro p
    have := MvPolynomial.comp_aeval (R := A) y (Algebra.ofId A (AdicCompletion I A))
    rw [← show (fun i ↦ Algebra.ofId A (AdicCompletion I A) (y i)) = ŷ from
      funext fun j ↦ hy j, ← this]
    rfl
  refine ⟨y, fun i ↦ hbij.1 ?_, fun j ↦ ?_⟩
  · exact (hcomp (f i)).trans ((hŷ i).trans (map_zero _).symm)
  · rw [show algebraMap A (AdicCompletion I A) (y j) = ŷ j from hy j, sub_self]
    exact Ideal.zero_mem _

end Implication

section Core

variable (K : Type u) [Field K]

def T_K (n : ℕ) : Prop :=
  ∀ (R : Subalgebra K (MvPowerSeries (Fin n) K)) [HenselianLocalRing R],
    (∀ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ∈ R) →
    (∀ x : R, x ∈ maximalIdeal R ↔ MvPowerSeries.constantCoeff (x : MvPowerSeries (Fin n) K) = 0) →
    ∀ (m r : ℕ) (f : Fin r → MvPolynomial (Fin n ⊕ Fin m) K)
      (ŷ : Fin m → MvPowerSeries (Fin n) K),
      (∀ j, MvPowerSeries.constantCoeff (ŷ j) = 0) →
      (∀ i, aeval (Sum.elim MvPowerSeries.X ŷ) (f i) = 0) →
      ∀ c : ℕ, ∃ yt : Fin m → R,
        (∀ i, aeval (Sum.elim MvPowerSeries.X fun j ↦ (yt j : MvPowerSeries (Fin n) K)) (f i) = 0) ∧
        ∀ j, (yt j : MvPowerSeries (Fin n) K) - ŷ j ∈
          Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ c

def T_K' (n : ℕ) : Prop :=
  ∀ (R : Subalgebra K (MvPowerSeries (Fin n) K)) [HenselianLocalRing R],
    (∀ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ∈ R) →
    (∀ x : R, x ∈ maximalIdeal R ↔ MvPowerSeries.constantCoeff (x : MvPowerSeries (Fin n) K) = 0) →
    ∀ (m r : ℕ) (f : Fin r → MvPolynomial (Fin n ⊕ Fin m) K)
      (ŷ : Fin m → MvPowerSeries (Fin n) K),
      (∀ i, aeval (Sum.elim MvPowerSeries.X ŷ) (f i) = 0) →
      ∀ c : ℕ, ∃ yt : Fin m → R,
        (∀ i, aeval (Sum.elim MvPowerSeries.X fun j ↦ (yt j : MvPowerSeries (Fin n) K)) (f i) = 0) ∧
        ∀ j, (yt j : MvPowerSeries (Fin n) K) - ŷ j ∈
          Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ c

variable {K}

theorem aeval_aeval_X_add_C {σ S : Type*} [CommRing S] [Algebra K S] (b : σ → K) (e : σ → S)
    (p : MvPolynomial σ K) :
    aeval e (aeval (fun v ↦ X v + C (b v)) p) =
      aeval (fun v ↦ e v + algebraMap K S (b v)) p := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext v
  simp [aeval_X]

theorem T_K.of_T_K' {n : ℕ} (h : T_K' K n) : T_K K n :=
  fun R _ hX hmax m r f ŷ _ hf c ↦ h R hX hmax m r f ŷ hf c

end Core

section Target

open WeilConjectures.Etale.Henselization

def ArtinApproxHyp (K : Type u) [Field K] : Prop :=
  ∀ (B : Type u) [CommRing B] [IsLocalRing B] [Algebra K B] [Algebra.EssFiniteType K B],
    Module.Finite K (ResidueField B) →
    APIdeal (pairHenselization (maximalIdeal B))
      ((maximalIdeal B).map (algebraMap B (pairHenselization (maximalIdeal B))))

end Target

end WeilConjectures.ArtinApprox


