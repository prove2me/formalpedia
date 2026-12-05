-- Prove2me | Definitions.hex_9f.hex_a9.Def_WeilConjectures_ArtinApprox_ApproximationPropertyHeavy1
-- name    : WeilConjectures_ArtinApprox_ApproximationPropertyHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:24:58.665066+00:00
-- url     : https://prove2.me/theorems/9fa92843-9c6e-5815-8e84-c28abfa72f0b
-- title:
--   The Artin approximation property implies lifting of algebra maps
-- statement:
--   If a ring $A$ has the approximation property `APIdeal A I`, then for every finitely presented $A$-algebra $C$ and every $A$-algebra map $\tau:C\to\hat A$ there is $\sigma:C\to A$ agreeing with $\tau$ modulo $I$; hence `AP₁Ideal A I`, and for local rings `AP A → AP₁ A`. Under `ArtinApproxHyp K`, this applies to the henselization of a local ring essentially of finite type over $K$ with residue field finite over $K$.
--
--   **Formalization Note.** Companion file of `WeilConjectures_ArtinApprox_ApproximationProperty`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   M. Artin, Publ. Math. IHÉS 36 (1969), §1; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Theorems.hex_e5.hex_a3.Thm_WeilConjectures_ArtinApprox_APIdeal_exists_algHom
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Artin approximation property implies lifting of algebra maps -/

noncomputable section

namespace WeilConjectures.ArtinApprox

open IsLocalRing MvPolynomial

universe u v

section Implication

variable {A : Type u} [CommRing A]

theorem APIdeal.exists_algHom_comp_eq {I : Ideal A} (hA : APIdeal A I) {C : Type v} [CommRing C]
    [Algebra A C] [Algebra.FinitePresentation A C] (τ : C →ₐ[A] AdicCompletion I A) :
    ∃ σ : C →ₐ[A] A, (Ideal.Quotient.mkₐ A I).comp σ = (AdicCompletion.evalOneₐ I).comp τ := by
  obtain ⟨σ, hσ⟩ := hA.exists_algHom τ 1
  refine ⟨σ, AlgHom.ext fun x ↦ ?_⟩
  have hle : (I ^ 1).map (algebraMap A (AdicCompletion I A)) ≤
      RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom := by
    rw [pow_one, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply,
      AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  have h := hle (hσ x)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, ← RingHom.comp_apply,
    AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk] at h
  exact h

theorem APIdeal.ap₁Ideal {I : Ideal A} (hA : APIdeal A I) : AP₁Ideal A I :=
  fun _ _ _ _ τ ↦ hA.exists_algHom_comp_eq τ

theorem AP.exists_algHom_residue_comp_eq [IsLocalRing A] (hA : AP A) {C : Type v} [CommRing C]
    [Algebra A C] [Algebra.FinitePresentation A C]
    (τ : C →ₐ[A] AdicCompletion (maximalIdeal A) A) :
    ∃ σ : C →ₐ[A] A, (residue A).comp σ.toRingHom =
      (AdicCompletion.evalOneₐ (maximalIdeal A)).toRingHom.comp τ.toRingHom := by
  obtain ⟨σ, hσ⟩ := APIdeal.exists_algHom_comp_eq hA τ
  exact ⟨σ, RingHom.ext fun x ↦ AlgHom.congr_fun hσ x⟩

theorem AP.ap₁ [IsLocalRing A] (hA : AP A) : AP₁ A :=
  fun _ _ _ _ τ ↦ hA.exists_algHom_residue_comp_eq τ

end Implication

section Target

open WeilConjectures.Etale.Henselization

theorem ArtinApproxHyp.exists_algHom_comp_eq {K : Type u} [Field K] (hK : ArtinApproxHyp K)
    (B : Type u) [CommRing B] [IsLocalRing B] [Algebra K B] [Algebra.EssFiniteType K B]
    (hB : Module.Finite K (ResidueField B)) {C : Type v} [CommRing C]
    [Algebra (pairHenselization (maximalIdeal B)) C]
    [Algebra.FinitePresentation (pairHenselization (maximalIdeal B)) C]
    (τ : C →ₐ[pairHenselization (maximalIdeal B)] AdicCompletion
      ((maximalIdeal B).map (algebraMap B (pairHenselization (maximalIdeal B))))
      (pairHenselization (maximalIdeal B))) :
    ∃ σ : C →ₐ[pairHenselization (maximalIdeal B)] pairHenselization (maximalIdeal B),
      (Ideal.Quotient.mkₐ _ _).comp σ = (AdicCompletion.evalOneₐ _).comp τ :=
  (hK B hB).exists_algHom_comp_eq τ

theorem ArtinApproxHyp.ap₁Ideal {K : Type u} [Field K] (hK : ArtinApproxHyp K)
    (B : Type u) [CommRing B] [IsLocalRing B] [Algebra K B] [Algebra.EssFiniteType K B]
    (hB : Module.Finite K (ResidueField B)) :
    AP₁Ideal (pairHenselization (maximalIdeal B))
      ((maximalIdeal B).map (algebraMap B (pairHenselization (maximalIdeal B)))) :=
  (hK B hB).ap₁Ideal

end Target

end WeilConjectures.ArtinApprox


