-- Prove2me | Definitions.hex_06.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPoints
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexPoints
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:18:49.597054+00:00
-- url     : https://prove2.me/theorems/06821f2e-49dc-460b-ae99-915ec08555a4
-- title:
--   Complex Points
-- statement:
--   Definitions and structural lemmas for Complex Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPoints.lean

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_89.Thm_P2M_GroundTheory_Heights__Heights_isClosed_setOf_mem_projPoint_1f3c9bbb2aa3
import Theorems.hex_0e.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_projPoint_conj_12ff8c9bed04
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
structure ProjScheme (A : Type u) [CommRing A] (N : ℕ) where

  X : Scheme.{u}

  ι : X ⟶ projectiveSpace A N

  isClosedImmersion : IsClosedImmersion ι
attribute [instance] ProjScheme.isClosedImmersion
namespace ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ}
def self (A : Type u) [CommRing A] (N : ℕ) : ProjScheme A N where
  X := projectiveSpace A N
  ι := 𝟙 _
  isClosedImmersion := inferInstance
variable (X : ProjScheme A N)
def ideal : HomogeneousIdeal (ProjSpace.grading A N) :=
  ProjectiveSpectrum.vanishingIdeal (Set.range X.ι.base)
lemma isClosed_range : IsClosed (Set.range X.ι.base) :=
  X.ι.isClosedEmbedding.isClosed_range
def complexPoints (ρ : A →+* ℂ) : Set (CP N) :=
  {v | projPoint ρ v ∈ Set.range X.ι.base}
lemma le_of_homogeneous (I : HomogeneousIdeal (ProjSpace.grading A N)) (x : projectiveSpace A N)
    (h : ∀ d, ∀ f ∈ ProjSpace.grading A N d, f ∈ I → f ∈ x.asHomogeneousIdeal) :
    (I : Set (MvPolynomial (Fin (N + 1)) A)) ⊆ x.asHomogeneousIdeal := by
  classical
  intro f hf
  rw [← DirectSum.sum_support_decompose (ProjSpace.grading A N) f]
  refine Ideal.sum_mem _ fun d _ => ?_
  exact h d _ (SetLike.coe_mem _) (I.isHomogeneous d hf)
theorem mem_complexPoints_iff (ρ : A →+* ℂ) (v : CP N) :
    v ∈ X.complexPoints ρ ↔ ∀ d, ∀ f ∈ ProjSpace.grading A N d, f ∈ X.ideal →
      f ∈ (projPoint ρ v).asHomogeneousIdeal := by
  have e : (Set.range X.ι.base : Set (ProjectiveSpectrum (ProjSpace.grading A N))) =
      ProjectiveSpectrum.zeroLocus _ (X.ideal : Set (MvPolynomial (Fin (N + 1)) A)) := by
    rw [ideal, ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact X.isClosed_range.closure_eq.symm
  change projPoint ρ v ∈ (Set.range X.ι.base : Set (ProjectiveSpectrum (ProjSpace.grading A N))) ↔ _
  rw [e]
  change (X.ideal : Set (MvPolynomial (Fin (N + 1)) A)) ⊆ (projPoint ρ v).asHomogeneousIdeal ↔ _
  constructor
  · intro h d f _ hf
    exact h hf
  · intro h
    exact le_of_homogeneous _ _ h
theorem isClosed_complexPoints (ρ : A →+* ℂ) : IsClosed (X.complexPoints ρ) := by
  have : X.complexPoints ρ = ⋂ d, ⋂ f ∈ {f | f ∈ ProjSpace.grading A N d ∧ f ∈ X.ideal},
      {v : CP N | f ∈ (projPoint ρ v).asHomogeneousIdeal} := by
    ext v
    simp only [mem_complexPoints_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_imp]
  rw [this]
  exact isClosed_iInter fun d => isClosed_biInter fun f hf => isClosed_setOf_mem_projPoint ρ hf.1
theorem isCompact_complexPoints (ρ : A →+* ℂ) : IsCompact (X.complexPoints ρ) :=
  (X.isClosed_complexPoints ρ).isCompact
instance (ρ : A →+* ℂ) : CompactSpace (X.complexPoints ρ) :=
  isCompact_iff_compactSpace.mp (X.isCompact_complexPoints ρ)
lemma conj_mem_complexPoints {ρ : A →+* ℂ} {v : CP N} (hv : v ∈ X.complexPoints ρ) :
    CP.conj v ∈ X.complexPoints ((starRingEnd ℂ).comp ρ) := by
  change projPoint ((starRingEnd ℂ).comp ρ) (CP.conj v) ∈ Set.range X.ι.base
  rw [projPoint_conj]
  exact hv
def conjPoint (ρ : A →+* ℂ) (x : X.complexPoints ρ) :
    X.complexPoints ((starRingEnd ℂ).comp ρ) :=
  ⟨CP.conj x.1, X.conj_mem_complexPoints x.2⟩
end ProjScheme
end
end GroundTheory.Heights₂.Heights


