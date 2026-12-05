-- Prove2me | Definitions.hex_4f.hex_76.Def_WeilConjectures_ArtinApprox_AlgPSUniv
-- name    : WeilConjectures_ArtinApprox_AlgPSUniv
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:12:45.269346+00:00
-- url     : https://prove2.me/theorems/4f76ce05-8391-52ce-83ed-c9223efa11d3
-- title:
--   The universal property of the henselization of a pair
-- statement:
--   For a pair $(A,I)$, a henselian local $A$-algebra $R$ with $IR\subseteq\mathfrak m_R$, and $A^h$ the henselization (a colimit of étale $A$-algebras $B_j$ with sections $B_j\to A/I$), the file introduces:
--
--   - `quotientToResidue`: $A/I\to R/\mathfrak m_R$;
--   - `nbhdSection j`: the section $B_j\to A/I$ of an étale neighbourhood, and `counitₐ`: the induced $A^h\to A/I$;
--   - `levelLift j`: the unique $A$-algebra map $B_j\to R$ lifting $B_j\to A/I\to R/\mathfrak m_R$, `homOf` and `liftCocone`;
--   - `pairHenselizationLift`: the induced $A$-algebra map $A^h\to R$.
--
--   It also proves that a local ring henselian along its maximal ideal is henselian local, that maps from an étale algebra to $R/\mathfrak m_R$ lift uniquely to $R$, and that $IA^h$ is maximal when $I$ is.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.7 (tag 04GK), p. 415. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_01.Def_WeilConjectures_Etale_HenselianPair
import Definitions.hex_28.hex_ad.Def_WeilConjectures_Etale_HenselizationPairLimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The universal property of the henselization of a pair -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits IsLocalRing
open WeilConjectures.Etale WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

theorem henselianLocalRing_of_henselianRing (R : Type*) [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] : HenselianLocalRing R where
  is_henselian f hf a₀ h₁ h₂ := HenselianRing.is_henselian f hf a₀ h₁ (h₂.map _)

theorem existsUnique_algHom_lift_of_etale {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] [Algebra.Etale A B] [Algebra A R] [HenselianLocalRing R]
    (σ : B →ₐ[A] R ⧸ maximalIdeal R) :
    ∃! τ : B →ₐ[A] R, (Ideal.Quotient.mkₐ A (maximalIdeal R)).comp τ = σ := by
  classical
  let σ' : TensorProduct A R B →ₐ[R] R ⧸ maximalIdeal R :=
    Algebra.TensorProduct.lift (Algebra.ofId R (R ⧸ maximalIdeal R)) σ
      (fun _ _ ↦ Commute.all _ _)
  obtain ⟨τ', hτ', huniq⟩ := HenselPair.existsUnique_lift_of_henselianLocalRing (A := R) σ'
  refine ⟨(τ'.restrictScalars A).comp Algebra.TensorProduct.includeRight, ?_, ?_⟩
  · ext b
    have := congr($hτ' ((1 : R) ⊗ₜ[A] b))
    simpa [σ'] using this
  · intro τ hτ
    have h : Algebra.TensorProduct.lift (AlgHom.id R R) τ (fun _ _ ↦ Commute.all _ _) = τ' := by
      refine huniq _ (Algebra.TensorProduct.ext' fun r b ↦ ?_)
      have := congr($hτ b)
      simp [σ', ← this]
    ext b
    rw [← h]
    simp

section Universal

variable {A : Type u} [CommRing A] (I : Ideal A)
variable {R : Type u} [CommRing R] [Algebra A R]

/-- The map `A ⧸ I → R ⧸ 𝔪_R`. -/
def quotientToResidue [IsLocalRing R] (hIR : I.map (algebraMap A R) ≤ maximalIdeal R) :
    A ⧸ I →ₐ[A] R ⧸ maximalIdeal R :=
  Ideal.Quotient.liftₐ I (Algebra.ofId A (R ⧸ maximalIdeal R)) fun a ha ↦ by
    rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply A R (R ⧸ maximalIdeal R),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hIR (Ideal.mem_map_of_mem _ ha)

/-- The section `B_j → A ⧸ I` of an étale neighbourhood of the pair. -/
def nbhdSection (j : PairNbhd I) : (pairAlg I).obj j →ₐ[A] A ⧸ I :=
  { algebraicHenselizationDiagramToTarget (henselizationQuotientMap I) j with
    commutes' := fun a ↦
      RingHom.congr_fun (algebraicHenselizationDiagramToTarget_comp_algebraMap _ j) a }

lemma nbhdSection_comp_map {j k : PairNbhd I} (a : j ⟶ k) :
    (nbhdSection I k).comp ((pairAlg I).map a).hom = nbhdSection I j := by
  have hk := algebraicHenselizationCounit_comp_ι (henselizationQuotientMap I) k
  have hj := algebraicHenselizationCounit_comp_ι (henselizationQuotientMap I) j
  have hw := colimit.w (pairAlg I) a
  refine AlgHom.ext fun x ↦ ?_
  change algebraicHenselizationDiagramToTarget _ k (((pairAlg I).map a).hom x) =
    algebraicHenselizationDiagramToTarget _ j x
  rw [← hk, ← hj]
  change _ = algebraicHenselizationCounit _ ((colimit.ι (pairAlg I) j).hom x)
  rw [← hw]
  rfl

/-- The map `A^h → A ⧸ I` from the henselization. -/
def counitₐ : pairHenselization I →ₐ[A] A ⧸ I :=
  { algebraicHenselizationCounit (henselizationQuotientMap I) with
    commutes' := fun a ↦
      RingHom.congr_fun (algebraicHenselizationCounit_comp_algebraMap _) a }

lemma counitₐ_comp_ι (j : PairNbhd I) :
    (counitₐ I).comp (colimit.ι (pairAlg I) j).hom = nbhdSection I j :=
  AlgHom.ext fun x ↦ RingHom.congr_fun
    (algebraicHenselizationCounit_comp_ι (henselizationQuotientMap I) j) x

lemma mem_map_iff_counitₐ_eq_zero (z : pairHenselization I) :
    z ∈ I.map (algebraMap A (pairHenselization I)) ↔ counitₐ I z = 0 := by
  rw [← algebraicHenselizationCounit_quotient_ker, RingHom.mem_ker]
  rfl

variable {I}

lemma mkₐ_comp_eq_of_le [IsLocalRing R] (hIR : I.map (algebraMap A R) ≤ maximalIdeal R)
    (ψ : pairHenselization I →ₐ[A] R) :
    (Ideal.Quotient.mkₐ A (maximalIdeal R)).comp ψ =
      (quotientToResidue I hIR).comp (counitₐ I) := by
  refine AlgHom.ext fun z ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (counitₐ I z)
  have hmem : z - algebraMap A (pairHenselization I) a ∈
      I.map (algebraMap A (pairHenselization I)) := by
    rw [mem_map_iff_counitₐ_eq_zero, map_sub, AlgHom.commutes, ← ha,
      Ideal.Quotient.algebraMap_eq, sub_self]
  have hψ : ψ (z - algebraMap A (pairHenselization I) a) ∈ maximalIdeal R := by
    refine hIR ?_
    have := Ideal.mem_map_of_mem ψ.toRingHom hmem
    rwa [Ideal.map_map, show ψ.toRingHom.comp (algebraMap A (pairHenselization I)) =
      algebraMap A R from ψ.comp_algebraMap] at this
  rw [map_sub, AlgHom.commutes] at hψ
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← ha]
  rw [Ideal.Quotient.eq.mpr hψ]
  rfl

variable [HenselianLocalRing R] (hIR : I.map (algebraMap A R) ≤ maximalIdeal R)

/-- The unique lift `B_j → R` of an étale neighbourhood. -/
def levelLift (j : PairNbhd I) : (pairAlg I).obj j →ₐ[A] R :=
  (existsUnique_algHom_lift_of_etale
    ((quotientToResidue I hIR).comp (nbhdSection I j))).exists.choose

lemma levelLift_spec (j : PairNbhd I) :
    (Ideal.Quotient.mkₐ A (maximalIdeal R)).comp (levelLift hIR j) =
      (quotientToResidue I hIR).comp (nbhdSection I j) :=
  (existsUnique_algHom_lift_of_etale _).exists.choose_spec

lemma eq_levelLift {j : PairNbhd I} (τ : (pairAlg I).obj j →ₐ[A] R)
    (hτ : (Ideal.Quotient.mkₐ A (maximalIdeal R)).comp τ =
      (quotientToResidue I hIR).comp (nbhdSection I j)) : τ = levelLift hIR j :=
  (existsUnique_algHom_lift_of_etale _).unique hτ (levelLift_spec hIR j)

/-- An algebra map as a morphism of `CommAlgCat A`. -/
abbrev homOf (Z : CommAlgCat.{u} A) (f : Z →ₐ[A] R) : Z ⟶ CommAlgCat.of A R :=
  CommAlgCat.ofHom f

/-- The cocone of lifts `B_j → R`. -/
def liftCocone : Cocone (pairAlg I) where
  pt := CommAlgCat.of A R
  ι :=
    { app := fun j ↦ homOf _ (levelLift hIR j)
      naturality := fun j k a ↦ by
        have : (levelLift hIR k).comp ((pairAlg I).map a).hom = levelLift hIR j := by
          refine eq_levelLift hIR _ ?_
          rw [← AlgHom.comp_assoc, levelLift_spec, AlgHom.comp_assoc, nbhdSection_comp_map]
        apply CommAlgCat.hom_ext
        rw [CommAlgCat.hom_comp, CommAlgCat.hom_comp]
        exact this }

/-- The `A`-algebra map from the henselization of `(A, I)` to a henselian local `R` with `I R ⊆ 𝔪_R`. -/
def pairHenselizationLift : pairHenselization I →ₐ[A] R :=
  (colimit.desc (pairAlg I) (liftCocone hIR)).hom

end Universal

section Local

variable {A : Type u} [CommRing A] (I : Ideal A)

theorem isMaximal_map_pairHenselization [I.IsMaximal] :
    (I.map (algebraMap A (pairHenselization I))).IsMaximal := by
  let := Ideal.Quotient.field I
  exact Ideal.Quotient.maximal_of_isField _
    (MulEquiv.isField (Field.toIsField (A ⧸ I)) (quotientEquiv I).toMulEquiv)

end Local

end WeilConjectures.ArtinApprox


