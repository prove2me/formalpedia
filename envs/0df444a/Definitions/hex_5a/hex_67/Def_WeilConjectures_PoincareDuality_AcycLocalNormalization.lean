-- Prove2me | Definitions.hex_5a.hex_67.Def_WeilConjectures_PoincareDuality_AcycLocalNormalization
-- name    : WeilConjectures_PoincareDuality_AcycLocalNormalization
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:39.029734+00:00
-- url     : https://prove2.me/theorems/5a67251c-408a-5dd6-9d34-afb3aee28df9
-- title:
--   Finite normalization and ind-étale algebras
-- statement:
--   - `FiniteNormalization B`: the integral closure of the domain $B$ in its fraction field is finite over $B$.
--   - `IndEtale C D`: $D$ is a filtered colimit of étale $C$-algebras.
--   Auxiliary results on fraction fields of quotients (`injective_algebraMap_frac`) and on the generic fibre of a finite algebra being artinian and reduced (`artinian_reduced_stage`).
-- source:
--   Stacks Project, Tag 0CBM; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture, I, p. 77 (K1); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Smooth.IntegralClosure
import Definitions.hex_f7.hex_99.Def_WeilConjectures_Etale_ColimitDescent
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite normalization and ind-étale algebras -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WeilConjectures.Etale
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.Normalization

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

def FiniteNormalization (B : Type) [CommRing B] [IsDomain B] : Prop :=
  Module.Finite B (integralClosure B (FractionRing B))

def IndEtale (C D : Type) [CommRing C] [CommRing D] [Algebra C D] : Prop :=
  ∀ s : Finset D, ∃ (R : Type) (_ : CommRing R) (_ : Algebra C R) (_ : Algebra.Etale C R)
    (f : R →ₐ[C] D), ∀ x ∈ s, x ∈ f.range

section Core

open Polynomial TensorProduct

variable {C D : Type} [CommRing C] [IsDomain C] [CommRing D] [Algebra C D]
  (q : Ideal D) [q.IsPrime]

lemma injective_algebraMap_frac (hq : q.comap (algebraMap C D) = ⊥) :
    Function.Injective (algebraMap C (FractionRing (D ⧸ q))) := by
  rw [IsScalarTower.algebraMap_eq C (D ⧸ q) (FractionRing (D ⧸ q))]
  refine (IsFractionRing.injective (D ⧸ q) (FractionRing (D ⧸ q))).comp ?_
  intro c₁ c₂ h
  have h' : algebraMap C D (c₁ - c₂) ∈ q := by
    rw [map_sub]
    exact Ideal.Quotient.eq.mp h
  have : c₁ - c₂ ∈ q.comap (algebraMap C D) := h'
  rwa [hq, Ideal.mem_bot, sub_eq_zero] at this

variable (R : Type) [CommRing R] [Algebra C R] [Algebra.Etale C R]

lemma artinian_reduced_stage :
    IsArtinianRing (FractionRing C ⊗[C] R) ∧ IsReduced (FractionRing C ⊗[C] R) := by
  haveI : Algebra.Etale (FractionRing C) (FractionRing C ⊗[C] R) := inferInstance
  haveI : Algebra.EssFiniteType (FractionRing C) (FractionRing C ⊗[C] R) := inferInstance
  haveI : Module.Finite (FractionRing C) (FractionRing C ⊗[C] R) :=
    Algebra.FormallyUnramified.finite_of_free (FractionRing C) _
  exact ⟨IsArtinianRing.of_finite (FractionRing C) _,
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing C) _⟩

lemma isAlgebraic_stage (r : R) : IsAlgebraic C ((1 : FractionRing C) ⊗ₜ[C] r) := by
  haveI : Module.Finite (FractionRing C) (FractionRing C ⊗[C] R) :=
    Algebra.FormallyUnramified.finite_of_free (FractionRing C) _
  rw [IsFractionRing.isAlgebraic_iff C (FractionRing C)]
  exact (Algebra.IsIntegral.isIntegral _).isAlgebraic

end Core

structure IndEtaleQuot (B : Type) [CommRing B] where

  C : Type
  [ringC : CommRing C]
  [domC : IsDomain C]
  finC : FiniteNormalization C

  D : Type
  [ringD : CommRing D]
  [algD : Algebra C D]
  [noeth : IsNoetherianRing D]
  indEtale : IndEtale C D

  q : Ideal D
  [prime : q.IsPrime]
  liesOver : q.comap (algebraMap C D) = ⊥

  e : B ≃+* D ⧸ q

attribute [instance] IndEtaleQuot.ringC IndEtaleQuot.domC IndEtaleQuot.ringD IndEtaleQuot.algD
  IndEtaleQuot.noeth IndEtaleQuot.prime

section Model

variable {S₀ : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S₀)

lemma ιR_mem_range_of_hom {R R' : CommRingCat.{0}} {g : Spec R ⟶ S₀} [Etale g]
    {ψ : R ⟶ CommRingCat.of Ω} {h : Spec.map ψ ≫ g = s} {g' : Spec R' ⟶ S₀} [Etale g']
    {ψ' : R' ⟶ CommRingCat.of Ω} {h' : Spec.map ψ' ≫ g' = s}
    (b : specNbhd s R' g' ψ' h' ⟶ specNbhd s R g ψ h) (r : R) :
    ιR s R g ψ h r ∈ Set.range (ιR s R' g' ψ' h') := by
  refine ⟨(Scheme.ΓSpecIso R').hom ((shDiagram s).map b.op ((Scheme.ΓSpecIso R).inv r)), ?_⟩
  have := congrArg (fun φ ↦ (CommRingCat.Hom.hom φ) ((Scheme.ΓSpecIso R).inv r))
    (map_ιR s R' g' ψ' h' b)
  exact this

lemma exists_common_stage (R₀ : CommRingCat.{0}) (g₀ : Spec R₀ ⟶ S₀) [Etale g₀]
    (ψ₀ : R₀ ⟶ CommRingCat.of Ω) (h₀ : Spec.map ψ₀ ≫ g₀ = s) (T : Finset (OSh s)) :
    ∃ (R' : CommRingCat.{0}) (g' : Spec R' ⟶ S₀) (_ : Etale g') (ψ' : R' ⟶ CommRingCat.of Ω)
      (h' : Spec.map ψ' ≫ g' = s) (_ : specNbhd s R' g' ψ' h' ⟶ specNbhd s R₀ g₀ ψ₀ h₀),
      ∀ x ∈ T, x ∈ Set.range (ιR s R' g' ψ' h') := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨R₀, g₀, inferInstance, ψ₀, h₀, 𝟙 _, by simp⟩
  | insert x T _ ih =>
    obtain ⟨R₁, g₁, hg₁, ψ₁, h₁, b₁, hT⟩ := ih
    obtain ⟨Rx, gx, hgx, ψx, hx, rx, rfl⟩ := exists_ιR s x
    obtain ⟨R₂, g₂, hg₂, ψ₂, h₂, ⟨b₂⟩⟩ := exists_specNbhd s
      (IsCofiltered.min (specNbhd s R₁ g₁ ψ₁ h₁) (specNbhd s Rx gx ψx hx))
    refine ⟨R₂, g₂, inferInstance, ψ₂, h₂, b₂ ≫ IsCofiltered.minToLeft _ _ ≫ b₁, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyT
    · exact ιR_mem_range_of_hom s (b₂ ≫ IsCofiltered.minToRight _ _) rx
    · obtain ⟨r, rfl⟩ := hT y hyT
      exact ιR_mem_range_of_hom s (b₂ ≫ IsCofiltered.minToLeft _ _) r

lemma ιR_comp_preimage {R R' : CommRingCat.{0}} {g : Spec R ⟶ S₀} [Etale g]
    {ψ : R ⟶ CommRingCat.of Ω} {h : Spec.map ψ ≫ g = s} {g' : Spec R' ⟶ S₀} [Etale g']
    {ψ' : R' ⟶ CommRingCat.of Ω} {h' : Spec.map ψ' ≫ g' = s}
    (b : specNbhd s R' g' ψ' h' ⟶ specNbhd s R g ψ h) :
    Spec.preimage b.1.left ≫ ιR s R' g' ψ' h' = ιR s R g ψ h := by
  have hm := map_ιR s R' g' ψ' h' b
  have key : Spec.preimage b.1.left =
      (Scheme.ΓSpecIso R).inv ≫ b.1.left.appTop ≫ (Scheme.ΓSpecIso R').hom := by
    conv_rhs => rw [← Spec.map_preimage b.1.left]
    rw [Scheme.ΓSpecIso_naturality (Spec.preimage b.1.left), Iso.inv_hom_id_assoc]
  calc Spec.preimage b.1.left ≫ ιR s R' g' ψ' h'
      = (Scheme.ΓSpecIso R).inv ≫ ((shDiagram s).map b.op ≫ (Scheme.ΓSpecIso R').hom ≫
          ιR s R' g' ψ' h') := by rw [key]; simp only [Category.assoc]; rfl
    _ = ιR s R g ψ h := by rw [hm]; rfl

end Model

section Transport

open Polynomial TensorProduct

theorem indEtale_of_stage {R₀ A R' : Type} [CommRing R₀] [CommRing A] [Algebra R₀ A] [CommRing R']
    [Algebra R₀ R'] [Algebra.Etale R₀ R'] (hA : IndEtale R₀ A) (f' : R' →ₐ[R₀] A) :
    letI := f'.toRingHom.toAlgebra; IndEtale R' A := by
  letI : Algebra R' A := f'.toRingHom.toAlgebra
  haveI : IsScalarTower R₀ R' A := IsScalarTower.of_algebraMap_eq fun x ↦ (f'.commutes x).symm
  intro T
  obtain ⟨R'', h₁, h₂, h₃, f'', hf''⟩ := hA T
  let F : R' ⊗[R₀] R'' →ₐ[R'] A :=
    Algebra.TensorProduct.lift (Algebra.ofId R' A) f'' fun _ _ ↦ Commute.all _ _
  refine ⟨R' ⊗[R₀] R'', inferInstance, inferInstance, inferInstance, F, fun x hx ↦ ?_⟩
  obtain ⟨r, hr⟩ := (AlgHom.mem_range f'').1 (hf'' x hx)
  refine (AlgHom.mem_range F).2 ⟨1 ⊗ₜ r, ?_⟩
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, hr]

variable {R' A : Type} [CommRing R'] [CommRing A] [Algebra R' A]

def adjoinRootMap (g' : R'[X]) : AdjoinRoot g' →+* AdjoinRoot (g'.map (algebraMap R' A)) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap R' A)) (AdjoinRoot.root _)
    (by rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])

lemma adjoinRootMap_of (g' : R'[X]) (r : R') :
    adjoinRootMap (A := A) g' (AdjoinRoot.of g' r) = AdjoinRoot.of _ (algebraMap R' A r) :=
  AdjoinRoot.lift_of _

lemma adjoinRootMap_root (g' : R'[X]) :
    adjoinRootMap (A := A) g' (AdjoinRoot.root g') = AdjoinRoot.root _ :=
  AdjoinRoot.lift_root _

end Transport

end WeilConjectures.PoincareDuality.Normalization


