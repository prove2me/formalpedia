-- Prove2me | Definitions.hex_90.hex_fe.Def_WeilConjectures_Etale_GaloisCartan
-- name    : WeilConjectures_Etale_GaloisCartan
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:46:59.095761+00:00
-- url     : https://prove2.me/theorems/90fed3d5-a334-5627-869a-a50891f9c59d
-- title:
--   Galois coverings as Cartan data on the étale site of a field
-- statement:
--   Let $K$ be a field (universe $0$) and $(\operatorname{Spec}K)_{ét}$ its small étale site.
--   - `basis K`: the étale objects $\operatorname{Spec}L$ for finite separable extensions $L/K$.
--   - `galoisCov K U`: for $U=\operatorname{Spec}L$, the one-member coverings $\operatorname{Spec}L'\to\operatorname{Spec}L$ with $L'/L$ finite Galois (and $L'/K$ finite separable).
--   - Every finite separable extension has a Galois closure (`exists_galois_closure`); points of étale objects come from finite separable extensions (`exists_field_point`); Galois coverings refine every covering sieve of an object of the basis (`refines`).
--   - `cartanData K`: these data form Cartan data for the étale topology of $\operatorname{Spec}K$.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 10.9 (tag 03F9): vanishing of higher Čech cohomology on a cofinal system of coverings implies vanishing of cohomology, p. 16. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_99.hex_cc.Def_WeilConjectures_Etale_CechInjectiveAcyclic
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_84.hex_2f.Def_WeilConjectures_Etale_GaloisNerve

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Galois coverings as Cartan data on the étale site of a field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian

namespace WeilConjectures.Etale.GaloisCech

open WeilConjectures.GaloisCohomology

set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K]

/-- The étale objects `Spec L` with `L/K` finite separable. -/
def basis : Set (SpecK K).Etale :=
  {U | ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
    (_ : Algebra.IsSeparable K L), U = etaleObj K L}

/-- The coverings `Spec L' → Spec L` with `L'/L` finite Galois. -/
def galoisCov (U : (SpecK K).Etale) : Set (Cech.Family.{1} U) :=
  {𝒰 | ∃ (L L' : Type) (_ : Field L) (_ : Field L') (_ : Algebra K L) (_ : Algebra K L')
    (_ : Algebra L L') (_ : IsScalarTower K L L') (_ : FiniteDimensional K L)
    (_ : FiniteDimensional K L') (_ : Algebra.IsSeparable K L) (_ : Algebra.IsSeparable K L')
    (_ : FiniteDimensional L L') (_ : IsGalois L L') (_ : U = etaleObj K L),
    HEq 𝒰 (galoisFamily K L L')}

lemma exists_galois_closure (L M : Type) [Field L] [Field M] [Algebra L M] [FiniteDimensional L M]
    [Algebra.IsSeparable L M] :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra L L') (_ : Algebra M L') (_ : IsScalarTower L M L')
      (_ : FiniteDimensional L L'), IsGalois L L' := by
  let F := SeparableClosure L
  let ι : M →ₐ[L] F := IsSepClosed.lift
  let : Algebra M F := ι.toRingHom.toAlgebra
  have : IsScalarTower L M F := IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  exact ⟨IntermediateField.normalClosure L M F, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance⟩

omit [Field K] in
lemma etaleHom_comp (K L M N : Type) [Field K] [Field L] [Field M] [Field N] [Algebra K L]
    [Algebra K M] [Algebra K N] [Algebra L M] [Algebra L N] [Algebra M N] [IsScalarTower K L M]
    [IsScalarTower K L N] [IsScalarTower K M N] [IsScalarTower L M N] [FiniteDimensional K L]
    [FiniteDimensional K M] [FiniteDimensional K N] [Algebra.IsSeparable K L]
    [Algebra.IsSeparable K M] [Algebra.IsSeparable K N] :
    etaleHom K M N ≫ etaleHom K L M = etaleHom K L N := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

lemma exists_field_point (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (W : (SpecK K).Etale) (g : W ⟶ etaleObj K L) (y : W.left) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (_ : Algebra L M) (_ : IsScalarTower K L M)
      (_ : FiniteDimensional K M) (_ : FiniteDimensional L M) (_ : Algebra.IsSeparable K M)
      (_ : Algebra.IsSeparable L M) (φ : etaleObj K M ⟶ W), φ ≫ g = etaleHom K L M := by
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  let R := Γ(W.left, V)
  let fV : Spec R ⟶ W.left := hV.fromSpec
  let h : Spec R ⟶ Spec (CommRingCat.of L) := fV ≫ g.left
  let φ : CommRingCat.of L ⟶ R := Spec.preimage h
  have hφ : Spec.map φ = h := Spec.map_preimage h
  have hEt : Etale (Spec.map φ) := by
    rw [hφ]
    show Etale (hV.fromSpec ≫ g.left)
    infer_instance
  have hRE : φ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).1 hEt
  let : Algebra L R := φ.hom.toAlgebra
  have : Algebra.Etale L R := RingHom.etale_algebraMap.mp hRE
  obtain ⟨I, _, Ai, _, _, e, hAi⟩ := (Algebra.Etale.iff_exists_algEquiv_prod L R).1 inferInstance
  obtain ⟨z, hz⟩ : y ∈ Set.range fV := by rw [hV.range_fromSpec]; exact hyV
  have hR : Nontrivial R := by
    by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    exact (PrimeSpectrum.instIsEmptyOfSubsingleton (R := R)).elim z
  obtain ⟨i0⟩ : Nonempty I := by
    by_contra hI
    rw [not_nonempty_iff] at hI
    have : Subsingleton R := e.toEquiv.subsingleton
    exact not_nontrivial R hR
  let M := Ai i0
  have : FiniteDimensional L M := (hAi i0).1
  have : Algebra.IsSeparable L M := (hAi i0).2
  let ψ : R →ₐ[L] M := (Pi.evalAlgHom L Ai i0).comp e.toAlgHom
  let : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K M := Module.Finite.trans L M
  have : Algebra.IsSeparable K M := Algebra.IsSeparable.trans K L M
  have hψφ : φ ≫ CommRingCat.ofHom ψ.toRingHom = CommRingCat.ofHom (algebraMap L M) := by
    ext x
    exact ψ.commutes x
  have hcomp : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ h =
      Spec.map (CommRingCat.ofHom (algebraMap L M)) := by
    rw [← hφ, ← Spec.map_comp, hψφ]
  have hcomm : (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ fV) ≫ W.hom = (etaleObj K M).hom := by
    rw [← MorphismProperty.Over.w g, Category.assoc, ← Category.assoc fV]
    change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ h ≫ Spec.map _ = Spec.map _
    rw [← Category.assoc, hcomp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ fV) hcomm trivial, ?_⟩
  apply MorphismProperty.Over.Hom.ext
  change (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ fV) ≫ g.left = Spec.map _
  rw [Category.assoc]
  exact hcomp

theorem refines (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (S : Sieve (etaleObj K L))
    (hS : S ∈ Scheme.smallEtaleTopology (SpecK K) (etaleObj K L)) :
    ∃ 𝒰 ∈ galoisCov K (etaleObj K L), ∀ i, S (𝒰.π i) := by
  obtain ⟨𝒰, _, hw, le⟩ := (Scheme.mem_smallGrothendieckTopology _ _).1 hS
  obtain ⟨pt⟩ : Nonempty (etaleObj K L).left := inferInstanceAs (Nonempty (Spec (CommRingCat.of L)))
  obtain ⟨i, y, -⟩ := 𝒰.exists_eq pt
  have hgS := le _ _ (Presieve.ofArrows.mk i)
  obtain ⟨M, _, _, _, _, _, _, _, _, φ, hφ⟩ :=
    exists_field_point K L ((𝒰.X i).asOverProp (SpecK K) (hw i)) ((𝒰.f i).asOverProp (SpecK K)) y
  obtain ⟨L', _, _, _, _, _, _⟩ := exists_galois_closure L M
  let : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K M L' := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K L M, ← IsScalarTower.algebraMap_apply L M L']
    rfl
  have : FiniteDimensional K L' := Module.Finite.trans L L'
  have : Algebra.IsSeparable L L' := IsGalois.to_isSeparable
  have : Algebra.IsSeparable K L' := Algebra.IsSeparable.trans K L L'
  refine ⟨galoisFamily K L L', ⟨L, L', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, rfl, HEq.rfl⟩, fun _ ↦ ?_⟩
  have hd := S.downward_closed hgS (etaleHom K M L' ≫ φ)
  have key : (etaleHom K M L' ≫ φ) ≫ (𝒰.f i).asOverProp (SpecK K) = etaleHom K L L' := by
    rw [Category.assoc]
    erw [hφ]
    exact etaleHom_comp K L M L'
  change S (etaleHom K L L')
  rw [← key]
  exact hd

/-- Cartan data on the étale site of `Spec K` given by finite separable extensions and Galois coverings. -/
def cartanData : Cech.CartanData (Scheme.smallEtaleTopology (SpecK K)) where
  𝔅 := basis K
  Cov := galoisCov K
  covering U _ 𝒰 h𝒰 := by
    obtain ⟨L, L', _, _, _, _, _, _, _, _, _, _, _, _, rfl, h⟩ := h𝒰
    obtain rfl := eq_of_heq h
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨PUnit.unit, ?_⟩
    obtain ⟨y⟩ : Nonempty (Spec (CommRingCat.of L')) := inferInstance
    exact ⟨y, Subsingleton.elim (α := Spec (CommRingCat.of L)) _ _⟩
  refines U hU S hS := by
    obtain ⟨L, _, _, _, _, rfl⟩ := hU
    exact refines K L S hS
  nerve_decomp U _ 𝒰 h𝒰 n σ := by
    obtain ⟨L, L', _, _, _, _, _, _, _, _, _, _, _, _, rfl, h⟩ := h𝒰
    obtain rfl := eq_of_heq h
    exact ⟨ULift.{1} (Fin n → Gal(L'/L)), fun _ ↦ etaleObj K L', fun g ↦ sheet K L L' n σ g.down,
      fun _ ↦ ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, rfl⟩,
      fun H ↦ bijective_sheet K L L' n σ H⟩

variable {K} {C : ∀ (L : Type) [Field L], Prop}

end WeilConjectures.Etale.GaloisCech


