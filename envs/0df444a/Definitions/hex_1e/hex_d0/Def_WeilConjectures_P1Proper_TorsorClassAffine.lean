-- Prove2me | Definitions.hex_1e.hex_d0.Def_WeilConjectures_P1Proper_TorsorClassAffine
-- name    : WeilConjectures_P1Proper_TorsorClassAffine
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:06:03.520049+00:00
-- url     : https://prove2.me/theorems/1ed00988-88ea-539d-9c0a-9753a12057ed
-- title:
--   Finite étale torsors from descended algebras over an affine scheme
-- statement:
--   For $Z\cong\operatorname{Spec}R$, a faithfully flat étale $R$-algebra $S$ and a descent cocycle $E$ for the finite abelian group $\iota$, with descended algebra $C$, the file introduces `SpecC E`, `pC`: $\operatorname{Spec}C\to Z$ (finite, étale, surjective), the translation action `actC`, `ptRing` (points with values in residue fields), the pointwise torsor `affPt` and the finite étale torsor `affTorsor`, `hLCf` (the tautological locally constant function) and `LCiso` ($\underline A\cong\underline B$ from $A\cong B$). It proves that the tautological section $z$ is equivariant.
-- source:
--   Stacks Project, chapter Descent (chapter PDF compiled 2026-07-14), Proposition 3.9 (tag 023N), p. 8. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_dc.hex_4b.Def_WeilConjectures_Etale_TorsorCover
import Definitions.hex_7b.hex_a0.Def_WeilConjectures_P1Proper_TorsorClassPullback
import Definitions.hex_f9.hex_43.Def_WeilConjectures_P1Proper_TorsorDescentTranslations

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite étale torsors from descended algebras over an affine scheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale TensorProduct

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

universe u

section Tors

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (θ : Z ≅ SpecR R)
  {S : Type u} [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
  {ι : Type u} [AddCommGroup ι] [Fintype ι] [DecidableEq ι] (E : TorsorCocycle R S ι)

/-- `Spec` of the descended algebra. -/
abbrev SpecC : Scheme.{u} := Spec (CommRingCat.of (descAlg E))

/-- The morphism `Spec C → Z`. -/
abbrev pC : SpecC E ⟶ Z := Spec.map (CommRingCat.ofHom (algebraMap R (descAlg E))) ≫ θ.inv

/-- The translation action on `Spec C`. -/
abbrev actC (a : ι) : SpecC E ⟶ SpecC E := Spec.map (CommRingCat.ofHom (transl E a).toRingHom)

lemma actC_add (a b : ι) : actC E (a + b) = actC E a ≫ actC E b := by
  rw [actC, actC, actC, ← Spec.map_comp, ← CommRingCat.ofHom_comp, transl_add]
  rfl

lemma actC_zero : actC E 0 = 𝟙 _ := by
  rw [actC, transl_zero]
  exact Spec.map_id _

lemma actC_pC (a : ι) : actC E a ≫ pC θ E = pC θ E := by
  rw [actC, pC, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3

/-- The ring map of a point with values in a residue field. -/
def ptRing {Y : Scheme.{u}} {y : Y} (x : Spec (Y.residueField y) ⟶ SpecC E) :
    descAlg E →+* Y.residueField y :=
  (ringOf x ≫ (Scheme.ΓSpecIso (Y.residueField y)).hom).hom

lemma eq_of_ptRing {Y : Scheme.{u}} {y : Y} (x x' : Spec (Y.residueField y) ⟶ SpecC E)
    (h : ptRing E x = ptRing E x') : x = x' := by
  have h' : ringOf x = ringOf x' := by
    have := congrArg (fun f ↦ CommRingCat.ofHom f ≫ (Scheme.ΓSpecIso (Y.residueField y)).inv) h
    simpa [ptRing] using this
  rw [eq_toSpecΓ_comp x, eq_toSpecΓ_comp x', h']

lemma ptRing_comp_actC {Y : Scheme.{u}} {y : Y} (x : Spec (Y.residueField y) ⟶ SpecC E) (a : ι) :
    ptRing E (x ≫ actC E a) = (ptRing E x).comp (transl E a).toRingHom := by
  rw [ptRing, ptRing, ringOf_comp_Spec_map]
  rfl

lemma ptRing_algebraMap {Y : Scheme.{u}} {y : Y} (x x' : Spec (Y.residueField y) ⟶ SpecC E)
    (h : x ≫ pC θ E = x' ≫ pC θ E) :
    (ptRing E x).comp (algebraMap R (descAlg E)) = (ptRing E x').comp (algebraMap R (descAlg E)) := by
  have h1 : x ≫ Spec.map (CommRingCat.ofHom (algebraMap R (descAlg E))) =
      x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R (descAlg E))) := by
    rw [← cancel_mono θ.inv]
    simpa only [Category.assoc] using h
  have h2 := congrArg ringOf h1
  rw [ringOf_comp_Spec_map, ringOf_comp_Spec_map] at h2
  have h3 := congrArg (fun f ↦ (f ≫ (Scheme.ΓSpecIso (Y.residueField y)).hom).hom) h2
  simpa [ptRing] using h3

variable [Module.Flat R S] [Algebra.Etale R S]

/-- `Spec C → Z` is finite. Registered as an instance. -/
instance isFinite_pC : IsFinite (pC θ E) := by
  have : Module.Finite R (descAlg E) := finite_descAlg E
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (descAlg E)))) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  infer_instance

/-- `Spec C → Z` is étale. Registered as an instance. -/
instance etale_pC : AlgebraicGeometry.Etale (pC θ E) := by
  have : Algebra.Etale R (descAlg E) := etale_descAlg E
  infer_instance

lemma surj_pC : Function.Surjective (pC θ E).base := by
  have : Module.FaithfullyFlat R (descAlg E) := faithfullyFlat_descAlg E
  have h1 : Function.Surjective (Spec.map (CommRingCat.ofHom (algebraMap R (descAlg E)))).base := by
    intro P
    obtain ⟨Q, hQ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
      (A := R) (B := descAlg E) P
    exact ⟨Q, by rw [Spec.map_base]; exact hQ⟩
  exact (θ.inv.homeomorph.surjective).comp h1

variable {M : Ab.{u + 1}} (ψ : ι ≃+ M)

/-- The pointwise torsor structure on `Spec C → Z`. -/
def affPt : PtTorsor Z M where
  E := SpecC E
  p := pC θ E
  isFinite_p := inferInstance
  etale_p := inferInstance
  act m := actC E (ψ.symm m)
  act_p m := actC_pC θ E _
  act_zero := by rw [map_zero, actC_zero]
  act_add m n := by rw [map_add, actC_add]
  free_pt Y y x m hx := by
    have h1 : (ptRing E x).comp (transl E (ψ.symm m)).toRingHom = ptRing E x := by
      rw [← ptRing_comp_actC, hx]
    have := eq_zero_of_comp_transl (ptRing E x) _ h1
    simpa using this
  trans_pt Y y x x' h := by
    obtain ⟨a, ha⟩ := exists_eq_comp_transl (ptRing E x) (ptRing E x') (ptRing_algebraMap θ E x x' h)
    refine ⟨ψ a, eq_of_ptRing E _ _ ?_⟩
    rw [ptRing_comp_actC, ha, AddEquiv.symm_apply_apply]

/-- The finite étale torsor `Spec C → Z`. -/
def affTorsor : FEtTorsor Z M := (affPt θ E ψ).toFEt (surj_pC θ E)

end Tors

section Taut

variable {R : Type u} [CommRing R] {ι : Type u} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]
  {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  {s : ToType ((Sq (X := Z) (coef ι)).X₃.obj.obj (op (topEtale Z)))}
  {x : ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ S)))}

/-- The tautological locally constant function on `S ⊗_R C`. -/
abbrev hLCf (hx : Lifts s x) :
    ToType ((LocConstU.LC (X := Z) (coef ι)).obj.obj (op (obj θ (S ⊗[R] Cd hx)))) :=
  (lcOf ((isOrthFamily_single (S := S)).map
    (descEquiv (cocycleOf hx)).symm.toAlgHom.toRingHom)).map ULift.up

theorem act_z (hx : Lifts s x) (z : ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ (Cd hx)))))
    (hz : (Sq (coef ι)).X₂.obj.map (homOf θ (Algebra.TensorProduct.includeRight :
          Cd hx →ₐ[R] S ⊗[R] Cd hx)).op z =
        (Sq (coef ι)).X₂.obj.map (homOf θ (Algebra.TensorProduct.includeLeft (S := R) :
          S →ₐ[R] S ⊗[R] Cd hx)).op x + (Sq (coef ι)).f.hom.app _ (hLCf hx)) (a : ι) :
    (Sq (coef ι)).X₂.obj.map (homOf θ (transl (cocycleOf hx) a)).op z =
      z + (Sq (coef ι)).f.hom.app _ (cst (obj θ (Cd hx)) (ULift.up a : coef ι)) := by
  set E := cocycleOf hx
  set C := Cd hx
  set incR : C →ₐ[R] S ⊗[R] C := Algebra.TensorProduct.includeRight with hincR
  set incL : S →ₐ[R] S ⊗[R] C := Algebra.TensorProduct.includeLeft (S := R) with hincL
  set p : obj θ (S ⊗[R] C) ⟶ obj θ C := homOf θ incR with hp
  set q : obj θ (S ⊗[R] C) ⟶ obj θ S := homOf θ incL with hq
  let act' : obj θ (S ⊗[R] C) ⟶ obj θ (S ⊗[R] C) := homOf θ (tensorTransl E a)
  have hcov : Set.range p.left = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro P
    obtain ⟨Q, hQ⟩ := surjective_comap_includeRight (R := R) (S := S) (C := C) P
    exact ⟨Q, (homOf_left_apply incR Q).trans hQ⟩
  have h1 : p ≫ homOf θ (transl E a) = act' ≫ p := by
    rw [homOf_comp, homOf_comp]
    congr 1
  have h2 : act' ≫ q = q := by
    rw [homOf_comp]
    congr 1
  have h3 : (LocConstU.LC (X := Z) (coef ι)).obj.map act'.op (hLCf hx) =
      hLCf hx + cst (obj θ (S ⊗[R] Cd hx)) (ULift.up a : coef ι) := by
    apply LocallyConstant.ext
    intro P
    change ULift.up (lcOf _ (act'.left P)) = ULift.up (lcOf _ P) + ULift.up a
    rw [homOf_left_apply]
    congr 1
    rw [lcOf_eq_iff]
    change ¬ ((descEquiv E).symm (Pi.single (lcOf _ P + a) 1)) ∈
      (PrimeSpectrum.comap (tensorTransl E a).toRingHom P).asIdeal
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    change ¬ tensorTransl E a (famC E (lcOf _ P + a)) ∈ P.asIdeal
    rw [fam_tensorTransl, add_sub_cancel_right]
    exact (lcOf_eq_iff _ P _).1 rfl
  apply eq_of_single _ p hcov
  rw [map_map_apply, h1, ← map_map_apply, hz, map_add, map_map_apply, h2,
    ← NatTrans.naturality_apply, h3, map_add, map_add, hz, add_assoc]
  congr 2
  rw [← NatTrans.naturality_apply]
  rfl

end Taut

section Affine

variable {Z : Scheme.{u}} {M : Ab.{u + 1}}

/-- The isomorphism of locally constant sheaves induced by a group isomorphism. -/
def LCiso {A B : Ab.{u + 1}} (φ : A ≅ B) : LCM Z A ≅ LCM Z B where
  hom := LCmap φ.hom
  inv := LCmap φ.inv
  hom_inv_id := by
    apply Sheaf.hom_ext
    ext W f
    let f' : LocallyConstant W.unop.left A := f
    apply LocallyConstant.ext
    intro w
    change φ.inv (φ.hom (f' w)) = f' w
    rw [← ConcreteCategory.comp_apply, φ.hom_inv_id]
    rfl
  inv_hom_id := by
    apply Sheaf.hom_ext
    ext W f
    let f' : LocallyConstant W.unop.left B := f
    apply LocallyConstant.ext
    intro w
    change φ.hom (φ.inv (f' w)) = f' w
    rw [← ConcreteCategory.comp_apply, φ.inv_hom_id]
    rfl

variable [Finite M] {R : Type u} [CommRing R]

end Affine

end WeilConjectures.P1Proper.TorsorClass


