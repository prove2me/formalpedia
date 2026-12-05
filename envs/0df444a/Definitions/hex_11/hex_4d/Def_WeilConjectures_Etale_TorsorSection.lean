-- Prove2me | Definitions.hex_11.hex_4d.Def_WeilConjectures_Etale_TorsorSection
-- name    : WeilConjectures_Etale_TorsorSection
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:51.878605+00:00
-- url     : https://prove2.me/theorems/114d3947-fe44-5875-9901-f74a2c7b45e4
-- title:
--   Gluing along a single surjective étale map, and maps into $S\otimes_RS$
-- statement:
--   - For a surjective étale $e:V\to U$: sections over $V$ agreeing on pairs of maps equalized by $e$ descend to $U$, uniquely.
--   - `tensorLift f g h`: the ring map $S\otimes_RS\to B$ induced by $f,g:S\to B$ agreeing on $R$.
--   - `Cd hx`: the descended algebra of the torsor cocycle of a lift, étale over $R$ (instance); `pairHom b₁ b₂`: the map $Y\to\operatorname{Spec}(S\otimes_RS)$ induced by two maps $Y\to\operatorname{Spec}S$; `lcv`: a section of $\mathcal{LC}_A$ as a locally constant function.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_43.hex_53.Def_WeilConjectures_Etale_TorsorRepr

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gluing along a single surjective étale map, and maps into $S\otimes_RS$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct

namespace WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Single

variable {X : Scheme.{u}} (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) {U V : X.Etale}
  (e : V ⟶ U) (hcov : Set.range e.left = Set.univ)

include hcov in
lemma mem_single (_ : True) :
    Sieve.ofArrows (fun _ : PUnit.{1} ↦ V) (fun _ ↦ e) ∈ Scheme.smallEtaleTopology X U :=
  (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun _ : PUnit.{1} ↦ e)).2 (by
    rw [Set.eq_univ_iff_forall]
    intro y
    have : y ∈ Set.range e.left := hcov ▸ Set.mem_univ y
    exact Set.mem_iUnion.2 ⟨PUnit.unit, this⟩)

include hcov in
lemma exists_glue_single (t : ToType (G.obj.obj (op V)))
    (ht : ∀ (Y : X.Etale) (a b : Y ⟶ V), a ≫ e = b ≫ e → G.obj.map a.op t = G.obj.map b.op t) :
    ∃ σ : ToType (G.obj.obj (op U)), G.obj.map e.op σ = t := by
  have hG := (isSheaf_forget_ab G) _ (mem_single e hcov trivial)
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate] at hG
  obtain ⟨σ, hσ, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hG (fun _ ↦ t)
    (fun _ _ Y a b hab ↦ ht Y a b hab)
  exact ⟨σ, hσ PUnit.unit⟩

include hcov in
lemma eq_of_single {σ₁ σ₂ : ToType (G.obj.obj (op U))}
    (h : G.obj.map e.op σ₁ = G.obj.map e.op σ₂) : σ₁ = σ₂ := by
  have hG := (isSheaf_forget_ab G) _ (mem_single e hcov trivial)
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate] at hG
  refine hG.isSeparatedFor.ext (fun Z k hk ↦ ?_)
  obtain ⟨i⟩ := hk
  exact h

end Single

section Lift

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]

/-- The ring map out of `S ⊗_R S` induced by two maps agreeing on `R`. -/
def tensorLift {B : Type u} [CommRing B] (f g : S →+* B)
    (h : f.comp (algebraMap R S) = g.comp (algebraMap R S)) : S ⊗[R] S →+* B :=
  letI : Algebra R B := (f.comp (algebraMap R S)).toAlgebra
  (Algebra.TensorProduct.lift (R := R) (S := R) (A := S) (B := S) (C := B)
    { f with commutes' := fun _ ↦ rfl }
    { g with commutes' := fun r ↦ (DFunLike.congr_fun h r).symm }
    (fun _ _ ↦ Commute.all _ _)).toRingHom

lemma tensorLift_tmul {B : Type u} [CommRing B] (f g : S →+* B)
    (h : f.comp (algebraMap R S) = g.comp (algebraMap R S)) (a b : S) :
    tensorLift f g h (a ⊗ₜ b) = f a * g b := by
  simp [tensorLift]

lemma tensorLift_comp_inl {B : Type u} [CommRing B] (f g : S →+* B)
    (h : f.comp (algebraMap R S) = g.comp (algebraMap R S)) :
    (tensorLift f g h).comp (inl R S).toRingHom = f := by
  ext a
  simp [tensorLift_tmul]

lemma tensorLift_comp_inr {B : Type u} [CommRing B] (f g : S →+* B)
    (h : f.comp (algebraMap R S) = g.comp (algebraMap R S)) :
    (tensorLift f g h).comp (inr R S).toRingHom = g := by
  ext a
  simp [tensorLift_tmul]

lemma tensorLift_comp_algebraMap {B : Type u} [CommRing B] (f g : S →+* B)
    (h : f.comp (algebraMap R S) = g.comp (algebraMap R S)) :
    (tensorLift f g h).comp (algebraMap R (S ⊗[R] S)) = f.comp (algebraMap R S) := by
  ext r
  simp [Algebra.TensorProduct.algebraMap_apply, tensorLift_tmul]

end Lift

variable {R : Type u} [CommRing R] {ι : Type u} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]
  {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  {s : ToType ((Sq (X := Z) (coef ι)).X₃.obj.obj (op (topEtale Z)))}
  {x : ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ S)))}

/-- The descended algebra of the torsor cocycle defined by a lift. -/
abbrev Cd (hx : Lifts s x) : Type u := descAlg (cocycleOf hx)

/-- The descended algebra is étale over `R`. Registered as an instance. -/
instance etale_Cd (hx : Lifts s x) : Algebra.Etale R (Cd hx) := etale_descAlg _

lemma left_comp_specMap {Y : Z.Etale} {T : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
    (b : Y ⟶ obj θ T) :
    b.left ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) = (Y.hom : Y.left ⟶ Z) ≫ θ.hom := by
  have e : b.left ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ θ.inv = Y.hom :=
    MorphismProperty.Over.w b
  rw [← e]
  simp

lemma ringOf_hom_comp {Y : Z.Etale} {T : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
    (b : Y ⟶ obj θ T) :
    (ringOf b.left).hom.comp (algebraMap R T) = (ringOf ((Y.hom : Y.left ⟶ Z) ≫ θ.hom)).hom := by
  have r := ringOf_comp_Spec_map b.left (CommRingCat.ofHom (algebraMap R T))
  rw [left_comp_specMap] at r
  rw [r]
  rfl

/-- The map to `Spec (S ⊗_R S)` induced by two maps to `Spec S`. -/
def pairHom {Y : Z.Etale} (b₁ b₂ : Y ⟶ obj θ S) : Y ⟶ obj θ (S ⊗[R] S) :=
  have h : (ringOf b₁.left).hom.comp (algebraMap R S) = (ringOf b₂.left).hom.comp (algebraMap R S) :=
    (ringOf_hom_comp b₁).trans (ringOf_hom_comp b₂).symm
  MorphismProperty.Over.homMk
    (Y.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (tensorLift _ _ h))) (by
      change _ ≫ Spec.map _ ≫ θ.inv = _
      rw [← Category.assoc, Category.assoc Y.left.toSpecΓ, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, tensorLift_comp_algebraMap, ringOf_hom_comp b₁]
      change (Y.left.toSpecΓ ≫ Spec.map (ringOf ((Y.hom : Y.left ⟶ Z) ≫ θ.hom))) ≫ θ.inv = _
      rw [← eq_toSpecΓ_comp]
      simp) trivial

lemma pairHom_left {Y : Z.Etale} (b₁ b₂ : Y ⟶ obj θ S) :
    ∃ φ : S ⊗[R] S →+* Γ(Y.left, ⊤),
      (pairHom b₁ b₂).left = Y.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ∧
      φ.comp (inl R S).toRingHom = (ringOf b₁.left).hom ∧
      φ.comp (inr R S).toRingHom = (ringOf b₂.left).hom :=
  ⟨_, rfl, tensorLift_comp_inl _ _ _, tensorLift_comp_inr _ _ _⟩

lemma pairHom_inl {Y : Z.Etale} (b₁ b₂ : Y ⟶ obj θ S) :
    pairHom b₁ b₂ ≫ homOf θ (inl R S) = b₁ := by
  apply MorphismProperty.Over.Hom.ext
  obtain ⟨φ, h, h1, -⟩ := pairHom_left b₁ b₂
  change (pairHom b₁ b₂).left ≫ Spec.map _ = _
  rw [h, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  conv_rhs => rw [eq_toSpecΓ_comp b₁.left]
  congr 2
  exact congrArg CommRingCat.ofHom h1 |>.trans rfl

lemma pairHom_inr {Y : Z.Etale} (b₁ b₂ : Y ⟶ obj θ S) :
    pairHom b₁ b₂ ≫ homOf θ (inr R S) = b₂ := by
  apply MorphismProperty.Over.Hom.ext
  obtain ⟨φ, h, -, h2⟩ := pairHom_left b₁ b₂
  change (pairHom b₁ b₂).left ≫ Spec.map _ = _
  rw [h, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  conv_rhs => rw [eq_toSpecΓ_comp b₂.left]
  congr 2
  exact congrArg CommRingCat.ofHom h2 |>.trans rfl

/-- A section of the sheaf of locally constant functions, as a locally constant function. -/
abbrev lcv {X : Scheme.{u}} {A : Ab.{u + 1}} {Y : X.Etale}
    (t : ToType ((LocConstU.LC (X := X) A).obj.obj (op Y))) : LocallyConstant Y.left A := t

lemma lcOf_apply_eq_idx {T : Type u} [CommRing T] {f : ι → T} (hf : IsOrthFamily f)
    {Y : Scheme.{u}} (m : Y ⟶ Spec (CommRingCat.of T)) (y : Y) :
    lcOf hf (m y) = (hf.map (ptMap m y)).idx :=
  lcOf_eq_idx hf (ptMap m y) (m y) (mem_asIdeal_iff m y)

lemma idemOf_apply_eq_idx {T : Type u} [CommRing T] (g : LocallyConstant (PrimeSpectrum T) ι)
    {Y : Scheme.{u}} (m : Y ⟶ Spec (CommRingCat.of T)) (y : Y) :
    g (m y) = ((isOrthFamily_idemOf g).map (ptMap m y)).idx :=
  idemOf_eq_idx g (ptMap m y) (m y) (mem_asIdeal_iff m y)

lemma surjective_comap_includeRight {C : Type u} [CommRing C] [Algebra R C] :
    Function.Surjective (PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight : C →ₐ[R] S ⊗[R] C).toRingHom) := by
  intro P
  obtain ⟨Q', hQ'⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := C) (B := C ⊗[R] S) P
  refine ⟨PrimeSpectrum.comap (Algebra.TensorProduct.comm R S C).toRingEquiv.toRingHom Q', ?_⟩
  have hc : (Algebra.TensorProduct.comm R S C).toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight : C →ₐ[R] S ⊗[R] C).toRingHom =
        algebraMap C (C ⊗[R] S) := by
    ext c
    simp [Algebra.TensorProduct.algebraMap_apply]
  rw [← PrimeSpectrum.comap_comp_apply, hc]
  exact hQ'

end WeilConjectures.Etale.Torsor


