-- Prove2me | Definitions.hex_7c.hex_3d.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr3
-- name    : WeilConjectures_TraceFormula_FinitenessCoverAffineRepr3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:27.278325+00:00
-- url     : https://prove2.me/theorems/7c3d55cd-1149-58fc-b8f6-c3d6c4736e79
-- title:
--   Gluing along locally constant functions and evaluation sections
-- statement:
--   - `lcOpen δ a`, `glueLC δ g`: for a locally constant $\delta:W\to\kappa$ and maps $g_a:W\to Y$, the open $\delta^{-1}(a)$ and the map glued from the $g_a$ on these opens.
--   - `f₁S`, `WS`, `rS`, `kS`: the base change of a faithfully flat étale cover $\operatorname{Spec}S$ to an étale $W$, surjective onto $W$.
--   - `evA a`, `sigA a`: evaluation of $S\otimes_R$ `Cf` $\cong\prod_{a}S$ at the component $a\in\mathrm{Aut}(M_0)$, and the corresponding sections of `qf`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_24.hex_69.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gluing along locally constant functions and evaluation sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section GlueLC

variable {W Y : Scheme.{u}} {κ : Type*}

/-- The open subscheme `δ⁻¹(a)` for a locally constant `δ`. -/
def lcOpen (δ : LocallyConstant W κ) (a : κ) : W.Opens :=
  ⟨δ ⁻¹' {a}, δ.isLocallyConstant.isOpen_fiber a⟩

lemma isOpenCover_lcOpen (δ : LocallyConstant W κ) : TopologicalSpace.IsOpenCover (lcOpen δ) := by
  apply TopologicalSpace.IsOpenCover.mk
  ext w
  simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe,
    TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
  exact ⟨δ w, rfl⟩

lemma lcOpen_compat (δ : LocallyConstant W κ) (g : κ → (W ⟶ Y)) (a b : κ) :
    pullback.fst (lcOpen δ a).ι (lcOpen δ b).ι ≫ (lcOpen δ a).ι ≫ g a =
      pullback.snd (lcOpen δ a).ι (lcOpen δ b).ι ≫ (lcOpen δ b).ι ≫ g b := by
  by_cases hab : a = b
  · subst hab
    rw [pullback.condition_assoc]
  · apply Scheme.hom_ext_of_forall
    intro z
    exfalso
    have h1 : ((pullback.fst (lcOpen δ a).ι (lcOpen δ b).ι ≫ (lcOpen δ a).ι).base z) ∈
        lcOpen δ a := by
      rw [Scheme.Hom.comp_apply]
      exact ((pullback.fst (lcOpen δ a).ι (lcOpen δ b).ι).base z).2
    have h2 : ((pullback.snd (lcOpen δ a).ι (lcOpen δ b).ι ≫ (lcOpen δ b).ι).base z) ∈
        lcOpen δ b := by
      rw [Scheme.Hom.comp_apply]
      exact ((pullback.snd (lcOpen δ a).ι (lcOpen δ b).ι).base z).2
    rw [pullback.condition] at h1
    exact hab ((show δ _ = a from h1).symm.trans h2)

/-- The morphism glued from `g a` on the opens `δ⁻¹(a)`. -/
def glueLC (δ : LocallyConstant W κ) (g : κ → (W ⟶ Y)) : W ⟶ Y :=
  (W.openCoverOfIsOpenCover (lcOpen δ) (isOpenCover_lcOpen δ)).glueMorphisms
    (fun a ↦ (lcOpen δ a).ι ≫ g a) (fun a b ↦ lcOpen_compat δ g a b)

lemma ι_glueLC (δ : LocallyConstant W κ) (g : κ → (W ⟶ Y)) (a : κ) :
    (lcOpen δ a).ι ≫ glueLC δ g = (lcOpen δ a).ι ≫ g a :=
  Scheme.Cover.ι_glueMorphisms (W.openCoverOfIsOpenCover (lcOpen δ) (isOpenCover_lcOpen δ))
    _ _ a

lemma glueLC_apply (δ : LocallyConstant W κ) (g : κ → (W ⟶ Y)) (w : W) :
    glueLC δ g w = g (δ w) w := by
  have h := congrArg (fun k ↦ k ⟨w, rfl⟩) (ι_glueLC δ g (δ w))
  simpa using h

lemma glueLC_comp_eq {Y' : Scheme.{u}} (δ : LocallyConstant W κ) (g : κ → (W ⟶ Y)) (k : Y ⟶ Y')
    (c : W ⟶ Y') (h : ∀ a, g a ≫ k = c) : glueLC δ g ≫ k = c := by
  refine Scheme.Cover.hom_ext (W.openCoverOfIsOpenCover (lcOpen δ) (isOpenCover_lcOpen δ))
    _ _ fun a ↦ ?_
  change (lcOpen δ a).ι ≫ _ = (lcOpen δ a).ι ≫ _
  rw [← Category.assoc, ι_glueLC, Category.assoc, h]

end GlueLC

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
  {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]
  [Fintype (AddAut M₀)] [DecidableEq (AddAut M₀)]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  {x : M₀ →+ Γs L (obj θ S)}

section WS

variable (θ S)

lemma surjective_objS : Surjective (obj θ S).hom := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := S) (θ.hom p)
  refine ⟨q, ?_⟩
  change θ.inv ((Spec.map (CommRingCat.ofHom (algebraMap R S))) q) = p
  rw [Spec.map_base]
  change θ.inv (PrimeSpectrum.comap (algebraMap R S) q) = p
  rw [hq]
  change (θ.hom ≫ θ.inv) p = p
  rw [Iso.hom_inv_id]
  rfl

variable (W : Z.Etale)

/-- First projection of `W ×_Z Spec S` to `W`. -/
abbrev f₁S : pullback W.hom (obj θ S).hom ⟶ W.left := pullback.fst W.hom (obj θ S).hom

/-- `W ×_Z Spec S` as an étale object over `Z`. -/
abbrev WS : Z.Etale := Scheme.Etale.mk (f₁S θ S W ≫ W.hom)

/-- The map `WS ⟶ W`. -/
def rS : WS θ S W ⟶ W := MorphismProperty.Over.homMk (f₁S θ S W) rfl trivial

/-- The map `WS ⟶ Spec S`. -/
def kS : WS θ S W ⟶ obj θ S :=
  MorphismProperty.Over.homMk (pullback.snd W.hom (obj θ S).hom) pullback.condition.symm trivial

/-- `f₁S` is surjective. Registered as an instance. -/
instance surjective_f₁S : Surjective (f₁S θ S W) := by
  have := surjective_objS θ S
  exact MorphismProperty.pullback_fst _ _ this

lemma range_rS : Set.range (rS θ S W).left = Set.univ :=
  Set.range_eq_univ.2 (surjective_f₁S θ S W).surj

end WS

lemma frRes_zS_pair (hx : IsFrame x) {W : Z.Etale} (t : W ⟶ obj θ (Cf hx)) :
    frRes (zS hx) (pairHom2 (kS θ S W) (rS θ S W ≫ t)) =
      frSmul (frRes x (kS θ S W)) (lcComap (pairHom2 (kS θ S W) (rS θ S W ≫ t)) (hf hx)) := by
  rw [frRes_zS]
  congr 2
  exact pairHom2_inl _ _

/-- Evaluation `S ⊗[R] Cf → S` at the component `a`. -/
def evA (hx : IsFrame x) (a : AddAut M₀) : S ⊗[R] Cf hx →ₐ[R] S :=
  (Pi.evalAlgHom R (fun _ : AddAut M₀ ↦ S) a).comp
    ((descEquivG (cocycleF hx)).toAlgHom.restrictScalars R)

lemma evA_tmul (hx : IsFrame x) (a : AddAut M₀) (s : S) :
    evA hx a (s ⊗ₜ 1) = s := by
  simp [evA, descEquivG_tmul]

/-- The section `Spec S ⟶ Spec (S ⊗[R] Cf)` of `qf` at the component `a`. -/
abbrev sigA (hx : IsFrame x) (a : AddAut M₀) : obj θ S ⟶ obj θ (S ⊗[R] Cf hx) :=
  homOf θ (evA hx a)

lemma sigA_qf (hx : IsFrame x) (a : AddAut M₀) : sigA (θ := θ) hx a ≫ qf hx = 𝟙 _ := by
  rw [homOf_comp, ← homOf_id]
  congr 1
  ext s
  exact evA_tmul hx a s

lemma hf_sigA (hx : IsFrame x) (a : AddAut M₀) (P : (obj θ S).left) :
    hf hx ((sigA (θ := θ) hx a).left P) = a := by
  rw [homOf_left_apply]
  change lcOf (isOrth_famf hx) _ = a
  rw [lcOf_eq_iff]
  change evA hx a (famf hx a) ∉ P.asIdeal
  have : evA hx a (famf hx a) = 1 := by
    simp [evA, famf]
  rw [this]
  exact fun h ↦ P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

end WeilConjectures.TraceFormula.Finiteness


