-- Prove2me | Definitions.hex_8c.hex_56.Def_WeilConjectures_Etale_CechTransport
-- name    : WeilConjectures_Etale_CechTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:34:23.397019+00:00
-- url     : https://prove2.me/theorems/8c56f767-65b2-488a-9471-d3ab9d981ab4
-- title:
--   Transport of Čech acyclicity
-- statement:
--   Notation as in the Čech complex of a family $\mathcal U=(V_i\to U)$ and a presheaf of abelian groups $F$; Čech-acyclic means that every cocycle of positive degree is a coboundary.
--
--   - **Along identifications.** Let $\mathcal U'$ be a family in another category with the same index type and $F'$ a presheaf there. Given additive bijections between the sections of $F'$ and of $F$ over corresponding nerves, compatible with all the maps of nerves, Čech acyclicity of $(\mathcal U',F')$ implies that of $(\mathcal U,F)$.
--   - **Along a functor.** If $G\colon C\to C'$ preserves finite wide pullbacks, then $\mathcal U$ is Čech-acyclic for $F\circ G^{\mathrm{op}}$ if and only if $G(\mathcal U)$ is Čech-acyclic for $F$. The nerves correspond: $G(N_\sigma)\cong N_\sigma(G\mathcal U)$.
--   - **Along an isomorphism of the target.** For $e\colon U'\cong U$, the nerves of $\mathcal U$ and of the family composed with $e$ are isomorphic, compatibly with projections and with maps of nerves.
--
--   The first statement is an implication in one direction; the equivalence stated in the third case concerns nerves only.
-- source:
--   Elementary; no published statement was used. Čech complex: Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 18.1 (tag 03OL), p. 18. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of Čech acyclicity -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale.Cech

set_option backward.isDefEq.respectTransparency.types false

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C]
  {C' : Type u'} [Category.{v'} C'] [HasFiniteWidePullbacks C']

section Equiv

variable {U : C} (𝒰 : Family.{w} U) {U' : C'} {V' : 𝒰.ι → C'} {π' : ∀ i, V' i ⟶ U'}
  (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (F' : C'ᵒᵖ ⥤ AddCommGrpCat.{w})

/-- The family in a second category with the same index type, given by objects and morphisms to a target. -/
abbrev fam' (V' : 𝒰.ι → C') (π' : ∀ i, V' i ⟶ U') : Family.{w} U' := ⟨𝒰.ι, V', π'⟩

variable {𝒰 F F'}
  (θ : ∀ {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι),
    ToType (F'.obj (op (nerve (fam' 𝒰 V' π') σ))) ≃+ ToType (F.obj (op (nerve 𝒰 σ))))
  (hθ : ∀ {m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1)) x,
    θ σ (F'.map (nerveMap (fam' 𝒰 V' π') σ τ).op x) = F.map (nerveMap 𝒰 σ τ).op (θ (σ ∘ τ) x))

include hθ in
lemma dC_equiv (n : ℕ) (c : Cochain (fam' 𝒰 V' π') F' n) (σ : Fin (n + 2) → 𝒰.ι) :
    θ σ (dC (fam' 𝒰 V' π') F' n c σ) = dC 𝒰 F n (fun σ ↦ θ σ (c σ)) σ := by
  rw [dC_apply, dC_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, hθ]

include hθ in

theorem cechAcyclic_of_equiv (h : CechAcyclic (fam' 𝒰 V' π') F') : CechAcyclic 𝒰 F := by
  intro n c hc
  let c' : Cochain (fam' 𝒰 V' π') F' (n + 1) := fun σ ↦ (θ σ).symm (c σ)
  have hc' : dC (fam' 𝒰 V' π') F' (n + 1) c' = 0 := funext fun σ ↦ (θ σ).injective (by
    rw [dC_equiv θ hθ]
    simp only [c', AddEquiv.apply_symm_apply, hc]
    exact (map_zero (θ σ)).symm)
  obtain ⟨b', hb'⟩ := h n c' hc'
  refine ⟨fun σ ↦ θ σ (b' σ), funext fun σ ↦ ?_⟩
  rw [← dC_equiv θ hθ, hb']
  exact AddEquiv.apply_symm_apply _ _

end Equiv

section Map

variable (G : C ⥤ C') [∀ n : ℕ, PreservesLimitsOfShape (WidePullbackShape (Fin (n + 1))) G]
  {U : C} (𝒰 : Family.{w} U)

/-- The image of a family of morphisms under a functor. -/
abbrev mapFam : Family.{w} (G.obj U) := fam' 𝒰 (fun i ↦ G.obj (𝒰.V i)) (fun i ↦ G.map (𝒰.π i))

/-- The image under a functor preserving finite wide pullbacks of a nerve is the nerve of the image family. -/
def nerveMapIso {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) : G.obj (nerve 𝒰 σ) ≅ nerve (mapFam G 𝒰) σ :=
  preservesLimitIso G _ ≪≫ HasLimit.isoOfNatIso (WidePullbackShape.diagramIsoWideCospan _)

@[reassoc]
lemma nerveMapIso_hom_proj {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (k : Fin (n + 1)) :
    (nerveMapIso G 𝒰 σ).hom ≫ proj (mapFam G 𝒰) σ k = G.map (proj 𝒰 σ k) := by
  dsimp only [nerveMapIso, Iso.trans_hom, proj, WidePullback.π]
  rw [Category.assoc]
  erw [HasLimit.isoOfNatIso_hom_π]
  refine (Category.assoc _ _ _).symm.trans ?_
  erw [preservesLimitIso_hom_π]
  exact Category.comp_id _

@[reassoc]
lemma nerveMapIso_hom_base {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) :
    (nerveMapIso G 𝒰 σ).hom ≫ base (mapFam G 𝒰) σ = G.map (base 𝒰 σ) := by
  dsimp only [nerveMapIso, Iso.trans_hom, base, WidePullback.base]
  rw [Category.assoc]
  erw [HasLimit.isoOfNatIso_hom_π]
  refine (Category.assoc _ _ _).symm.trans ?_
  erw [preservesLimitIso_hom_π]
  exact Category.comp_id _

lemma nerveMapIso_naturality {m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1)) :
    G.map (nerveMap 𝒰 σ τ) ≫ (nerveMapIso G 𝒰 (σ ∘ τ)).hom =
      (nerveMapIso G 𝒰 σ).hom ≫ nerveMap (mapFam G 𝒰) σ τ := by
  apply WidePullback.hom_ext
  · intro k
    rw [Category.assoc, Category.assoc]
    erw [nerveMapIso_hom_proj, nerveMap_proj]
    rw [← G.map_comp]
    erw [nerveMap_proj, nerveMapIso_hom_proj]
  · rw [Category.assoc, Category.assoc]
    erw [nerveMapIso_hom_base, nerveMap_base]
    rw [← G.map_comp]
    erw [nerveMap_base, nerveMapIso_hom_base]

variable (F : C'ᵒᵖ ⥤ AddCommGrpCat.{w})

/-- The additive bijection on sections over nerves induced by the comparison of nerves under a functor. -/
def nerveMapEquiv {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) :
    ToType (F.obj (op (nerve (mapFam G 𝒰) σ))) ≃+ ToType ((G.op ⋙ F).obj (op (nerve 𝒰 σ))) :=
  (F.mapIso (nerveMapIso G 𝒰 σ).op).addCommGroupIsoToAddEquiv

lemma nerveMapEquiv_apply {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) x :
    nerveMapEquiv G 𝒰 F σ x = F.map (nerveMapIso G 𝒰 σ).hom.op x := rfl

lemma nerveMapEquiv_naturality {m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1))
    x : nerveMapEquiv G 𝒰 F σ (F.map (nerveMap (mapFam G 𝒰) σ τ).op x) =
      (G.op ⋙ F).map (nerveMap 𝒰 σ τ).op (nerveMapEquiv G 𝒰 F (σ ∘ τ) x) := by
  rw [nerveMapEquiv_apply, nerveMapEquiv_apply, Functor.comp_map]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp, ← F.map_comp]
  change _ = F.map (G.map (nerveMap 𝒰 σ τ) ≫ (nerveMapIso G 𝒰 (σ ∘ τ)).hom).op x
  rw [nerveMapIso_naturality]
  rfl

theorem cechAcyclic_map_iff :
    CechAcyclic 𝒰 (G.op ⋙ F) ↔ CechAcyclic (mapFam G 𝒰) F := by
  constructor
  · intro h
    refine cechAcyclic_of_equiv (𝒰 := mapFam G 𝒰) (V' := 𝒰.V) (π' := 𝒰.π)
      (fun σ ↦ (nerveMapEquiv G 𝒰 F σ).symm) (fun σ τ x ↦ ?_) h
    apply (nerveMapEquiv G 𝒰 F σ).injective
    rw [AddEquiv.apply_symm_apply, nerveMapEquiv_naturality, AddEquiv.apply_symm_apply]
  · exact cechAcyclic_of_equiv (fun σ ↦ nerveMapEquiv G 𝒰 F σ)
      (fun σ τ x ↦ nerveMapEquiv_naturality G 𝒰 F σ τ x)

end Map

section CompIso

variable {U U' : C} (𝒰 : Family.{w} U') (e : U' ≅ U)

/-- The family obtained by composing all the morphisms of a family with an isomorphism of the target. -/
abbrev compFam : Family.{w} U := fam' 𝒰 𝒰.V (fun i ↦ 𝒰.π i ≫ e.hom)

/-- The morphism from a nerve of a family to the corresponding nerve of the family composed with an isomorphism. -/
def compNerveHom {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) : nerve 𝒰 σ ⟶ nerve (compFam 𝒰 e) σ :=
  WidePullback.lift (base 𝒰 σ ≫ e.hom) (fun k ↦ proj 𝒰 σ k) (fun k ↦ by
    rw [← Category.assoc]
    exact congrArg (· ≫ e.hom) (WidePullback.π_arrow _ k))

/-- The morphism from a nerve of the composed family back to the nerve of the family. -/
def compNerveInv {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) : nerve (compFam 𝒰 e) σ ⟶ nerve 𝒰 σ :=
  WidePullback.lift (base (compFam 𝒰 e) σ ≫ e.inv) (fun k ↦ proj (compFam 𝒰 e) σ k) (fun k ↦ by
    rw [Iso.eq_comp_inv, Category.assoc]
    exact WidePullback.π_arrow _ k)

@[reassoc (attr := simp)]
lemma compNerveHom_proj {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (k : Fin (n + 1)) :
    compNerveHom 𝒰 e σ ≫ proj (compFam 𝒰 e) σ k = proj 𝒰 σ k :=
  WidePullback.lift_π _ _ _ _ k

@[reassoc (attr := simp)]
lemma compNerveInv_proj {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (k : Fin (n + 1)) :
    compNerveInv 𝒰 e σ ≫ proj 𝒰 σ k = proj (compFam 𝒰 e) σ k :=
  WidePullback.lift_π _ _ _ _ k

@[reassoc (attr := simp)]
lemma compNerveHom_base {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) :
    compNerveHom 𝒰 e σ ≫ base (compFam 𝒰 e) σ = base 𝒰 σ ≫ e.hom :=
  WidePullback.lift_base _ _ _ _

@[reassoc (attr := simp)]
lemma compNerveInv_base {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) :
    compNerveInv 𝒰 e σ ≫ base 𝒰 σ = base (compFam 𝒰 e) σ ≫ e.inv :=
  WidePullback.lift_base _ _ _ _

/-- The isomorphism between corresponding nerves of a family and of its composite with an isomorphism of the target. -/
def compNerveIso {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) : nerve 𝒰 σ ≅ nerve (compFam 𝒰 e) σ where
  hom := compNerveHom 𝒰 e σ
  inv := compNerveInv 𝒰 e σ
  hom_inv_id := by
    apply WidePullback.hom_ext
    · intro k
      rw [Category.assoc]
      erw [compNerveInv_proj, compNerveHom_proj]
      rw [Category.id_comp]
    · rw [Category.assoc]
      erw [compNerveInv_base]
      rw [← Category.assoc]
      erw [compNerveHom_base]
      rw [Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply WidePullback.hom_ext
    · intro k
      rw [Category.assoc]
      erw [compNerveHom_proj, compNerveInv_proj]
      rw [Category.id_comp]
    · rw [Category.assoc]
      erw [compNerveHom_base]
      rw [← Category.assoc]
      erw [compNerveInv_base]
      rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp]

lemma compNerveHom_naturality {m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1)) :
    nerveMap 𝒰 σ τ ≫ compNerveHom 𝒰 e (σ ∘ τ) = compNerveHom 𝒰 e σ ≫ nerveMap (compFam 𝒰 e) σ τ := by
  apply WidePullback.hom_ext
  · intro k
    rw [Category.assoc, Category.assoc]
    erw [compNerveHom_proj, nerveMap_proj, nerveMap_proj, compNerveHom_proj]
  · rw [Category.assoc, Category.assoc]
    erw [compNerveHom_base, nerveMap_base]
    rw [← Category.assoc]
    erw [nerveMap_base, compNerveHom_base]

variable (F : Cᵒᵖ ⥤ AddCommGrpCat.{w})

end CompIso

end WeilConjectures.Etale.Cech


