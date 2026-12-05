-- Prove2me | Definitions.hex_a5.hex_34.Def_WeilConjectures_Etale_ExtFilteredColimits
-- name    : WeilConjectures_Etale_ExtFilteredColimits
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:38:52.307815+00:00
-- url     : https://prove2.me/theorems/a5341ec2-b358-4256-83db-6c6c935c6421
-- title:
--   Ext groups and filtered colimits: pushforward and connecting maps, and an injective embedding of a diagram
-- statement:
--   Let $\mathcal C$ be an abelian category with enough injectives and $K$ a filtered category.
--   - `push g`: the map $\operatorname{Ext}^q(A,X)\to\operatorname{Ext}^q(A,Y)$ induced by $g:X\to Y$ (functorial); `delta`: the connecting map $\operatorname{Ext}^q(A,S_3)\to\operatorname{Ext}^{q+1}(A,S_1)$ of a short exact sequence, compatible with `push`.
--   - `ExtCommutes A D c q`: every element of $\operatorname{Ext}^q(A,c_{\mathrm{pt}})$ comes from a stage of the diagram $D$, and an element of a stage that vanishes in the colimit vanishes at a later stage; this property is invariant under isomorphism of colimit cocones.
--   - An injective embedding of a diagram $D:K\to\mathcal C$: $D\to\mathrm{injDiag}(D)$, with $\mathrm{injDiag}(D)(j)=\prod_{j\to k}I(D(k))$ injective, a monomorphism stagewise and as a natural transformation (three instances); the resulting short exact sequence of diagrams, its stages, its colimit (short exact when colimits are exact), and the maps between them.
--
--   These are the tools of a δ-functorial induction showing that $\operatorname{Ext}^q(A,-)$ commutes with filtered colimits.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext groups and filtered colimits: pushforward and connecting maps, and an injective embedding of a diagram -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

namespace WeilConjectures.Etale.CohColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The map `Ext A X q → Ext A Y q` induced by `g : X ⟶ Y`. -/
def push {A X Y : C} {q : ℕ} (g : X ⟶ Y) : Ext A X q →+ Ext A Y q :=
  (Ext.mk₀ g).postcomp A (add_zero q)

lemma push_apply {A X Y : C} {q : ℕ} (g : X ⟶ Y) (x : Ext A X q) :
    push g x = x.comp (Ext.mk₀ g) (add_zero q) := rfl

lemma push_push {A X Y Z : C} {q : ℕ} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Ext A X q) :
    push g (push f x) = push (f ≫ g) x := by
  rw [push_apply, push_apply, push_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

lemma push_comp_eq {A X Y Z : C} {q : ℕ} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (x : Ext A X q) : push g (push f x) = push h x := by
  rw [push_push, w]

lemma push_id {A X : C} {q : ℕ} (x : Ext A X q) : push (𝟙 X) x = x := by
  rw [push_apply, Ext.comp_mk₀_id]

/-- The connecting map `Ext A S.X₃ q → Ext A S.X₁ (q + 1)` of a short exact sequence. -/
def delta {S : ShortComplex C} (hS : S.ShortExact) {A : C} {q : ℕ} :
    Ext A S.X₃ q →+ Ext A S.X₁ (q + 1) :=
  hS.extClass.postcomp A rfl

lemma delta_apply {S : ShortComplex C} (hS : S.ShortExact) {A : C} {q : ℕ} (x : Ext A S.X₃ q) :
    delta hS x = x.comp hS.extClass rfl := rfl

lemma push_delta {S₁ S₂ : ShortComplex C} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂)
    {A : C} {q : ℕ} (x : Ext A S₁.X₃ q) :
    push φ.τ₁ (delta h₁ x) = delta h₂ (push φ.τ₃ x) := by
  rw [push_apply, delta_apply, delta_apply, push_apply, Ext.comp_assoc_of_third_deg_zero,
    h₁.extClass_naturality h₂ φ, Ext.comp_assoc_of_second_deg_zero]

lemma delta_push_g {S : ShortComplex C} (hS : S.ShortExact) {A : C} {q : ℕ} (x : Ext A S.X₂ q) :
    delta hS (push S.g x) = 0 := by
  rw [delta_apply, push_apply, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

variable {K : Type u'} [Category.{v'} K]

/-- `Ext^q(A, −)` commutes with the colimit `c` of `D`, elementwise: surjective from the stages, and injective up to a later stage. -/
structure ExtCommutes (A : C) (D : K ⥤ C) (c : Cocone D) (q : ℕ) : Prop where
  surj : ∀ z : Ext A c.pt q, ∃ (k : K) (x : Ext A (D.obj k) q), push (c.ι.app k) x = z
  inj : ∀ (k : K) (x : Ext A (D.obj k) q), push (c.ι.app k) x = 0 →
    ∃ (m : K) (f : k ⟶ m), push (D.map f) x = 0

lemma push_ι_map {A : C} {D : K ⥤ C} (c : Cocone D) {q : ℕ} {k m : K} (f : k ⟶ m)
    (x : Ext A (D.obj k) q) : push (c.ι.app m) (push (D.map f) x) = push (c.ι.app k) x :=
  (push_push _ _ x).trans (congrArg (fun g ↦ push g x) (c.w f))

lemma ExtCommutes.exists_eq [IsFiltered K] {A : C} {D : K ⥤ C} {c : Cocone D} {q : ℕ}
    (h : ExtCommutes A D c q) {k m : K} (x : Ext A (D.obj k) q) (y : Ext A (D.obj m) q)
    (hxy : push (c.ι.app k) x = push (c.ι.app m) y) :
    ∃ (n : K) (a : k ⟶ n) (b : m ⟶ n), push (D.map a) x = push (D.map b) y := by
  let n₀ := IsFiltered.max k m
  have h0 : push (c.ι.app n₀) (push (D.map (IsFiltered.leftToMax k m)) x -
      push (D.map (IsFiltered.rightToMax k m)) y) = 0 := by
    rw [map_sub, push_ι_map, push_ι_map, hxy, sub_self]
  obtain ⟨n, f, hf⟩ := h.inj n₀ _ h0
  refine ⟨n, IsFiltered.leftToMax k m ≫ f, IsFiltered.rightToMax k m ≫ f, ?_⟩
  rw [map_sub, sub_eq_zero, push_push, push_push, ← Functor.map_comp, ← Functor.map_comp] at hf
  exact hf

lemma ExtCommutes.of_isColimit {A : C} {D : K ⥤ C} {c c' : Cocone D} {q : ℕ}
    (h : ExtCommutes A D c q) (hc : IsColimit c) (hc' : IsColimit c') : ExtCommutes A D c' q where
  surj z := by
    let e := hc.coconePointUniqueUpToIso hc'
    obtain ⟨k, x, hx⟩ := h.surj (push e.inv z)
    exact ⟨k, x, ((push_comp_eq (hc.comp_coconePointUniqueUpToIso_hom hc' k) x).symm.trans
      (congrArg (push e.hom) hx)).trans ((push_comp_eq e.inv_hom_id z).trans (push_id z))⟩
  inj k x hx := by
    let e := hc.coconePointUniqueUpToIso hc'
    exact h.inj k x ((push_comp_eq (hc.comp_coconePointUniqueUpToIso_inv hc' k) x).symm.trans
      ((congrArg (push e.inv) hx).trans (map_zero _)))

section Embedding

variable [EnoughInjectives C] (D : K ⥤ C)

/-- The family of injective objects `I(D k)`, indexed by the arrows `j ⟶ k`. -/
abbrev injFam (j : K) : (Σ k : K, (j ⟶ k)) → C := fun p ↦ Injective.under (D.obj p.1)

lemma pi_π_congr (j : K) {k : K} {a b : j ⟶ k} (h : a = b) [HasProduct (injFam D j)] :
    Pi.π (injFam D j) ⟨k, a⟩ = Pi.π (injFam D j) ⟨k, b⟩ := by
  subst h; rfl

variable [∀ j : K, HasProduct (injFam D j)]

/-- The product of `injFam D j`, an injective object. -/
abbrev injObj (j : K) : C := ∏ᶜ injFam D j

/-- The diagram `j ↦ ∏_{j ⟶ k} I(D k)`. -/
def injDiag : K ⥤ C where
  obj := injObj D
  map {j j'} f := Pi.lift (fun p' : Σ k : K, (j' ⟶ k) ↦ Pi.π (injFam D j) ⟨p'.1, f ≫ p'.2⟩)
  map_id j := by
    refine Pi.hom_ext _ _ fun p ↦ ?_
    rw [Pi.lift_π, Category.id_comp]
    simp only [Category.id_comp]
  map_comp f g := by
    refine Pi.hom_ext _ _ fun p ↦ ?_
    simp only [Category.assoc, Pi.lift_π]
    exact pi_π_congr D _ (Category.assoc _ _ _)

lemma injDiag_map_π {j j' : K} (f : j ⟶ j') (p' : Σ k : K, (j' ⟶ k)) :
    (injDiag D).map f ≫ Pi.π (injFam D j') p' = Pi.π (injFam D j) ⟨p'.1, f ≫ p'.2⟩ :=
  Pi.lift_π _ _

/-- The embedding of `D` into `injDiag D`. -/
def injEmb : D ⟶ injDiag D where
  app j := Pi.lift (fun p : Σ k : K, (j ⟶ k) ↦ D.map p.2 ≫ Injective.ι (D.obj p.1))
  naturality {j j'} f := by
    refine Pi.hom_ext _ _ fun p ↦ ?_
    simp only [Category.assoc, Pi.lift_π, injDiag_map_π, Functor.map_comp]

/-- The stages of `injDiag D` are injective. -/
instance injective_injDiag (j : K) : Injective ((injDiag D).obj j) :=
  inferInstanceAs (Injective (∏ᶜ injFam D j))

/-- The embedding `D ⟶ injDiag D` is a monomorphism at each stage. -/
instance mono_injEmb_app (j : K) : Mono ((injEmb D).app j) := by
  have h : (injEmb D).app j ≫ Pi.π (injFam D j) ⟨j, 𝟙 j⟩ = Injective.ι (D.obj j) := by
    change Pi.lift _ ≫ _ = _
    rw [Pi.lift_π, CategoryTheory.Functor.map_id, Category.id_comp]
  have : Mono ((injEmb D).app j ≫ Pi.π (injFam D j) ⟨j, 𝟙 j⟩) := by rw [h]; infer_instance
  exact mono_of_mono _ (Pi.π (injFam D j) ⟨j, 𝟙 j⟩)

/-- The embedding `D ⟶ injDiag D` is a monomorphism of diagrams. -/
instance mono_injEmb : Mono (injEmb D) := NatTrans.mono_of_mono_app _

/-- The short exact sequence of diagrams `D → injDiag D → coker`. -/
abbrev embSeq : ShortComplex (K ⥤ C) :=
  ShortComplex.mk (injEmb D) (cokernel.π (injEmb D)) (cokernel.condition _)

lemma embSeq_shortExact : (embSeq D).ShortExact where
  exact := ShortComplex.exact_cokernel _

end Embedding

section Induction

variable [EnoughInjectives C] [IsFiltered K] [HasColimitsOfShape K C]
  [HasExactColimitsOfShape K C] [∀ (D : K ⥤ C) (j : K), HasProduct (injFam D j)]

/-- The short exact sequence at the stage `k`. -/
abbrev stageSeq (D : K ⥤ C) (k : K) : ShortComplex C := (embSeq D).map ((evaluation K C).obj k)

lemma stageSeq_shortExact (D : K ⥤ C) (k : K) : (stageSeq D k).ShortExact :=
  (embSeq_shortExact D).map_of_exact _

/-- The colimit of the short exact sequence of diagrams. -/
abbrev colimSeq (D : K ⥤ C) : ShortComplex C := (embSeq D).map colim

lemma colimSeq_shortExact (D : K ⥤ C) : (colimSeq D).ShortExact :=
  (embSeq_shortExact D).map_of_exact _

/-- The map from the sequence at a stage to the colimit sequence. -/
def stageToColim (D : K ⥤ C) (k : K) : stageSeq D k ⟶ colimSeq D where
  τ₁ := colimit.ι D k
  τ₂ := colimit.ι (injDiag D) k
  τ₃ := colimit.ι (cokernel (injEmb D)) k
  comm₁₂ := colimit.ι_map (injEmb D) k
  comm₂₃ := colimit.ι_map (cokernel.π (injEmb D)) k

/-- The map between the sequences at two stages induced by an arrow `k ⟶ m`. -/
def stageMap (D : K ⥤ C) {k m : K} (f : k ⟶ m) : stageSeq D k ⟶ stageSeq D m where
  τ₁ := D.map f
  τ₂ := (injDiag D).map f
  τ₃ := (cokernel (injEmb D)).map f
  comm₁₂ := ((injEmb D).naturality f)
  comm₂₃ := ((cokernel.π (injEmb D)).naturality f)

variable (A : C)

end Induction

end WeilConjectures.Etale.CohColim


