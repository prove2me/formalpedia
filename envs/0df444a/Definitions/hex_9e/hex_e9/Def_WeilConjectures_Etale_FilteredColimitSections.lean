-- Prove2me | Definitions.hex_9e.hex_e9.Def_WeilConjectures_Etale_FilteredColimitSections
-- name    : WeilConjectures_Etale_FilteredColimitSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:27.184663+00:00
-- url     : https://prove2.me/theorems/9ee9a0d2-4120-5fc9-93d8-a9dfd6e30e13
-- title:
--   Sections of a filtered colimit of sheaves over objects with finite coverings
-- statement:
--   Let $(\mathcal C,J)$ be a site (objects in universe $u+1$, morphisms in $u$), $K$ a small filtered category, $G:K\to\mathrm{Sh}(\mathcal C,J;\mathrm{Ab})$ and $c$ a colimit cocone of the underlying presheaves (computed objectwise).
--   - Elementwise facts: every section of $c$ comes from some $G(k)$, and a section dying in $c$ dies at some stage; restriction and transition maps commute.
--   - If a section of $c.\mathrm{pt}$ vanishes on a finite covering family it is zero (`eq_zero_of_ofArrows`); compatible sections on a finite covering family glue (`exists_glue_of_ofArrows`).
--   - Let $Q$ be a class of objects such that every covering sieve of an object of $Q$ is refined by a finite covering family by objects of $Q$, and $Q$ is stable under pullbacks. Then on objects of $Q$ the map from the colimit presheaf `colimP G` to its sheafification is bijective (`bijective_toSheafify_colimit`), sections over objects of $Q$ commute with the colimit (`isColimitSheafifyCoconeSections`, `preservesColimit_sections_of_finite`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Section 51 (tag 03Q4): sections of a filtered colimit of sheaves over a quasi-compact object, p. 74. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bd.hex_79.Def_WeilConjectures_Etale_ProLimitGlue

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections of a filtered colimit of sheaves over objects with finite coverings -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale.FilteredColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

open WeilConjectures.Etale.ProLim (sheaf_eq_zero_of_ofArrows sheaf_glue_of_ofArrows)

section Filtered

variable {K : Type u} [SmallCategory K] [IsFiltered K]

lemma exists_common_coeq {ι : Type*} [Finite ι] (k : K) (k' : ι → K) (f : ∀ α, k ⟶ k' α) :
    ∃ (m : K) (h : k ⟶ m) (g : ∀ α, k' α ⟶ m), ∀ α, f α ≫ g α = h := by
  classical
  have := Fintype.ofFinite ι
  let O : Finset K := insert k (Finset.univ.image k')
  have hk : k ∈ O := Finset.mem_insert_self _ _
  have hk' (α : ι) : k' α ∈ O :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ α))
  let H : Finset (Σ' (X Y : K) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    Finset.univ.image (fun α ↦ ⟨k, k' α, hk, hk' α, f α⟩)
  obtain ⟨S, T, hT⟩ := IsFiltered.sup_exists O H
  exact ⟨S, T hk, fun α ↦ T (hk' α),
    fun α ↦ hT hk (hk' α) (Finset.mem_image_of_mem _ (Finset.mem_univ α))⟩

lemma exists_common_upper {ι : Type*} [Finite ι] (k : ι → K) :
    ∃ (m : K) (_ : ∀ α, k α ⟶ m), True := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨S, hS⟩ := IsFiltered.sup_objs_exists (Finset.univ.image k)
  exact ⟨S, fun α ↦ (hS (Finset.mem_image_of_mem _ (Finset.mem_univ α))).some, trivial⟩

end Filtered

lemma presheaf_map_comp_apply {C : Type (u + 1)} [Category.{u} C] (P : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1})
    {A B D : C} (a : A ⟶ B) (b : B ⟶ D) (x : ToType (P.obj (op D))) :
    P.map (a ≫ b).op x = P.map a.op (P.map b.op x) := by
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  {K : Type u} [SmallCategory K] [IsFiltered K] {G : K ⥤ Sheaf J AddCommGrpCat.{u + 1}}
  {c : Cocone (G ⋙ sheafToPresheaf J AddCommGrpCat.{u + 1})}
  (hc : ∀ U : C, IsColimit (((evaluation Cᵒᵖ AddCommGrpCat.{u + 1}).obj (op U)).mapCocone c))

section Elements

include hc in

lemma exists_rep (U : C) (x : ToType (c.pt.obj (op U))) :
    ∃ (k : K) (ζ : ToType ((G.obj k).obj.obj (op U))), (c.ι.app k).app (op U) ζ = x :=
  Concrete.isColimit_exists_rep _ (hc U) x

include hc in

lemma exists_map_eq_zero {U : C} {k : K} (ζ : ToType ((G.obj k).obj.obj (op U)))
    (h : (c.ι.app k).app (op U) ζ = 0) :
    ∃ (m : K) (f : k ⟶ m), (G.map f).hom.app (op U) ζ = 0 := by
  have h' : (c.ι.app k).app (op U) ζ = (c.ι.app k).app (op U) 0 := by
    rw [h, map_zero]
  obtain ⟨m, a, b, hab⟩ := (Concrete.isColimit_rep_eq_iff_exists _ (hc U) ζ
    (0 : ToType ((G.obj k).obj.obj (op U)))).1 h'
  refine ⟨IsFiltered.coeq a b, a ≫ IsFiltered.coeqHom a b, ?_⟩
  have e1 : (G.map (a ≫ IsFiltered.coeqHom a b)).hom.app (op U) ζ =
      (G.map (IsFiltered.coeqHom a b)).hom.app (op U) ((G.map a).hom.app (op U) ζ) := by
    rw [Functor.map_comp]; rfl
  have e2 : (G.map a).hom.app (op U) ζ = (G.map b).hom.app (op U) 0 := hab
  rw [e1, e2, map_zero, map_zero]

lemma map_comp_apply {k m n : K} (a : k ⟶ m) (b : m ⟶ n) (V : Cᵒᵖ)
    (x : ToType ((G.obj k).obj.obj V)) :
    (G.map (a ≫ b)).hom.app V x = (G.map b).hom.app V ((G.map a).hom.app V x) := by
  rw [Functor.map_comp]; rfl

lemma ι_w {k m : K} (a : k ⟶ m) (V : Cᵒᵖ) (x : ToType ((G.obj k).obj.obj V)) :
    (c.ι.app m).app V ((G.map a).hom.app V x) = (c.ι.app k).app V x := by
  have := c.w a
  exact congrArg (fun φ ↦ φ.app V x) this

lemma ι_map {k : K} {V V' : Cᵒᵖ} (g : V ⟶ V') (x : ToType ((G.obj k).obj.obj V)) :
    c.pt.map g ((c.ι.app k).app V x) = (c.ι.app k).app V' ((G.obj k).obj.map g x) :=
  (NatTrans.naturality_apply (c.ι.app k) g x).symm

lemma map_restrict {k m : K} (a : k ⟶ m) {V V' : Cᵒᵖ} (g : V ⟶ V')
    (x : ToType ((G.obj k).obj.obj V)) :
    (G.obj m).obj.map g ((G.map a).hom.app V x) = (G.map a).hom.app V' ((G.obj k).obj.map g x) :=
  (NatTrans.naturality_apply (G.map a).hom g x).symm

end Elements

include hc in

theorem eq_zero_of_ofArrows {U : C} {ι : Type*} [Finite ι] {W : ι → C} (f : ∀ α, W α ⟶ U)
    (hf : Sieve.ofArrows W f ∈ J U) (z : ToType (c.pt.obj (op U)))
    (hz : ∀ α, c.pt.map (f α).op z = 0) : z = 0 := by
  obtain ⟨k, ζ, rfl⟩ := exists_rep hc U z
  have h1 (α : ι) : ∃ (m : K) (g : k ⟶ m),
      (G.map g).hom.app (op (W α)) ((G.obj k).obj.map (f α).op ζ) = 0 :=
    exists_map_eq_zero hc _ ((ι_map (f α).op ζ).symm.trans (hz α))
  choose m g hg using h1
  obtain ⟨n, h, e, he⟩ := exists_common_coeq k m g
  have h2 : (G.map h).hom.app (op U) ζ = 0 := by
    refine sheaf_eq_zero_of_ofArrows (G.obj n) f hf _ (fun α ↦ ?_)
    rw [map_restrict, ← he α, map_comp_apply, hg α, map_zero]
  rw [← ι_w h (op U) ζ, h2, map_zero]

include hc in

theorem exists_glue_of_ofArrows [HasPullbacks C] {U : C} {ι : Type*} [Finite ι] {W : ι → C}
    (f : ∀ α, W α ⟶ U) (hf : Sieve.ofArrows W f ∈ J U)
    (t : ∀ α, ToType (c.pt.obj (op (W α))))
    (ht : ∀ α β, c.pt.map (pullback.fst (f α) (f β)).op (t α) =
      c.pt.map (pullback.snd (f α) (f β)).op (t β)) :
    ∃ s : ToType (c.pt.obj (op U)), ∀ α, c.pt.map (f α).op s = t α := by
  choose k τ hτ using fun α ↦ exists_rep hc (W α) (t α)
  obtain ⟨k₀, g, -⟩ := exists_common_upper k
  obtain ⟨τ₀, ht₀⟩ : ∃ τ₀ : ∀ α, ToType ((G.obj k₀).obj.obj (op (W α))),
      ∀ α, (c.ι.app k₀).app _ (τ₀ α) = t α :=
    ⟨fun α ↦ (G.map (g α)).hom.app _ (τ α), fun α ↦ (ι_w (g α) _ (τ α)).trans (hτ α)⟩

  have hpair (q : ι × ι) : ∃ (m : K) (e : k₀ ⟶ m),
      (G.map e).hom.app _ ((G.obj k₀).obj.map (pullback.fst (f q.1) (f q.2)).op (τ₀ q.1)) =
      (G.map e).hom.app _ ((G.obj k₀).obj.map (pullback.snd (f q.1) (f q.2)).op (τ₀ q.2)) := by
    obtain ⟨α, β⟩ := q
    have h := ht α β
    rw [← ht₀ α, ← ht₀ β, ι_map, ι_map] at h
    obtain ⟨m, a, b, hab⟩ := (Concrete.isColimit_rep_eq_iff_exists _ (hc _) _ _).1 h
    refine ⟨IsFiltered.coeq a b, a ≫ IsFiltered.coeqHom a b, ?_⟩
    have hab' : (G.map a).hom.app _ ((G.obj k₀).obj.map (pullback.fst (f α) (f β)).op (τ₀ α)) =
        (G.map b).hom.app _ ((G.obj k₀).obj.map (pullback.snd (f α) (f β)).op (τ₀ β)) := hab
    rw [map_comp_apply, hab', ← map_comp_apply, IsFiltered.coeq_condition]
  choose m e he using hpair
  obtain ⟨k₁, h, g', hg'⟩ := exists_common_coeq k₀ m e
  have hσ (α β : ι) : (G.obj k₁).obj.map (pullback.fst (f α) (f β)).op
        ((G.map h).hom.app _ (τ₀ α)) =
      (G.obj k₁).obj.map (pullback.snd (f α) (f β)).op ((G.map h).hom.app _ (τ₀ β)) := by
    have := he (α, β)
    dsimp only at this
    rw [map_restrict h (pullback.fst (f α) (f β)).op (τ₀ α),
      map_restrict h (pullback.snd (f α) (f β)).op (τ₀ β), ← hg' (α, β),
      map_comp_apply (e (α, β)) (g' (α, β)), map_comp_apply (e (α, β)) (g' (α, β)), this]
  obtain ⟨s₁, hs₁⟩ := sheaf_glue_of_ofArrows (G.obj k₁) f hf
    (fun α ↦ (G.map h).hom.app _ (τ₀ α)) (fun α β Z g₁ g₂ hg ↦ by
    let l := pullback.lift g₁ g₂ hg
    have e1 : (G.obj k₁).obj.map g₁.op ((G.map h).hom.app _ (τ₀ α)) =
        (G.obj k₁).obj.map l.op ((G.obj k₁).obj.map (pullback.fst (f α) (f β)).op ((G.map h).hom.app _ (τ₀ α))) := by
      rw [← presheaf_map_comp_apply, pullback.lift_fst]
    have e2 : (G.obj k₁).obj.map g₂.op ((G.map h).hom.app _ (τ₀ β)) =
        (G.obj k₁).obj.map l.op ((G.obj k₁).obj.map (pullback.snd (f α) (f β)).op ((G.map h).hom.app _ (τ₀ β))) := by
      rw [← presheaf_map_comp_apply, pullback.lift_snd]
    rw [e1, e2, hσ α β])
  refine ⟨(c.ι.app k₁).app _ s₁, fun α ↦ ?_⟩
  rw [ι_map, hs₁ α]
  exact (ι_w h _ (τ₀ α)).trans (ht₀ α)

section Bij

variable [HasWeakSheafify J AddCommGrpCat.{u + 1}] (Q : ObjectProperty C)
  (hQ : ∀ U, Q U → ∀ S ∈ J U, ∃ (ι : Type u) (_ : Finite ι) (W : ι → C) (f : ∀ α, W α ⟶ U),
    (∀ α, Q (W α)) ∧ (∀ α, S.arrows (f α)) ∧ Sieve.ofArrows W f ∈ J U)

include hc hQ in

theorem injective_toSheafify_of_finite [Presheaf.IsLocallyInjective J (toSheafify J c.pt)]
    {U : C} (hU : Q U) : Function.Injective ((toSheafify J c.pt).app (op U)) := by
  intro x y hxy
  have hS := Presheaf.equalizerSieve_mem J (toSheafify J c.pt) x y hxy
  obtain ⟨ι, _, W, f, -, hfS, hf⟩ := hQ U hU _ hS
  have := eq_zero_of_ofArrows hc f hf (x - y) (fun α ↦ by
    rw [map_sub, sub_eq_zero]
    exact hfS α)
  exact sub_eq_zero.mp this

include hc hQ in

theorem surjective_toSheafify_of_finite [HasPullbacks C]
    [Presheaf.IsLocallyInjective J (toSheafify J c.pt)]
    [Presheaf.IsLocallySurjective J (toSheafify J c.pt)]
    (hQpb : ∀ {A B D : C} (f : A ⟶ D) (g : B ⟶ D), Q A → Q B → Q D → Q (pullback f g))
    {U : C} (hU : Q U) : Function.Surjective ((toSheafify J c.pt).app (op U)) := by
  intro y
  have hS := Presheaf.imageSieve_mem J (toSheafify J c.pt) y
  obtain ⟨ι, _, W, f, hW, hfS, hf⟩ := hQ U hU _ hS
  choose t ht using hfS
  let aP := sheafify J c.pt
  have hmap {A B D : C} (a : A ⟶ B) (b : B ⟶ D) (x : ToType (aP.obj (op D))) :
      aP.map (a ≫ b).op x = aP.map a.op (aP.map b.op x) := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  obtain ⟨s, hs⟩ := exists_glue_of_ofArrows hc f hf t (fun α β ↦ by
    apply injective_toSheafify_of_finite hc Q hQ (hQpb _ _ (hW α) (hW β) hU)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, ht α, ht β, ← hmap, ← hmap,
      pullback.condition])
  refine ⟨s, ?_⟩
  have := sheaf_eq_zero_of_ofArrows ((presheafToSheaf J _).obj c.pt) f hf
    ((toSheafify J c.pt).app _ s - y) (fun α ↦ by
      change aP.map (f α).op ((toSheafify J c.pt).app _ s - y) = 0
      rw [map_sub, ← NatTrans.naturality_apply, hs α, ht α, sub_self])
  exact sub_eq_zero.mp this

include hc hQ in

theorem bijective_toSheafify_of_finite [HasPullbacks C]
    [Presheaf.IsLocallyInjective J (toSheafify J c.pt)]
    [Presheaf.IsLocallySurjective J (toSheafify J c.pt)]
    (hQpb : ∀ {A B D : C} (f : A ⟶ D) (g : B ⟶ D), Q A → Q B → Q D → Q (pullback f g))
    {U : C} (hU : Q U) : Function.Bijective ((toSheafify J c.pt).app (op U)) :=
  ⟨injective_toSheafify_of_finite hc Q hQ hU, surjective_toSheafify_of_finite hc Q hQ hQpb hU⟩

end Bij

section Sections

variable [HasWeakSheafify J AddCommGrpCat.{u + 1}] [HasPullbacks C] (G) (Q : ObjectProperty C)
  (hQ : ∀ U, Q U → ∀ S ∈ J U, ∃ (ι : Type u) (_ : Finite ι) (W : ι → C) (f : ∀ α, W α ⟶ U),
    (∀ α, Q (W α)) ∧ (∀ α, S.arrows (f α)) ∧ Sieve.ofArrows W f ∈ J U)
  (hQpb : ∀ {A B D : C} (f : A ⟶ D) (g : B ⟶ D), Q A → Q B → Q D → Q (pullback f g))
  [∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}, Presheaf.IsLocallyInjective J (toSheafify J P)]
  [∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}, Presheaf.IsLocallySurjective J (toSheafify J P)]

/-- The colimit of the underlying presheaves of the diagram `G`. -/
abbrev colimP : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1} := colimit (G ⋙ sheafToPresheaf J AddCommGrpCat.{u + 1})

include hQ hQpb in

theorem bijective_toSheafify_colimit {U : C} (hU : Q U) :
    Function.Bijective ((toSheafify J (colimP G)).app (op U)) :=
  bijective_toSheafify_of_finite (c := colimit.cocone _)
    (fun U ↦ isColimitOfPreserves ((evaluation Cᵒᵖ AddCommGrpCat.{u + 1}).obj (op U))
      (colimit.isColimit _)) Q hQ hQpb hU

include hQ hQpb in

/-- Sections over an object of `Q` send the sheafified colimit cocone to a colimit cocone. -/
def isColimitSheafifyCoconeSections {U : C} (hU : Q U) :
    IsColimit (((sheafSections J AddCommGrpCat.{u + 1}).obj (op U)).mapCocone
      (Sheaf.sheafifyCocone (colimit.cocone (G ⋙ sheafToPresheaf J AddCommGrpCat.{u + 1})))) := by
  let E := colimit.cocone (G ⋙ sheafToPresheaf J AddCommGrpCat.{u + 1})
  have hE : IsColimit (((evaluation Cᵒᵖ AddCommGrpCat.{u + 1}).obj (op U)).mapCocone E) :=
    isColimitOfPreserves _ (colimit.isColimit _)
  have : IsIso ((toSheafify J E.pt).app (op U)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_toSheafify_colimit G Q hQ hQpb hU)
  refine IsColimit.ofIsoColimit hE (Cocone.ext (asIso ((toSheafify J E.pt).app (op U)))
    (fun k ↦ ?_))
  change (E.ι.app k).app (op U) ≫ (toSheafify J E.pt).app (op U) =
    ((Sheaf.sheafifyCocone E).ι.app k).hom.app (op U)
  rw [Sheaf.sheafifyCocone_ι_app_val]
  rfl

include hQ hQpb in

theorem preservesColimit_sections_of_finite {U : C} (hU : Q U) :
    PreservesColimit G ((sheafSections J AddCommGrpCat.{u + 1}).obj (op U)) :=
  preservesColimit_of_preserves_colimit_cocone
    (Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _))
    (isColimitSheafifyCoconeSections G Q hQ hQpb hU)

end Sections

end WeilConjectures.Etale.FilteredColim


