-- Prove2me | Definitions.hex_0d.hex_4b.Def_WeilConjectures_Etale_PointSheaf
-- name    : WeilConjectures_Etale_PointSheaf
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:34.801679+00:00
-- url     : https://prove2.me/theorems/0d4bd668-f28a-52af-8182-cd82914f9ea8
-- title:
--   The sheaf of finitely supported functions on points
-- statement:
--   Let $(\mathcal C,J)$ be a site with a points functor $Pt:\mathcal C\to\mathrm{Type}$ and a class $Q$ of quasi-compact objects such that covering sieves are jointly surjective on points and $Pt$ preserves fibre products. `Dpre` is the presheaf $V\mapsto$ the group of functions $Pt(V)\to\mathbb Z$ that are locally of a prescribed finite form (`Dsub`), with restrictions `Dres`; it is a sheaf (`Dsheaf`).
-- source:
--   Auxiliary material of this formalization (étale cohomology of curves), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_4e.Def_WeilConjectures_Etale_Cartan
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_99.hex_cc.Def_WeilConjectures_Etale_CechInjectiveAcyclic
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The sheaf of finitely supported functions on points -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale.Cech

universe u

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C] [HasPullbacks C]
  (Pt : C ⥤ Type u) (Q : Set C)

def Dsub (V : C) : AddSubgroup (Pt.obj V → ℤ) where
  carrier := {φ | ∀ (W : C) (h : W ⟶ V), W ∈ Q → (Function.support (φ ∘ Pt.map h)).Finite}
  zero_mem' := fun W h _ ↦ by
    have : Function.support ((0 : Pt.obj V → ℤ) ∘ Pt.map h) = ∅ := by
      ext; simp
    rw [this]; exact Set.finite_empty
  add_mem' := fun {a b} ha hb W h hW ↦
    ((ha W h hW).union (hb W h hW)).subset (Function.support_add (a ∘ Pt.map h) (b ∘ Pt.map h))
  neg_mem' := fun {a} ha W h hW ↦ by
    have : Function.support ((-a) ∘ Pt.map h) = Function.support (a ∘ Pt.map h) :=
      Function.support_neg (a ∘ Pt.map h)
    change (Function.support ((-a) ∘ _)).Finite
    rw [this]
    exact ha W h hW

variable {Pt Q} in
lemma Dsub_comp {V W : C} (h : W ⟶ V) {φ : Pt.obj V → ℤ} (hφ : φ ∈ Dsub Pt Q V) :
    φ ∘ Pt.map h ∈ Dsub Pt Q W := fun W' h' hW' ↦ by
  have := hφ W' (h' ≫ h) hW'
  convert this using 2
  funext x
  simp

def Dres {V W : C} (h : W ⟶ V) : Dsub Pt Q V →+ Dsub Pt Q W where
  toFun φ := ⟨φ.1 ∘ Pt.map h, Dsub_comp h φ.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def Dpre : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj V := AddCommGrpCat.of (ULift.{u + 1} (Dsub Pt Q V.unop))
  map h := AddCommGrpCat.ofHom ((AddEquiv.ulift.symm : Dsub Pt Q _ ≃+ ULift _).toAddMonoidHom.comp
    ((Dres Pt Q h.unop).comp AddEquiv.ulift.toAddMonoidHom))
  map_id V := by
    ext φ
    simp [Dres, AddEquiv.ulift]
    rfl
  map_comp f g := by
    ext φ
    simp [Dres, AddEquiv.ulift]
    rfl

variable {Pt Q}

abbrev val {V : C} (s : ToType ((Dpre Pt Q).obj (op V))) : Pt.obj V → ℤ := s.down.1

lemma val_map {V W : C} (h : W ⟶ V) (s : ToType ((Dpre Pt Q).obj (op V))) :
    val ((Dpre Pt Q).map h.op s) = val s ∘ Pt.map h := rfl

lemma val_injective {V : C} : Function.Injective (val (Pt := Pt) (Q := Q) (V := V)) :=
  fun _ _ h ↦ ULift.ext _ _ (Subtype.ext h)

lemma val_add {V : C} (s t : ToType ((Dpre Pt Q).obj (op V))) : val (s + t) = val s + val t := rfl

lemma val_zero {V : C} : val (0 : ToType ((Dpre Pt Q).obj (op V))) = 0 := rfl

lemma val_zsmul {V : C} (k : ℤ) (s : ToType ((Dpre Pt Q).obj (op V))) :
    val (k • s) = k • val s := rfl

lemma val_sum {V : C} {ι : Type*} (S : Finset ι) (s : ι → ToType ((Dpre Pt Q).obj (op V))) :
    val (∑ i ∈ S, s i) = ∑ i ∈ S, val (s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add, ih]

abbrev mkD {V : C} (φ : Pt.obj V → ℤ) (hφ : φ ∈ Dsub Pt Q V) : ToType ((Dpre Pt Q).obj (op V)) :=
  ULift.up ⟨φ, hφ⟩

variable (Pt Q) in

structure PointData (J : GrothendieckTopology C) : Prop where
  jointly : ∀ {U : C} (R : Sieve U), R ∈ J U → ∀ u : Pt.obj U,
    ∃ (W : C) (f : W ⟶ U), R f ∧ ∃ w, Pt.map f w = u
  pb_lift : ∀ {A B U : C} (f : A ⟶ U) (g : B ⟶ U) (a : Pt.obj A) (b : Pt.obj B),
    Pt.map f a = Pt.map g b →
      ∃ z : Pt.obj (pullback f g), Pt.map (pullback.fst f g) z = a ∧ Pt.map (pullback.snd f g) z = b
  pb_mem : ∀ {A B U : C} (f : A ⟶ U) (g : B ⟶ U), A ∈ Q → B ∈ Q → U ∈ Q → pullback f g ∈ Q
  wp_lift : ∀ {n : ℕ} {U : C} (V : Fin (n + 1) → C) (π : ∀ k, V k ⟶ U) (t : ∀ k, Pt.obj (V k)),
    (∀ k l, Pt.map (π k) (t k) = Pt.map (π l) (t l)) →
      ∃ x : Pt.obj (widePullback U V π), ∀ k, Pt.map (WidePullback.π π k) x = t k
  wp_ext : ∀ {n : ℕ} {U : C} (V : Fin (n + 1) → C) (π : ∀ k, V k ⟶ U)
    (x y : Pt.obj (widePullback U V π)),
    (∀ k, Pt.map (WidePullback.π π k) x = Pt.map (WidePullback.π π k) y) → x = y
  wp_mem : ∀ {n : ℕ} {U : C} (V : Fin (n + 1) → C) (π : ∀ k, V k ⟶ U),
    U ∈ Q → (∀ k, V k ∈ Q) → widePullback U V π ∈ Q
  refine : ∀ U ∈ Q, ∀ R ∈ J U, ∃ (ι : Type (u + 1)) (_ : Finite ι) (W : ι → C)
    (f : ∀ i, W i ⟶ U), (∀ i, W i ∈ Q) ∧ (∀ i, R (f i)) ∧ Sieve.ofArrows W f ∈ J U

variable {J : GrothendieckTopology C} (hP : PointData Pt Q J)

section Sheaf

include hP

lemma eq_of_lifts {V : C} {R : Sieve V} {x : Presieve.FamilyOfElements (Dpre Pt Q ⋙ forget _) R.arrows}
    (hx : x.Compatible) {W₁ W₂ : C} {f₁ : W₁ ⟶ V} {f₂ : W₂ ⟶ V} (h₁ : R f₁) (h₂ : R f₂)
    {w₁ : Pt.obj W₁} {w₂ : Pt.obj W₂} (hw : Pt.map f₁ w₁ = Pt.map f₂ w₂) :
    val (x f₁ h₁) w₁ = val (x f₂ h₂) w₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := hP.pb_lift f₁ f₂ w₁ w₂ hw
  have := hx (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) h₁ h₂ pullback.condition
  have h := congr_arg (fun s ↦ val s z) this
  change (val (x f₁ h₁) ∘ Pt.map (pullback.fst f₁ f₂)) z =
    (val (x f₂ h₂) ∘ Pt.map (pullback.snd f₁ f₂)) z at h
  simpa [hz₁, hz₂] using h

def glue {V : C} {R : Sieve V} (hR : R ∈ J V)
    (x : Presieve.FamilyOfElements (Dpre Pt Q ⋙ forget _) R.arrows) (v : Pt.obj V) : ℤ :=
  let h := hP.jointly R hR v
  val (x h.choose_spec.choose h.choose_spec.choose_spec.1) h.choose_spec.choose_spec.2.choose

lemma glue_eq {V : C} {R : Sieve V} (hR : R ∈ J V)
    {x : Presieve.FamilyOfElements (Dpre Pt Q ⋙ forget _) R.arrows} (hx : x.Compatible)
    {W : C} {f : W ⟶ V} (hf : R f) (w : Pt.obj W) :
    glue hP hR x (Pt.map f w) = val (x f hf) w := by
  let h := hP.jointly R hR (Pt.map f w)
  exact eq_of_lifts hP hx _ _ h.choose_spec.choose_spec.2.choose_spec

lemma glue_mem {V : C} {R : Sieve V} (hR : R ∈ J V)
    {x : Presieve.FamilyOfElements (Dpre Pt Q ⋙ forget _) R.arrows} (hx : x.Compatible) :
    glue hP hR x ∈ Dsub Pt Q V := by
  intro W h hW
  obtain ⟨ι, _, W', g, hW', hg, hcov⟩ := hP.refine W hW (R.pullback h) (J.pullback_stable h hR)
  have hsub : Function.support (glue hP hR x ∘ Pt.map h) ⊆
      ⋃ i, Pt.map (g i) '' Function.support (val (x (g i ≫ h) (hg i))) := by
    intro w hw
    obtain ⟨W'', f'', hf'', w'', rfl⟩ := hP.jointly _ hcov w
    obtain ⟨_, a, _, ⟨i⟩, rfl⟩ := hf''
    refine Set.mem_iUnion.2 ⟨i, Pt.map a w'', ?_, by simp [Functor.map_comp_apply]⟩
    simp only [Function.mem_support, Function.comp_apply, ne_eq] at hw ⊢
    rwa [Functor.map_comp_apply, ← Functor.map_comp_apply,
      glue_eq hP hR hx (hg i)] at hw
  refine Set.Finite.subset (Set.finite_iUnion fun i ↦ Set.Finite.image _ ?_) hsub
  have := (x (g i ≫ h) (hg i)).down.2 (W' i) (𝟙 _) (hW' i)
  convert this using 2
  funext w
  simp

theorem isSheaf_Dpre : Presheaf.IsSheaf J (Dpre Pt Q) := by
  refine (Presheaf.isSheaf_iff_isSheaf_forget J (Dpre Pt Q) (forget AddCommGrpCat)).mpr
    ((isSheaf_iff_isSheaf_of_type J _).mpr fun V R hR ↦ ?_)
  intro x hx
  refine ⟨mkD (glue hP hR x) (glue_mem hP hR hx), fun W f hf ↦ ?_, fun t ht ↦ ?_⟩
  · apply val_injective
    funext w
    exact glue_eq hP hR hx hf w
  · apply val_injective
    funext v
    obtain ⟨W, f, hf, w, rfl⟩ := hP.jointly R hR v
    change val t (Pt.map f w) = glue hP hR x (Pt.map f w)
    rw [glue_eq hP hR hx hf, ← ht f hf]
    rfl

end Sheaf

section Tuples

variable {U : C} (𝒰 : Family.{u + 1} U)

variable (Pt) in

def PTup (n : ℕ) : Type (u + 1) :=
  {p : Fin (n + 1) → Σ i : 𝒰.ι, Pt.obj (𝒰.V i) //
    ∀ k l, Pt.map (𝒰.π (p k).1) (p k).2 = Pt.map (𝒰.π (p l).1) (p l).2}

variable {𝒰}

abbrev PTup.idx {n : ℕ} (p : PTup Pt 𝒰 n) : Fin (n + 1) → 𝒰.ι := fun k ↦ (p.1 k).1

include hP in
lemma PTup.exists_pt {n : ℕ} (p : PTup Pt 𝒰 n) :
    ∃ x : Pt.obj (nerve 𝒰 p.idx), ∀ k, Pt.map (proj 𝒰 p.idx k) x = (p.1 k).2 :=
  hP.wp_lift (fun k ↦ 𝒰.V (p.idx k)) (fun k ↦ 𝒰.π (p.idx k)) (fun k ↦ (p.1 k).2) p.2

def PTup.pt {n : ℕ} (p : PTup Pt 𝒰 n) : Pt.obj (nerve 𝒰 p.idx) := (p.exists_pt hP).choose

lemma PTup.proj_pt {n : ℕ} (p : PTup Pt 𝒰 n) (k : Fin (n + 1)) :
    Pt.map (proj 𝒰 p.idx k) (p.pt hP) = (p.1 k).2 := (p.exists_pt hP).choose_spec k

lemma map_proj_comp_π {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (x : Pt.obj (nerve 𝒰 σ)) (k : Fin (n + 1)) :
    Pt.map (𝒰.π (σ k)) (Pt.map (proj 𝒰 σ k) x) = Pt.map (base 𝒰 σ) x := by
  have : proj 𝒰 σ k ≫ 𝒰.π (σ k) = base 𝒰 σ := WidePullback.π_arrow (arr 𝒰 σ) k
  rw [← Functor.map_comp_apply, this]

def ofPt {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (x : Pt.obj (nerve 𝒰 σ)) : PTup Pt 𝒰 n :=
  ⟨fun k ↦ ⟨σ k, Pt.map (proj 𝒰 σ k) x⟩, fun k l ↦ by
    simp only
    rw [map_proj_comp_π, map_proj_comp_π]⟩

lemma ofPt_pt {n : ℕ} (p : PTup Pt 𝒰 n) : ofPt p.idx (p.pt hP) = p := by
  apply Subtype.ext
  funext k
  exact Sigma.ext rfl (heq_of_eq (p.proj_pt hP k))

lemma pt_ofPt {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (x : Pt.obj (nerve 𝒰 σ)) :
    (ofPt σ x).pt hP = x :=
  hP.wp_ext _ _ _ _ fun k ↦ (ofPt σ x).proj_pt hP k

def PTup.re {m n : ℕ} (τ : Fin (m + 1) → Fin (n + 1)) (p : PTup Pt 𝒰 n) : PTup Pt 𝒰 m :=
  ⟨p.1 ∘ τ, fun k l ↦ p.2 (τ k) (τ l)⟩

lemma ofPt_nerveMap {m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1))
    (x : Pt.obj (nerve 𝒰 σ)) :
    ofPt (σ ∘ τ) (Pt.map (nerveMap 𝒰 σ τ) x) = (ofPt σ x).re τ := by
  apply Subtype.ext
  funext k
  refine Sigma.ext rfl (heq_of_eq ?_)
  change Pt.map (proj 𝒰 (σ ∘ τ) k) (Pt.map (nerveMap 𝒰 σ τ) x) = Pt.map (proj 𝒰 σ (τ k)) x
  rw [← Functor.map_comp_apply, nerveMap_proj]

abbrev PTup.bp {n : ℕ} (p : PTup Pt 𝒰 n) : Pt.obj U := Pt.map (𝒰.π (p.1 0).1) (p.1 0).2

lemma PTup.bp_eq {n : ℕ} (p : PTup Pt 𝒰 n) (k : Fin (n + 1)) :
    Pt.map (𝒰.π (p.1 k).1) (p.1 k).2 = p.bp := p.2 k 0

lemma PTup.bp_re {m n : ℕ} (τ : Fin (m + 1) → Fin (n + 1)) (p : PTup Pt 𝒰 n) :
    (p.re τ).bp = p.bp := p.2 (τ 0) 0

def ev {n : ℕ} (c : Cochain 𝒰 (Dpre Pt Q) n) (p : PTup Pt 𝒰 n) : ℤ := val (c p.idx) (p.pt hP)

lemma ev_ofPt {n : ℕ} (c : Cochain 𝒰 (Dpre Pt Q) n) (σ : Fin (n + 1) → 𝒰.ι)
    (x : Pt.obj (nerve 𝒰 σ)) : ev hP c (ofPt σ x) = val (c σ) x := by
  show val (c σ) ((ofPt σ x).pt hP) = _
  rw [pt_ofPt]

lemma ev_zero {n : ℕ} (p : PTup Pt 𝒰 n) : ev hP (0 : Cochain 𝒰 (Dpre Pt Q) n) p = 0 := rfl

lemma ev_dC {n : ℕ} (c : Cochain 𝒰 (Dpre Pt Q) n) (p : PTup Pt 𝒰 (n + 1)) :
    ev hP (dC 𝒰 (Dpre Pt Q) n c) p =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) * ev hP c (p.re (Fin.succAbove i)) := by
  unfold ev
  rw [dC_apply, val_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [val_zsmul, Pi.smul_apply, smul_eq_mul, val_map]
  congr 1
  change val (c (p.idx ∘ Fin.succAbove i)) (Pt.map (nerveMap 𝒰 p.idx (Fin.succAbove i)) (p.pt hP)) =
    ev hP c (p.re (Fin.succAbove i))
  rw [← ev_ofPt hP, ofPt_nerveMap, ofPt_pt]

end Tuples

section Contraction

variable {U : C} {𝒰 : Family.{u + 1} U} (h𝒰 : Sieve.ofArrows 𝒰.V 𝒰.π ∈ J U)

include hP h𝒰 in
lemma exists_sec (u : Pt.obj U) : ∃ s : Σ i : 𝒰.ι, Pt.obj (𝒰.V i), Pt.map (𝒰.π s.1) s.2 = u := by
  obtain ⟨W, f, hf, w, rfl⟩ := hP.jointly _ h𝒰 u
  obtain ⟨_, a, _, ⟨i⟩, rfl⟩ := hf
  exact ⟨⟨i, Pt.map a w⟩, by rw [← Functor.map_comp_apply]⟩

def sec (u : Pt.obj U) : Σ i : 𝒰.ι, Pt.obj (𝒰.V i) := (exists_sec hP h𝒰 u).choose

lemma sec_spec (u : Pt.obj U) : Pt.map (𝒰.π (sec hP h𝒰 u).1) (sec hP h𝒰 u).2 = u :=
  (exists_sec hP h𝒰 u).choose_spec

def PTup.cons {n : ℕ} (p : PTup Pt 𝒰 n) : PTup Pt 𝒰 (n + 1) :=
  ⟨Fin.cons (sec hP h𝒰 p.bp) p.1, by
    have h : ∀ k, Pt.map (𝒰.π ((Fin.cons (sec hP h𝒰 p.bp) p.1 : Fin (n + 2) → _) k).1)
        ((Fin.cons (sec hP h𝒰 p.bp) p.1 : Fin (n + 2) → _) k).2 = p.bp := fun k ↦ by
      induction k using Fin.cases with
      | zero => exact sec_spec hP h𝒰 _
      | succ k => exact p.bp_eq k
    intro k l
    rw [h k, h l]⟩

lemma PTup.re_zero_cons {n : ℕ} (p : PTup Pt 𝒰 n) : (p.cons hP h𝒰).re (Fin.succAbove 0) = p := by
  apply Subtype.ext
  funext k
  simp [PTup.re, PTup.cons]

lemma PTup.re_succ_cons {n : ℕ} (p : PTup Pt 𝒰 (n + 1)) (i : Fin (n + 2)) :
    (p.cons hP h𝒰).re (Fin.succAbove i.succ) = (p.re (Fin.succAbove i)).cons hP h𝒰 := by
  apply Subtype.ext
  funext k
  induction k using Fin.cases with
  | zero =>
    simp only [PTup.re, PTup.cons, Function.comp_apply, Fin.succ_succAbove_zero, Fin.cons_zero]
    exact congrArg _ (PTup.bp_re (Fin.succAbove i) p).symm
  | succ k =>
    simp only [PTup.re, PTup.cons, Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]

lemma bp_ofPt {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (x : Pt.obj (nerve 𝒰 σ)) :
    (ofPt σ x).bp = Pt.map (base 𝒰 σ) x :=
  map_proj_comp_π σ x 0

def consMap {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) {W : C} (h : W ⟶ nerve 𝒰 σ) (j : 𝒰.ι) :
    pullback (h ≫ base 𝒰 σ) (𝒰.π j) ⟶ nerve 𝒰 (Fin.cons j σ : Fin (n + 2) → 𝒰.ι) :=
  WidePullback.lift (pullback.fst _ _ ≫ h ≫ base 𝒰 σ)
    (Fin.cases (motive := fun k ↦
        pullback (h ≫ base 𝒰 σ) (𝒰.π j) ⟶ 𝒰.V ((Fin.cons j σ : Fin (n + 2) → 𝒰.ι) k))
      (pullback.snd _ _) (fun k ↦ pullback.fst _ _ ≫ h ≫ proj 𝒰 σ k))
    (fun k ↦ by
      induction k using Fin.cases with
      | zero => exact pullback.condition.symm
      | succ k =>
        show (pullback.fst (h ≫ base 𝒰 σ) (𝒰.π j) ≫ h ≫ proj 𝒰 σ k) ≫ 𝒰.π (σ k) = _
        have : proj 𝒰 σ k ≫ 𝒰.π (σ k) = base 𝒰 σ := WidePullback.π_arrow (arr 𝒰 σ) k
        rw [Category.assoc, Category.assoc, this])

lemma consMap_proj_zero {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) {W : C} (h : W ⟶ nerve 𝒰 σ) (j : 𝒰.ι) :
    consMap σ h j ≫ proj 𝒰 (Fin.cons j σ : Fin (n + 2) → 𝒰.ι) 0 = pullback.snd _ _ :=
  WidePullback.lift_π _ _ _ _ _

lemma consMap_proj_succ {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) {W : C} (h : W ⟶ nerve 𝒰 σ) (j : 𝒰.ι)
    (k : Fin (n + 1)) :
    consMap σ h j ≫ proj 𝒰 (Fin.cons j σ : Fin (n + 2) → 𝒰.ι) k.succ =
      pullback.fst _ _ ≫ h ≫ proj 𝒰 σ k :=
  WidePullback.lift_π _ _ _ _ _

lemma ofPt_consMap {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) {W : C} (h : W ⟶ nerve 𝒰 σ) (j : 𝒰.ι)
    (z : Pt.obj (pullback (h ≫ base 𝒰 σ) (𝒰.π j)))
    (hs : sec hP h𝒰 (ofPt σ (Pt.map h (Pt.map (pullback.fst _ _) z))).bp =
      ⟨j, Pt.map (pullback.snd _ _) z⟩) :
    ofPt (Fin.cons j σ : Fin (n + 2) → 𝒰.ι) (Pt.map (consMap σ h j) z) =
      (ofPt σ (Pt.map h (Pt.map (pullback.fst _ _) z))).cons hP h𝒰 := by
  apply Subtype.ext
  funext k
  induction k using Fin.cases with
  | zero =>
    change (⟨j, Pt.map (proj 𝒰 _ 0) (Pt.map (consMap σ h j) z)⟩ : Σ i : 𝒰.ι, Pt.obj (𝒰.V i)) =
      sec hP h𝒰 _
    rw [hs]
    refine Sigma.ext rfl (heq_of_eq ?_)
    change Pt.map (proj 𝒰 _ 0) (Pt.map (consMap σ h j) z) = Pt.map (pullback.snd _ _) z
    rw [← Functor.map_comp_apply, consMap_proj_zero]
    rfl
  | succ k =>
    change (⟨σ k, Pt.map (proj 𝒰 _ k.succ) (Pt.map (consMap σ h j) z)⟩ :
      Σ i : 𝒰.ι, Pt.obj (𝒰.V i)) = ⟨σ k, Pt.map (proj 𝒰 σ k) (Pt.map h (Pt.map (pullback.fst _ _) z))⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    change Pt.map (proj 𝒰 _ k.succ) (Pt.map (consMap σ h j) z) =
      Pt.map (proj 𝒰 σ k) (Pt.map h (Pt.map (pullback.fst _ _) z))
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      consMap_proj_succ]
    rfl

def hfun {n : ℕ} (c : Cochain 𝒰 (Dpre Pt Q) (n + 1)) (σ : Fin (n + 1) → 𝒰.ι)
    (x : Pt.obj (nerve 𝒰 σ)) : ℤ :=
  ev hP c ((ofPt σ x).cons hP h𝒰)

variable [Finite 𝒰.ι] (hV : ∀ i, 𝒰.V i ∈ Q) (hU : U ∈ Q)

include hV hU in
lemma hfun_mem {n : ℕ} (c : Cochain 𝒰 (Dpre Pt Q) (n + 1)) (σ : Fin (n + 1) → 𝒰.ι) :
    hfun hP h𝒰 c σ ∈ Dsub Pt Q (nerve 𝒰 σ) := by
  intro W h hW
  have hsub : Function.support (hfun hP h𝒰 c σ ∘ Pt.map h) ⊆
      ⋃ j, Pt.map (pullback.fst (h ≫ base 𝒰 σ) (𝒰.π j)) ''
        Function.support (val (c (Fin.cons j σ)) ∘ Pt.map (consMap σ h j)) := by
    intro w hw
    obtain ⟨⟨j, t⟩, hs⟩ : ∃ s', sec hP h𝒰 (ofPt σ (Pt.map h w)).bp = s' := ⟨_, rfl⟩
    have hspec := sec_spec hP h𝒰 (ofPt σ (Pt.map h w)).bp
    rw [hs, bp_ofPt] at hspec
    obtain ⟨z, hz₁, hz₂⟩ := hP.pb_lift (h ≫ base 𝒰 σ) (𝒰.π j) w t
      (by rw [Functor.map_comp_apply]; exact hspec.symm)
    refine Set.mem_iUnion.2 ⟨j, z, ?_, hz₁⟩
    simp only [Function.mem_support, Function.comp_apply, ne_eq] at hw ⊢
    rw [← ev_ofPt hP, ofPt_consMap hP h𝒰 σ h j z (by rw [hz₁, hz₂]; exact hs)]
    rwa [hz₁]
  refine Set.Finite.subset (Set.finite_iUnion fun j ↦ Set.Finite.image _ ?_) hsub
  exact (c (Fin.cons j σ)).down.2 _ (consMap σ h j) (hP.pb_mem _ _ hW (hV j) hU)

def hcoch {n : ℕ} (c : Cochain 𝒰 (Dpre Pt Q) (n + 1)) : Cochain 𝒰 (Dpre Pt Q) n :=
  fun σ ↦ mkD (hfun hP h𝒰 c σ) (hfun_mem hP h𝒰 hV hU c σ)

lemma ev_hcoch {n : ℕ} (c : Cochain 𝒰 (Dpre Pt Q) (n + 1)) (p : PTup Pt 𝒰 n) :
    ev hP (hcoch hP h𝒰 hV hU c) p = ev hP c (p.cons hP h𝒰) := by
  change hfun hP h𝒰 c p.idx (p.pt hP) = _
  rw [hfun, ofPt_pt]

include hP h𝒰 hV hU in

theorem cechAcyclic_D : CechAcyclic 𝒰 (Dpre Pt Q) := by
  intro n c hc
  refine ⟨hcoch hP h𝒰 hV hU c, ?_⟩
  funext σ
  apply val_injective
  funext x
  rw [← ev_ofPt hP, ← ev_ofPt hP (c := c), ev_dC]
  simp_rw [ev_hcoch]
  have h0 := ev_dC hP c ((ofPt σ x).cons hP h𝒰)
  rw [hc, ev_zero, Fin.sum_univ_succ, PTup.re_zero_cons] at h0
  simp_rw [PTup.re_succ_cons] at h0
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_neg_one, neg_mul,
    Finset.sum_neg_distrib] at h0
  linarith

end Contraction

section Vanishing

variable [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{u + 1})]

def Dsheaf : Sheaf J AddCommGrpCat.{u + 1} := ⟨Dpre Pt Q, isSheaf_Dpre hP⟩

def pointCartanData : CartanData J where
  𝔅 := Q
  Cov U := {𝒰 | Finite 𝒰.ι ∧ (∀ i, 𝒰.V i ∈ Q) ∧ Sieve.ofArrows 𝒰.V 𝒰.π ∈ J U}
  covering _ _ _ h := h.2.2
  refines U hU S hS := by
    obtain ⟨ι, hι, W, f, hW, hf, hcov⟩ := hP.refine U hU S hS
    exact ⟨⟨ι, W, f⟩, ⟨hι, hW, hcov⟩, hf⟩
  nerve_decomp U hU 𝒰 h n σ := Decomp.of_mem (hP.wp_mem _ _ hU fun k ↦ h.2.1 _)

lemma cechAcyclicFor_D : CechAcyclicFor (pointCartanData hP) (Dsheaf hP) := by
  rintro U hU 𝒰 ⟨hι, hV, hcov⟩
  exact cechAcyclic_D hP hcov hV hU

end Vanishing

end WeilConjectures.Etale.Cech


