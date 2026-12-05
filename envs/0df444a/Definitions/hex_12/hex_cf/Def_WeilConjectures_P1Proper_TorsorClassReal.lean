-- Prove2me | Definitions.hex_12.hex_cf.Def_WeilConjectures_P1Proper_TorsorClassReal
-- name    : WeilConjectures_P1Proper_TorsorClassReal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:13:21.281187+00:00
-- url     : https://prove2.me/theorems/12cfa14d-49fc-5f0b-b057-3cfe6b47c585
-- title:
--   Realizations of finite étale torsors in short exact sequences
-- statement:
--   Let $0\to S_1\to S_2\to S_3\to0$ be a short exact sequence of abelian sheaves on $X_{\text{ét}}$, $e:S_1\cong\underline M$ (the locally constant sheaf, Lean `LCM X M`), $U$ an object of $X_{\text{ét}}$, $s\in S_3(U)$ and $P$ a finite étale $M$-torsor over $U$. A realization of $P$ over $s$ (Lean `Real S e s P`) is a section $y\in S_2(E)$, $E=P\to U\to X$, mapping to $s|_E$ with $\mathrm{act}_m^*y=y+m$ for all $m\in M$. The file introduces `LCM`, the constant sections `cst` and `fcst`, the object `Eobj U P` with `projE`, `actE`, `homE`, the structure `Real` with `Real.pt` (pullback of $y$ along $t:W\to E$), `Real.pbE` and `Real.pullback` (restriction along $V\to U$), and `cls`: the class $\delta(s)\in\operatorname{Ext}^1(\mathbb Z[U],\underline M)$. It proves that points of $E$ over $W$ correspond to sections of $S_2$ lifting $s$, that realizations transfer between sequences, and that `cls` is additive.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ) and its proof, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_11.hex_4d.Def_WeilConjectures_Etale_TorsorSection
import Definitions.hex_45.hex_a9.Def_WeilConjectures_P1Proper_TorsorClassBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Realizations of finite étale torsors in short exact sequences -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}}

/-- The locally constant sheaf with value `M`. -/
abbrev LCM (X : Scheme.{u}) (M : Ab.{u + 1}) : SmallEtaleAbelianSheaf X := LocConstU.LC (X := X) M

/-- The constant section `m`. -/
abbrev cst (W : X.Etale) (m : M) : ToType ((LCM X M).obj.obj (op W)) :=
  (LocallyConstant.const W.left m : LocallyConstant W.left M)

lemma cst_map {W W' : X.Etale} (f : W' ⟶ W) (m : M) :
    (LCM X M).obj.map f.op (cst W m) = cst W' m := rfl

lemma sh_comp_apply {F G H : SmallEtaleAbelianSheaf X} (f : F ⟶ G) (g : G ⟶ H) (W : X.Etaleᵒᵖ)
    (x : ToType (F.obj.obj W)) : (f ≫ g).hom.app W x = g.hom.app W (f.hom.app W x) := rfl

lemma iso_hom_inv_apply {F G : SmallEtaleAbelianSheaf X} (e : F ≅ G) (W : X.Etaleᵒᵖ)
    (x : ToType (G.obj.obj W)) : e.hom.hom.app W (e.inv.hom.app W x) = x := by
  rw [← sh_comp_apply, e.inv_hom_id]
  rfl

lemma iso_inv_hom_apply {F G : SmallEtaleAbelianSheaf X} (e : F ≅ G) (W : X.Etaleᵒᵖ)
    (x : ToType (F.obj.obj W)) : e.inv.hom.app W (e.hom.hom.app W x) = x := by
  rw [← sh_comp_apply, e.hom_inv_id]
  rfl

lemma map_map_apply (F : SmallEtaleAbelianSheaf X) {W W' W'' : X.Etale} (f : W' ⟶ W)
    (g : W'' ⟶ W') (x : ToType (F.obj.obj (op W))) :
    F.obj.map g.op (F.obj.map f.op x) = F.obj.map (g ≫ f).op x := by
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

lemma eq_of_opens (G : SmallEtaleAbelianSheaf X) {W : X.Etale} {ι : Type*} (V : ι → W.left.Opens)
    (hV : ∀ w : W.left, ∃ i, w ∈ V i) {σ₁ σ₂ : ToType (G.obj.obj (op W))}
    (h : ∀ i, G.obj.map (openHom (V i)).op σ₁ = G.obj.map (openHom (V i)).op σ₂) : σ₁ = σ₂ := by
  have hmem : Sieve.ofArrows _ (fun i ↦ openHom (V i)) ∈ Scheme.smallEtaleTopology X W := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun w ↦ ?_
    obtain ⟨i, hi⟩ := hV w
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    change w ∈ Set.range (V i).ι.base
    rw [Scheme.Opens.range_ι]
    exact hi
  refine eq_of_locally G _ hmem σ₁ σ₂ ?_
  rintro Y f ⟨Z, g, _, ⟨i⟩, rfl⟩
  rw [← map_map_apply, ← map_map_apply, h i]

lemma delta_sub {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact) {T : X.Etale}
    (a b : ToType (S.X₃.obj.obj (op T))) :
    delta (smallEtaleSiteTopology X) hS (a - b) =
      delta (smallEtaleSiteTopology X) hS a - delta (smallEtaleSiteTopology X) hS b := by
  unfold delta
  have : (extFreeZeroEquiv (smallEtaleSiteTopology X) T S.X₃).symm (a - b) =
      (extFreeZeroEquiv (smallEtaleSiteTopology X) T S.X₃).symm a -
        (extFreeZeroEquiv (smallEtaleSiteTopology X) T S.X₃).symm b :=
    map_sub (extFreeZeroAddEquiv (smallEtaleSiteTopology X) T S.X₃).symm a b
  rw [this, sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, ← sub_eq_add_neg]

variable (U : X.Etale) (P : FEtTorsor U.left M)

/-- The torsor as an object of the small étale site. -/
abbrev Eobj : X.Etale := Scheme.Etale.mk (P.p ≫ U.hom)

/-- The projection of the torsor object to `U`. -/
def projE : Eobj U P ⟶ U := MorphismProperty.Over.homMk P.p rfl trivial

/-- The action of `m` on the torsor object. -/
def actE (m : M) : Eobj U P ⟶ Eobj U P :=
  MorphismProperty.Over.homMk (P.act m) (by
    change P.act m ≫ P.p ≫ U.hom = P.p ≫ U.hom
    rw [P.act_p_assoc]) trivial

@[simp] lemma projE_left : (projE U P).left = P.p := rfl

@[simp] lemma actE_left (m : M) : (actE U P m).left = P.act m := rfl

@[reassoc (attr := simp)]
lemma actE_projE (m : M) : actE U P m ≫ projE U P = projE U P :=
  MorphismProperty.Over.Hom.ext (P.act_p m)

variable {U P}

/-- A morphism to the torsor object from a section of the torsor. -/
def homE {W : X.Etale} (w : W ⟶ U) (t : W.left ⟶ P.E) (ht : t ≫ P.p = w.left) :
    W ⟶ Eobj U P :=
  MorphismProperty.Over.homMk t (by
    change t ≫ P.p ≫ U.hom = W.hom
    rw [reassoc_of% ht]
    exact MorphismProperty.Over.w w) trivial

@[simp] lemma homE_left {W : X.Etale} (w : W ⟶ U) (t : W.left ⟶ P.E) (ht : t ≫ P.p = w.left) :
    (homE w t ht).left = t := rfl

@[reassoc (attr := simp)]
lemma homE_projE {W : X.Etale} (w : W ⟶ U) (t : W.left ⟶ P.E) (ht : t ≫ P.p = w.left) :
    homE w t ht ≫ projE U P = w :=
  MorphismProperty.Over.Hom.ext ht

lemma projE_surj : Set.range (projE U P).left = Set.univ := Set.range_eq_univ.2 P.surj

variable (S : ShortComplex (SmallEtaleAbelianSheaf X)) (e : S.X₁ ≅ LCM X M)

/-- The image of the constant section `m` in the middle term. -/
abbrev fcst (W : X.Etale) (m : M) : ToType (S.X₂.obj.obj (op W)) :=
  S.f.hom.app _ (e.inv.hom.app _ (cst W m))

lemma fcst_map {W W' : X.Etale} (f : W' ⟶ W) (m : M) :
    S.X₂.obj.map f.op (fcst S e W m) = fcst S e W' m := by
  rw [fcst, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, cst_map]

/-- A realization of a torsor over a section of the quotient. -/
structure Real {U : X.Etale} (s : ToType (S.X₃.obj.obj (op U))) (P : FEtTorsor U.left M) :
    Type (u + 1) where

  y : ToType (S.X₂.obj.obj (op (Eobj U P)))
  g_y : S.g.hom.app _ y = S.X₃.obj.map (projE U P).op s
  act_y : ∀ m, S.X₂.obj.map (actE U P m).op y = y + fcst S e _ m

variable {S e} {s : ToType (S.X₃.obj.obj (op U))}

namespace Real

variable (R : Real S e s P)

/-- The section of the middle term attached to a point of the torsor. -/
abbrev pt {W : X.Etale} (t : W ⟶ Eobj U P) : ToType (S.X₂.obj.obj (op W)) := S.X₂.obj.map t.op R.y

lemma g_pt {W : X.Etale} (t : W ⟶ Eobj U P) :
    S.g.hom.app _ (R.pt t) = S.X₃.obj.map (t ≫ projE U P).op s := by
  rw [pt, NatTrans.naturality_apply, R.g_y, map_map_apply]

lemma pt_comp {W W' : X.Etale} (f : W' ⟶ W) (t : W ⟶ Eobj U P) :
    R.pt (f ≫ t) = S.X₂.obj.map f.op (R.pt t) := by
  rw [pt, pt, map_map_apply]

lemma pt_act {W : X.Etale} (t : W ⟶ Eobj U P) (m : M) :
    R.pt (t ≫ actE U P m) = R.pt t + fcst S e W m := by
  rw [pt, ← map_map_apply, R.act_y, map_add, fcst_map]

lemma pt_actE (m : M) : R.pt (actE U P m) = R.y + fcst S e _ m := by
  rw [pt, R.act_y]

theorem eq_of_pt (hS : S.ShortExact) {W : X.Etale} (t₁ t₂ : W ⟶ Eobj U P)
    (hp : t₁ ≫ projE U P = t₂ ≫ projE U P) (h : R.pt t₁ = R.pt t₂) : t₁ = t₂ := by
  have hp' : t₁.left ≫ P.p = t₂.left ≫ P.p := congrArg (fun k ↦ k.left) hp
  apply MorphismProperty.Over.Hom.ext
  apply Scheme.hom_ext_of_forall
  intro w
  let Q := toPt P
  let m := Q.diffFun t₁.left t₂.left hp' w
  let V := Q.piece t₁.left t₂.left hp' m
  have hw : w ∈ V := (Q.diffFun_eq_iff _ _ hp' w m).1 rfl
  refine ⟨V, hw, ?_⟩
  have hs : V.ι ≫ t₂.left = V.ι ≫ t₁.left ≫ P.act m := Q.piece_spec t₁.left t₂.left hp' m
  have hk : openHom V ≫ t₂ = openHom V ≫ t₁ ≫ actE U P m :=
    MorphismProperty.Over.Hom.ext hs
  have h1 : R.pt (openHom V ≫ t₂) = R.pt (openHom V ≫ t₁) := by rw [pt_comp, pt_comp, h]
  rw [hk, ← Category.assoc, pt_act] at h1
  have h2 : fcst S e (openObj V) m = 0 := by
    have h1' : R.pt (openHom V ≫ t₁) + fcst S e _ m = R.pt (openHom V ≫ t₁) + 0 := by
      rw [add_zero]; exact h1
    exact add_left_cancel h1'
  have h3 : cst (openObj V) m = (0 : ToType ((LCM X M).obj.obj (op (openObj V)))) := by
    have h4 : e.inv.hom.app _ (cst (openObj V) m) = 0 :=
      injective_app_f (smallEtaleSiteTopology X) hS (openObj V) (by rw [map_zero]; exact h2)
    have := congrArg (e.hom.hom.app _) h4
    rwa [iso_hom_inv_apply, map_zero] at this
  have hm : m = 0 := congrArg (fun f : LocallyConstant (openObj V).left M ↦ f ⟨w, hw⟩) h3
  rw [hs, hm, P.act_zero]
  exact congrArg (V.ι ≫ ·) (Category.comp_id t₁.left).symm

theorem exists_pt (hS : S.ShortExact) {W : X.Etale} (w : W ⟶ U)
    (x : ToType (S.X₂.obj.obj (op W))) (hx : S.g.hom.app _ x = S.X₃.obj.map w.op s) :
    ∃ t : W ⟶ Eobj U P, t ≫ projE U P = w ∧ R.pt t = x := by
  classical
  have : Surjective P.p := ⟨P.surj⟩
  let Q := toPt P
  let f₁ := pullback.fst w.left P.p
  let f₂ := pullback.snd w.left P.p
  let WE : X.Etale := Scheme.Etale.mk (f₁ ≫ W.hom)
  let q1 : WE ⟶ W := MorphismProperty.Over.homMk f₁ rfl trivial
  have hf : f₂ ≫ P.p = (q1 ≫ w).left := pullback.condition.symm
  let q2 : WE ⟶ Eobj U P := homE (q1 ≫ w) f₂ hf
  let x₁ := S.X₂.obj.map q1.op x
  let x₂ := R.pt q2
  have hg : S.g.hom.app _ x₂ = S.g.hom.app _ x₁ := by
    rw [R.g_pt, homE_projE, NatTrans.naturality_apply, hx, map_map_apply]
  let d := diff hS x₂ x₁ hg
  have hd : S.f.hom.app _ d = x₁ - x₂ := f_app_diff hS x₂ x₁ hg
  let δ : LocallyConstant WE.left M := e.hom.hom.app _ d
  let τ := Q.actBy f₂ δ
  have hτ : τ ≫ P.p = (q1 ≫ w).left := (Q.actBy_p f₂ δ).trans hf
  let τo := homE (q1 ≫ w) τ hτ

  have h1 : R.pt τo = x₁ := by
    refine eq_of_opens S.X₂ (PtTorsor.fiberOpen δ) (fun z ↦ ⟨δ z, rfl⟩) fun m ↦ ?_
    let V := PtTorsor.fiberOpen δ m
    have hk : openHom V ≫ τo = openHom V ≫ q2 ≫ actE U P m :=
      MorphismProperty.Over.Hom.ext (Q.actBy_restrict f₂ δ m)
    have hδ : (LCM X M).obj.map (openHom V).op δ = cst (openObj V) m := by
      apply LocallyConstant.ext
      rintro ⟨z, hz⟩
      exact hz
    have hdV : S.X₁.obj.map (openHom V).op d = e.inv.hom.app _ (cst (openObj V) m) := by
      rw [← hδ]
      change _ = e.inv.hom.app _ ((LCM X M).obj.map _ (e.hom.hom.app _ d))
      rw [← NatTrans.naturality_apply e.hom.hom, iso_inv_hom_apply]
    have hx₁ : x₁ = x₂ + S.f.hom.app _ d := by rw [hd]; abel
    rw [← R.pt_comp, hk, ← Category.assoc, R.pt_act, R.pt_comp, hx₁, map_add,
      ← NatTrans.naturality_apply S.f.hom, hdV]

  let k1 := pullback.fst f₁ f₁
  let k2 := pullback.snd f₁ f₁
  let Ko : X.Etale := Scheme.Etale.mk (k1 ≫ f₁ ≫ W.hom)
  let k1o : Ko ⟶ WE := MorphismProperty.Over.homMk k1 rfl trivial
  let k2o : Ko ⟶ WE := MorphismProperty.Over.homMk k2 (by
    change k2 ≫ f₁ ≫ W.hom = k1 ≫ f₁ ≫ W.hom
    rw [pullback.condition_assoc]) trivial
  have hk12 : k1o ≫ q1 = k2o ≫ q1 := MorphismProperty.Over.Hom.ext pullback.condition
  have h2 : k1 ≫ τ = k2 ≫ τ := by
    have := R.eq_of_pt hS (k1o ≫ τo) (k2o ≫ τo)
      (by rw [Category.assoc, Category.assoc, homE_projE, ← Category.assoc, hk12,
        Category.assoc])
      (by rw [R.pt_comp, R.pt_comp, h1, map_map_apply, map_map_apply, hk12])
    exact congrArg (fun k ↦ k.left) this

  let σ := EffectiveEpi.desc f₁ τ (fun {Z} g₁ g₂ hg ↦ by
    calc g₁ ≫ τ = (pullback.lift g₁ g₂ hg ≫ k1) ≫ τ := by rw [pullback.lift_fst]
      _ = (pullback.lift g₁ g₂ hg ≫ k2) ≫ τ := by rw [Category.assoc, Category.assoc, h2]
      _ = g₂ ≫ τ := by rw [pullback.lift_snd])
  have hσ : f₁ ≫ σ = τ := EffectiveEpi.fac f₁ τ _
  have hσp : σ ≫ P.p = w.left := by
    rw [← cancel_epi f₁, reassoc_of% hσ, hτ]
    rfl
  refine ⟨homE w σ hσp, homE_projE _ _ _, ?_⟩
  have hq : q1 ≫ homE w σ hσp = τo := MorphismProperty.Over.Hom.ext hσ
  have hcov : Set.range q1.left = Set.univ := Set.range_eq_univ.2 f₁.surjective
  apply eq_of_single S.X₂ q1 hcov
  rw [← R.pt_comp, hq, h1]

include R in

theorem exists_g_eq_sub {s' : ToType (S.X₃.obj.obj (op U))} (R' : Real S e s' P) :
    ∃ σ : ToType (S.X₂.obj.obj (op U)), S.g.hom.app _ σ = s - s' := by
  let ψ := R.y - R'.y
  have hψ : ∀ m, S.X₂.obj.map (actE U P m).op ψ = ψ := fun m ↦ by
    simp only [ψ, map_sub, R.act_y, R'.act_y]
    abel
  have hcompat : ∀ (Y : X.Etale) (a b : Y ⟶ Eobj U P), a ≫ projE U P = b ≫ projE U P →
      S.X₂.obj.map a.op ψ = S.X₂.obj.map b.op ψ := by
    intro Y a b hab
    have hp' : a.left ≫ P.p = b.left ≫ P.p := congrArg (fun k ↦ k.left) hab
    let Q := toPt P
    refine eq_of_opens S.X₂ (Q.piece a.left b.left hp') (Q.exists_mem_piece _ _ hp') fun m ↦ ?_
    have hk : openHom (Q.piece a.left b.left hp' m) ≫ b =
        (openHom (Q.piece a.left b.left hp' m) ≫ a) ≫ actE U P m :=
      MorphismProperty.Over.Hom.ext (by
        rw [Category.assoc]
        exact Q.piece_spec a.left b.left hp' m)
    rw [map_map_apply, map_map_apply, hk, ← map_map_apply S.X₂ (actE U P m), hψ]
  obtain ⟨σ, hσ⟩ := exists_glue_single S.X₂ (projE U P) projE_surj ψ hcompat
  refine ⟨σ, eq_of_single S.X₃ (projE U P) projE_surj ?_⟩
  rw [← NatTrans.naturality_apply, hσ, map_sub, map_sub, R.g_y, R'.g_y]

/-- The base change map of torsor objects. -/
def pbE {V : X.Etale} (v : V ⟶ U) : Eobj V (P.pullback v.left) ⟶ Eobj U P :=
  MorphismProperty.Over.homMk (pullback.fst P.p v.left) (by
    change pullback.fst P.p v.left ≫ P.p ≫ U.hom = pullback.snd P.p v.left ≫ V.hom
    rw [pullback.condition_assoc, MorphismProperty.Over.w v]) trivial

lemma pbE_projE {V : X.Etale} (v : V ⟶ U) :
    pbE (P := P) v ≫ projE U P = projE V (P.pullback v.left) ≫ v :=
  MorphismProperty.Over.Hom.ext pullback.condition

lemma actE_pbE {V : X.Etale} (v : V ⟶ U) (m : M) :
    actE V (P.pullback v.left) m ≫ pbE v = pbE v ≫ actE U P m :=
  MorphismProperty.Over.Hom.ext (P.act_pullback_fst v.left m)

/-- The restriction of a realization along `V ⟶ U`. -/
def pullback {V : X.Etale} (v : V ⟶ U) : Real S e (S.X₃.obj.map v.op s) (P.pullback v.left) where
  y := R.pt (pbE v)
  g_y := by rw [R.g_pt, pbE_projE, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  act_y m := by
    rw [← R.pt_comp, actE_pbE, R.pt_comp, R.pt_actE, map_add, fcst_map]

end Real

variable (hS : S.ShortExact)

/-- The class `δ(s)` in `Ext¹(ℤ[U], LC(M))`. -/
def cls (e : S.X₁ ≅ LCM X M) {U : X.Etale} (s : ToType (S.X₃.obj.obj (op U))) :
    Ext (freeSheaf (smallEtaleSiteTopology X) U) (LCM X M) 1 :=
  (delta (smallEtaleSiteTopology X) hS s).comp (Ext.mk₀ e.hom) (add_zero 1)

lemma cls_sub (a b : ToType (S.X₃.obj.obj (op U))) :
    cls hS e (a - b) = cls hS e a - cls hS e b := by
  unfold cls
  rw [delta_sub, sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, ← sub_eq_add_neg]

lemma cls_hom {S₁ S₂ : ShortComplex (SmallEtaleAbelianSheaf X)} (hS₁ : S₁.ShortExact)
    (hS₂ : S₂.ShortExact) (e₁ : S₁.X₁ ≅ LCM X M) (e₂ : S₂.X₁ ≅ LCM X M) (φ : S₁ ⟶ S₂)
    (hφ : φ.τ₁ = e₁.hom ≫ e₂.inv) (s : ToType (S₁.X₃.obj.obj (op U))) :
    cls hS₂ e₂ (φ.τ₃.hom.app _ s) = cls hS₁ e₁ s := by
  unfold cls delta
  have h1 : (extFreeZeroEquiv (smallEtaleSiteTopology X) U S₂.X₃).symm (φ.τ₃.hom.app _ s) =
      ((extFreeZeroEquiv (smallEtaleSiteTopology X) U S₁.X₃).symm s).comp (Ext.mk₀ φ.τ₃)
        (add_zero 0) := by
    apply (extFreeZeroEquiv _ _ _).injective
    rw [extFreeZeroEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h2 : e₁.hom = φ.τ₁ ≫ e₂.hom := by rw [hφ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h1, Ext.comp_assoc_of_second_deg_zero, ← hS₁.extClass_naturality hS₂ φ, h2,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc_of_third_deg_zero]

lemma exists_hom {S₁ S₂ : ShortComplex (SmallEtaleAbelianSheaf X)} (hS₁ : S₁.ShortExact)
    [Injective S₂.X₂] (e₁ : S₁.X₁ ≅ LCM X M) (e₂ : S₂.X₁ ≅ LCM X M) :
    ∃ φ : S₁ ⟶ S₂, φ.τ₁ = e₁.hom ≫ e₂.inv := by
  have : Mono S₁.f := hS₁.mono_f
  let τ₁ := e₁.hom ≫ e₂.inv
  let τ₂ : S₁.X₂ ⟶ S₂.X₂ := Injective.factorThru (τ₁ ≫ S₂.f) S₁.f
  have h₁₂ : S₁.f ≫ τ₂ = τ₁ ≫ S₂.f := Injective.comp_factorThru _ _
  let τ₃ := CokernelCofork.IsColimit.desc' hS₁.gIsCokernel (τ₂ ≫ S₂.g)
    (by rw [reassoc_of% h₁₂, S₂.zero, comp_zero])
  exact ⟨{ τ₁ := τ₁, τ₂ := τ₂, τ₃ := τ₃.1, comm₁₂ := h₁₂.symm, comm₂₃ := τ₃.2.symm }, rfl⟩

variable {hS}

namespace Real

variable (R : Real S e s P)
include R

theorem transfer {S₂ : ShortComplex (SmallEtaleAbelianSheaf X)} (hS₂ : S₂.ShortExact)
    [Injective S₂.X₂] (e₂ : S₂.X₁ ≅ LCM X M) :
    ∃ s₂ : ToType (S₂.X₃.obj.obj (op U)), cls hS₂ e₂ s₂ = cls hS e s ∧
      Nonempty (Real S₂ e₂ s₂ P) := by
  obtain ⟨φ, hφ⟩ := exists_hom hS e e₂
  refine ⟨φ.τ₃.hom.app _ s, cls_hom hS hS₂ e e₂ φ hφ s, ⟨?_⟩⟩
  exact
    { y := φ.τ₂.hom.app _ R.y
      g_y := by
        rw [← sh_comp_apply, φ.comm₂₃, sh_comp_apply, R.g_y, NatTrans.naturality_apply]
      act_y := fun m ↦ by
        rw [← NatTrans.naturality_apply, R.act_y, map_add, fcst, fcst, ← sh_comp_apply S.f,
          ← φ.comm₁₂, sh_comp_apply, hφ, sh_comp_apply, iso_hom_inv_apply] }

end Real

end WeilConjectures.P1Proper.TorsorClass


