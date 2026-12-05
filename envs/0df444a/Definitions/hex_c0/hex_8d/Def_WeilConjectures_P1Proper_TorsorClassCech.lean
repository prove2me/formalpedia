-- Prove2me | Definitions.hex_c0.hex_8d.Def_WeilConjectures_P1Proper_TorsorClassCech
-- name    : WeilConjectures_P1Proper_TorsorClassCech
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:22:08.745163+00:00
-- url     : https://prove2.me/theorems/c08dce60-1067-5b83-9083-0df694a52fc9
-- title:
--   Every finite étale torsor has a realization
-- statement:
--   Let $0\to S_1\to S_2\to S_3\to0$ be a short exact sequence of abelian sheaves on $X_{\text{ét}}$, $e:S_1\cong\underline M$ (the locally constant sheaf, Lean `LCM X M`), $U$ an object of $X_{\text{ét}}$, $s\in S_3(U)$ and $P$ a finite étale $M$-torsor over $U$. A realization of $P$ over $s$ (Lean `Real S e s P`) is a section $y\in S_2(E)$, $E=P\to U\to X$, mapping to $s|_E$ with $\mathrm{act}_m^*y=y+m$ for all $m\in M$. For a finite étale $M$-torsor $P$ over $U$ and the sequence $0\to\underline M\to I\to Q\to0$ with $I$ injective, there are $s\in Q(U)$ and a realization of $P$ over $s$. The file introduces the covering `famE` $\{E\to U\}$, the Čech 1-cocycle of differences `cD`/`cocyc`, the indices `σ₀`, `σ₁`, `εE` and `pairN` (maps into the Čech nerve).
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ) and its proof, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_99.hex_cc.Def_WeilConjectures_Etale_CechInjectiveAcyclic
import Definitions.hex_12.hex_cf.Def_WeilConjectures_P1Proper_TorsorClassReal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Every finite étale torsor has a realization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU WeilConjectures.Etale.Cech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}} (U : X.Etale) (P : FEtTorsor U.left M)

/-- The one-member covering `{E → U}`. -/
abbrev famE : Family.{u + 1} U := ⟨PUnit, fun _ ↦ Eobj U P, fun _ ↦ projE U P⟩

variable {U P}

lemma proj_left_p {n : ℕ} (σ : Fin (n + 1) → (famE U P).ι) (j k : Fin (n + 1)) :
    (proj (famE U P) σ j).left ≫ P.p = (proj (famE U P) σ k).left ≫ P.p := by
  have hj := congrArg (fun f ↦ f.left) (WidePullback.π_arrow (arr (famE U P) σ) j)
  have hk := congrArg (fun f ↦ f.left) (WidePullback.π_arrow (arr (famE U P) σ) k)
  exact hj.trans hk.symm

/-- The difference of two points of the torsor over the same point. -/
def cD {n : ℕ} (σ : Fin (n + 1) → (famE U P).ι) (j k : Fin (n + 1)) :
    ToType ((LCM X M).obj.obj (op (nerve (famE U P) σ))) :=
  (toPt P).diffFun (proj (famE U P) σ j).left (proj (famE U P) σ k).left (proj_left_p σ j k)

lemma diffFun_congr {W : Scheme.{u}} {a a' b b' : W ⟶ P.E} (ha : a = a') (hb : b = b')
    (h : a ≫ P.p = b ≫ P.p) (h' : a' ≫ P.p = b' ≫ P.p) :
    (toPt P).diffFun a b h = (toPt P).diffFun a' b' h' := by
  subst ha hb
  rfl

lemma diffFun_comp_apply {W W' : Scheme.{u}} (g : W' ⟶ W) (a b : W ⟶ P.E)
    (h : a ≫ P.p = b ≫ P.p) (h' : (g ≫ a) ≫ P.p = (g ≫ b) ≫ P.p) (z : W') :
    (toPt P).diffFun (g ≫ a) (g ≫ b) h' z = (toPt P).diffFun a b h (g.base z) := by
  have := congrArg (fun f : LocallyConstant W' M ↦ f z) ((toPt P).diffFun_comp a b h g)
  simpa only [LocallyConstant.coe_comap_apply] using this

lemma map_cD {m n : ℕ} (σ : Fin (n + 1) → (famE U P).ι) (τ : Fin (m + 1) → Fin (n + 1))
    (j k : Fin (m + 1)) :
    (LCM X M).obj.map (nerveMap (famE U P) σ τ).op (cD (σ ∘ τ) j k) = cD σ (τ j) (τ k) := by
  refine LocallyConstant.ext fun z ↦ ?_
  show lcv (cD (σ ∘ τ) j k) ((nerveMap (famE U P) σ τ).left.base z) = lcv (cD σ (τ j) (τ k)) z
  have hp : ((nerveMap (famE U P) σ τ).left ≫ (proj (famE U P) (σ ∘ τ) j).left) ≫ P.p =
      ((nerveMap (famE U P) σ τ).left ≫ (proj (famE U P) (σ ∘ τ) k).left) ≫ P.p := by
    rw [Category.assoc, Category.assoc, proj_left_p (σ ∘ τ) j k]
  have h1 := diffFun_comp_apply _ _ _ (proj_left_p _ j k) hp z
  have h2 := diffFun_congr (P := P)
    (a := (nerveMap (famE U P) σ τ).left ≫ (proj (famE U P) (σ ∘ τ) j).left)
    (b := (nerveMap (famE U P) σ τ).left ≫ (proj (famE U P) (σ ∘ τ) k).left)
    (congrArg (fun f ↦ f.left) (nerveMap_proj _ σ τ j))
    (congrArg (fun f ↦ f.left) (nerveMap_proj _ σ τ k)) hp (proj_left_p σ (τ j) (τ k))
  exact h1.symm.trans (congrArg (fun f : LocallyConstant _ M ↦ f z) h2)

/-- The Čech 1-cochain of differences. -/
def cocyc : Cochain (famE U P) (LCM X M).obj 1 := fun σ ↦ cD σ 0 1

lemma dC_cocyc : dC (famE U P) (LCM X M).obj 1 cocyc = 0 := by
  funext σ
  rw [dC_apply, Fin.sum_univ_three]
  simp only [cocyc]
  rw [map_cD σ (Fin.succAbove 0) 0 1, map_cD σ (Fin.succAbove 1) 0 1,
    map_cD σ (Fin.succAbove 2) 0 1]
  have h01 : Fin.succAbove (0 : Fin 3) 0 = 1 := by decide
  have h01' : Fin.succAbove (0 : Fin 3) 1 = 2 := by decide
  have h02 : Fin.succAbove (1 : Fin 3) 0 = 0 := by decide
  have h02' : Fin.succAbove (1 : Fin 3) 1 = 2 := by decide
  have h12 : Fin.succAbove (2 : Fin 3) 0 = 0 := by decide
  have h12' : Fin.succAbove (2 : Fin 3) 1 = 1 := by decide
  rw [h01, h01', h02, h02', h12, h12']
  have hadd : cD σ 0 2 = cD σ 0 1 + cD σ 1 2 := PtTorsor.diffFun_add _ _ _ _ _ _
  rw [hadd]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    even_two, Even.neg_pow, one_pow]
  change _ = (0 : ToType ((LCM X M).obj.obj (op (nerve (famE U P) σ))))
  abel

/-- The index of the zeroth nerve term. -/
abbrev σ₀ : Fin 1 → (famE U P).ι := fun _ ↦ PUnit.unit

/-- The index of the first nerve term. -/
abbrev σ₁ : Fin 2 → (famE U P).ι := fun _ ↦ PUnit.unit

/-- The map from `E` to the zeroth nerve term. -/
def εE : Eobj U P ⟶ nerve (famE U P) (σ₀ (U := U) (P := P)) :=
  WidePullback.lift (projE U P) (fun _ ↦ 𝟙 _) (fun _ ↦ Category.id_comp _)

lemma εE_proj (k : Fin 1) : εE ≫ proj (famE U P) σ₀ k = 𝟙 _ := WidePullback.lift_π _ _ _ _ k

lemma εE_base : εE ≫ base (famE U P) (σ₀ (U := U) (P := P)) = projE U P :=
  WidePullback.lift_base _ _ _ _

/-- The map to the first nerve term given by two points over `U`. -/
def pairN {W : X.Etale} (a b : W ⟶ Eobj U P) (h : a ≫ projE U P = b ≫ projE U P) :
    W ⟶ nerve (famE U P) (σ₁ (U := U) (P := P)) :=
  WidePullback.lift (a ≫ projE U P) ![a, b] (fun k ↦ by
    induction k using Fin.cases with
    | zero => rfl
    | succ k =>
      have : k = 0 := Fin.fin_one_eq_zero k
      subst this
      exact h.symm)

lemma pairN_proj0 {W : X.Etale} (a b : W ⟶ Eobj U P) (h : a ≫ projE U P = b ≫ projE U P) :
    pairN a b h ≫ proj (famE U P) σ₁ 0 = a :=
  WidePullback.lift_π _ _ _ _ 0

lemma pairN_proj1 {W : X.Etale} (a b : W ⟶ Eobj U P) (h : a ≫ projE U P = b ≫ projE U P) :
    pairN a b h ≫ proj (famE U P) σ₁ 1 = b :=
  WidePullback.lift_π _ _ _ _ 1

lemma pairN_base {W : X.Etale} (a b : W ⟶ Eobj U P) (h : a ≫ projE U P = b ≫ projE U P) :
    pairN a b h ≫ base (famE U P) σ₁ = a ≫ projE U P :=
  WidePullback.lift_base _ _ _ _

lemma pairN_nerveMap0 {W : X.Etale} (a b : W ⟶ Eobj U P) (h : a ≫ projE U P = b ≫ projE U P) :
    pairN a b h ≫ nerveMap (famE U P) σ₁ (Fin.succAbove 0) = b ≫ εE := by
  apply WidePullback.hom_ext
  · intro k
    have hk : k = 0 := Fin.fin_one_eq_zero k
    subst hk
    have h1 := nerveMap_proj (famE U P) σ₁ (Fin.succAbove 0) 0
    have h0 : Fin.succAbove (0 : Fin 2) 0 = 1 := by decide
    rw [h0] at h1
    rw [Category.assoc]
    erw [h1, pairN_proj1, Category.assoc, εE_proj, Category.comp_id]
  · rw [Category.assoc]
    erw [nerveMap_base, pairN_base, Category.assoc, εE_base]
    exact h

lemma pairN_nerveMap1 {W : X.Etale} (a b : W ⟶ Eobj U P) (h : a ≫ projE U P = b ≫ projE U P) :
    pairN a b h ≫ nerveMap (famE U P) σ₁ (Fin.succAbove 1) = a ≫ εE := by
  apply WidePullback.hom_ext
  · intro k
    have hk : k = 0 := Fin.fin_one_eq_zero k
    subst hk
    have h1 := nerveMap_proj (famE U P) σ₁ (Fin.succAbove 1) 0
    have h0 : Fin.succAbove (1 : Fin 2) 0 = 0 := by decide
    rw [h0] at h1
    rw [Category.assoc]
    erw [h1, pairN_proj0, Category.assoc, εE_proj, Category.comp_id]
  · rw [Category.assoc]
    erw [nerveMap_base, pairN_base, Category.assoc, εE_base]

lemma cD_pairN {W : X.Etale} (a b : W ⟶ Eobj U P) (h : a ≫ projE U P = b ≫ projE U P) :
    (LCM X M).obj.map (pairN a b h).op (cD σ₁ 0 1) =
      ((toPt P).diffFun a.left b.left (congrArg (fun k ↦ k.left) h) :
        LocallyConstant W.left M) := by
  refine LocallyConstant.ext fun z ↦ ?_
  show lcv (cD σ₁ 0 1) ((pairN a b h).left.base z) = _
  have hp : ((pairN a b h).left ≫ (proj (famE U P) σ₁ 0).left) ≫ P.p =
      ((pairN a b h).left ≫ (proj (famE U P) σ₁ 1).left) ≫ P.p := by
    rw [Category.assoc, Category.assoc, proj_left_p σ₁ 0 1]
  have h1 := diffFun_comp_apply _ _ _ (proj_left_p _ 0 1) hp z
  have h2 := diffFun_congr (P := P)
    (a := (pairN a b h).left ≫ (proj (famE U P) σ₁ 0).left)
    (b := (pairN a b h).left ≫ (proj (famE U P) σ₁ 1).left)
    (congrArg (fun f ↦ f.left) (pairN_proj0 a b h))
    (congrArg (fun f ↦ f.left) (pairN_proj1 a b h)) hp (congrArg (fun k ↦ k.left) h)
  exact h1.symm.trans (congrArg (fun f : LocallyConstant _ M ↦ f z) h2)

theorem exists_real :
    ∃ s : ToType ((torsorSeq (smallEtaleSiteTopology X) (LCM X M)).X₃.obj.obj (op U)),
      Nonempty (Real (torsorSeq (smallEtaleSiteTopology X) (LCM X M)) (Iso.refl _) s P) := by
  let J := smallEtaleSiteTopology X
  let I := torsorSeq J (LCM X M)
  have hI : I.ShortExact := torsorSeq_shortExact J _
  let c' := mapCochain (famE U P) I.f.hom 1 cocyc
  have hc' : dC (famE U P) I.X₂.obj 1 c' = 0 := by
    rw [dC_mapCochain, dC_cocyc, map_zero]
  obtain ⟨b, hb⟩ := cechAcyclic_of_injective (famE U P) I.X₂ 0 c' hc'
  let y : ToType (I.X₂.obj.obj (op (Eobj U P))) := I.X₂.obj.map εE.op (b σ₀)

  have key : ∀ {W : X.Etale} (a a' : W ⟶ Eobj U P) (h : a ≫ projE U P = a' ≫ projE U P),
      I.X₂.obj.map a'.op y - I.X₂.obj.map a.op y =
        I.f.hom.app _ ((toPt P).diffFun a.left a'.left (congrArg (fun k ↦ k.left) h) :
          LocallyConstant W.left M) := by
    intro W a a' h
    have h1 := congrArg (fun z ↦ I.X₂.obj.map (pairN a a' h).op (z σ₁)) hb
    simp only at h1
    rw [dC_apply, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, map_map_apply, map_map_apply,
      pairN_nerveMap0, pairN_nerveMap1, ← map_map_apply, ← map_map_apply] at h1
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul] at h1
    rw [← sub_eq_add_neg] at h1
    refine h1.trans ?_
    change I.X₂.obj.map (pairN a a' h).op (I.f.hom.app _ (cD σ₁ 0 1)) = _
    rw [← NatTrans.naturality_apply, cD_pairN]
  have hglue := exists_glue_single I.X₃ (projE U P) projE_surj (I.g.hom.app _ y) (by
    intro Y a a' haa'
    have h0 : I.g.hom.app _ (I.X₂.obj.map a'.op y - I.X₂.obj.map a.op y) = 0 := by
      rw [key a a' haa', ← sh_comp_apply, I.zero]
      rfl
    rw [map_sub, sub_eq_zero] at h0
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact h0.symm)
  obtain ⟨s, hs⟩ := hglue
  refine ⟨s, ⟨{ y := y, g_y := hs.symm, act_y := fun m ↦ ?_ }⟩⟩
  have hk := key (𝟙 _) (actE U P m) (by simp)
  rw [op_id, CategoryTheory.Functor.map_id, sub_eq_iff_eq_add] at hk
  have hd : ((toPt P).diffFun (𝟙 P.E) (P.act m)
      (by rw [Category.id_comp]; exact (P.act_p m).symm) :
        LocallyConstant P.E M) = LocallyConstant.const _ m :=
    (diffFun_congr rfl (Category.id_comp _).symm _ _).trans ((toPt P).diffFun_act (𝟙 P.E) m)
  refine hk.trans ?_
  rw [add_comm]
  congr 1
  exact congrArg (I.f.hom.app _) hd

end WeilConjectures.P1Proper.TorsorClass


