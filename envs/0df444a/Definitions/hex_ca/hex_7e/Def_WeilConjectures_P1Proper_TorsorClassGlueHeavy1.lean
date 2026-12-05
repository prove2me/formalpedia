-- Prove2me | Definitions.hex_ca.hex_7e.Def_WeilConjectures_P1Proper_TorsorClassGlueHeavy1
-- name    : WeilConjectures_P1Proper_TorsorClassGlueHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:29:37.616123+00:00
-- url     : https://prove2.me/theorems/ca7eb3d0-2f19-51f4-a7ee-1e6bf05c979e
-- title:
--   The glued finite étale torsor
-- statement:
--   Let $0\to S_1\to S_2\to S_3\to0$ be a short exact sequence of abelian sheaves on $X_{\text{ét}}$, $e:S_1\cong\underline M$ (the locally constant sheaf, Lean `LCM X M`), $U$ an object of $X_{\text{ét}}$, $s\in S_3(U)$ and $P$ a finite étale $M$-torsor over $U$. A realization of $P$ over $s$ (Lean `Real S e s P`) is a section $y\in S_2(E)$, $E=P\to U\to X$, mapping to $s|_E$ with $\mathrm{act}_m^*y=y+m$ for all $m\in M$. Choosing a torsor `PV V` with realization `RV V` on each affine open $V$, the file introduces the unique equivariant transition maps `trE` (cartesian over $V'\subseteq V$), the relative gluing data (`glueFunctor`, `glueNat`, `glueData`), the glued scheme `EG` $\to X$ (`pG`, finite, étale, surjective) with the maps `ιG`, the glued action (`actNat`, `actG`), the torsor `gluePt`/`glueTorsor`, and the maps `jV` from the local torsors.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.P1Proper.TorsorClass.exists_real_of_isAffine` (imported as a statement).
-- source:
--   Stacks Project, chapter Constructions of Schemes (chapter PDF compiled 2026-07-14), Lemma 2.1 (tag 01LH), relative glueing, p. 2. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_6d.hex_32.Thm_WeilConjectures_P1Proper_TorsorClass_exists_real_of_isAffine
import Definitions.hex_5d.hex_65.Def_WeilConjectures_P1Proper_TorsorClassGlue

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The glued finite étale torsor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}}

section Pieces

variable [Finite M] {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)
  [Injective S.X₂] (e : S.X₁ ≅ LCM X M) (s : ToType (S.X₃.obj.obj (op (topEtale X))))

include hS in
lemma exists_PR (V : X.affineOpens) :
    ∃ P : FEtTorsor (UV V).left M, Nonempty (Real S e (sV s V) P) :=
  WeilConjectures.P1Proper.TorsorClass.exists_real_of_isAffine (UV V) hS e (sV s V)

/-- The chosen torsor over an affine open. -/
def PV (V : X.affineOpens) : FEtTorsor (UV V).left M := (exists_PR hS e s V).choose

/-- The chosen realization over an affine open. -/
def RV (V : X.affineOpens) : Real S e (sV s V) (PV hS e s V) :=
  (exists_PR hS e s V).choose_spec.some

lemma exists_trE {V' V : X.affineOpens} (h : V' ≤ V) :
    ∃ t : Eobj (UV V') (PV hS e s V') ⟶ Eobj (UV V) (PV hS e s V),
      t ≫ projE _ _ = projE _ _ ≫ ιo h ∧ (RV hS e s V).pt t = (RV hS e s V').y :=
  (RV hS e s V).exists_pt hS (projE _ _ ≫ ιo h) (RV hS e s V').y (by
    rw [(RV hS e s V').g_y, ← sV_map h, map_map_apply])

/-- The transition map between the torsors over `V' ⊆ V`. -/
def trE {V' V : X.affineOpens} (h : V' ≤ V) :
    Eobj (UV V') (PV hS e s V') ⟶ Eobj (UV V) (PV hS e s V) :=
  (exists_trE hS e s h).choose

lemma trE_projE {V' V : X.affineOpens} (h : V' ≤ V) :
    trE hS e s h ≫ projE _ _ = projE _ _ ≫ ιo h := (exists_trE hS e s h).choose_spec.1

lemma trE_pt {V' V : X.affineOpens} (h : V' ≤ V) :
    (RV hS e s V).pt (trE hS e s h) = (RV hS e s V').y := (exists_trE hS e s h).choose_spec.2

lemma trE_unique {V' V : X.affineOpens} (h : V' ≤ V)
    (t : Eobj (UV V') (PV hS e s V') ⟶ Eobj (UV V) (PV hS e s V))
    (ht : t ≫ projE _ _ = projE _ _ ≫ ιo h) (ht' : (RV hS e s V).pt t = (RV hS e s V').y) :
    t = trE hS e s h :=
  (RV hS e s V).eq_of_pt hS t _ (by rw [ht, trE_projE]) (by rw [ht', trE_pt])

lemma trE_refl (V : X.affineOpens) : trE hS e s (le_refl V) = 𝟙 _ :=
  (trE_unique hS e s (le_refl V) (𝟙 _) (by rw [ιo_refl, Category.id_comp, Category.comp_id])
    (by rw [Real.pt, op_id, CategoryTheory.Functor.map_id]; rfl)).symm

lemma trE_trans {V'' V' V : X.affineOpens} (h₁ : V'' ≤ V') (h₂ : V' ≤ V) :
    trE hS e s (h₁.trans h₂) = trE hS e s h₁ ≫ trE hS e s h₂ :=
  (trE_unique hS e s (h₁.trans h₂) _
    (by rw [Category.assoc, trE_projE, ← Category.assoc, trE_projE, Category.assoc, ← ιo_trans])
    (by rw [Real.pt_comp, trE_pt, ← trE_pt hS e s h₁])).symm

lemma trE_act {V' V : X.affineOpens} (h : V' ≤ V) (m : M) :
    trE hS e s h ≫ actE _ _ m = actE _ _ m ≫ trE hS e s h := by
  apply (RV hS e s V).eq_of_pt hS
  · rw [Category.assoc, actE_projE, Category.assoc, trE_projE, actE_projE_assoc]
  · rw [Real.pt_act, Real.pt_comp, trE_pt, (RV hS e s V').act_y]

lemma isPullback_trE {V' V : X.affineOpens} (h : V' ≤ V) :
    IsPullback (trE hS e s h).left (PV hS e s V').p (PV hS e s V).p (X.homOfLE (hle h)) := by
  let P' := (PV hS e s V).pullback (ιo h).left
  let R' : Real S e (sV s V') P' := ((RV hS e s V).pullback (ιo h)).ofEq (sV_map h)
  obtain ⟨α, hα, hα'⟩ := R'.exists_pt hS (projE (UV V') (PV hS e s V')) (RV hS e s V').y
    (RV hS e s V').g_y
  obtain ⟨β, hβ, hβ'⟩ := (RV hS e s V').exists_pt hS (projE (UV V') P') R'.y R'.g_y
  have hαβ : α ≫ β = 𝟙 _ := (RV hS e s V').eq_of_pt hS _ _
    (by rw [Category.assoc, hβ, hα, Category.id_comp])
    (by
      rw [Real.pt_comp, hβ']
      change R'.pt α = _
      rw [hα', Real.pt, op_id, CategoryTheory.Functor.map_id]
      rfl)
  have hβα : β ≫ α = 𝟙 _ := R'.eq_of_pt hS _ _
    (by rw [Category.assoc, hα, hβ, Category.id_comp])
    (by
      rw [Real.pt_comp, hα']
      change (RV hS e s V').pt β = _
      rw [hβ', Real.pt, op_id, CategoryTheory.Functor.map_id]
      rfl)
  have htr : trE hS e s h = α ≫ Real.pbE (P := PV hS e s V) (ιo h) := by
    refine (trE_unique hS e s h _ ?_ ?_).symm
    · rw [Category.assoc, Real.pbE_projE, ← Category.assoc, hα]
    · rw [Real.pt_comp, ← hα']
      rfl
  let i : (PV hS e s V').E ≅ pullback (PV hS e s V).p (X.homOfLE (hle h)) :=
    { hom := α.left
      inv := β.left
      hom_inv_id := congrArg (fun k ↦ k.left) hαβ
      inv_hom_id := congrArg (fun k ↦ k.left) hβα }
  refine IsPullback.of_iso_pullback ⟨?_⟩ i ?_ ?_
  · have := congrArg (fun k ↦ k.left) (trE_projE hS e s h)
    exact this
  · rw [htr]
    rfl
  · exact congrArg (fun k ↦ k.left) hα

/-- The diagram of local torsors. -/
def glueFunctor : X.directedAffineCover.I₀ ⥤ Scheme.{u} where
  obj V := (PV hS e s V).E
  map f := (trE hS e s (leOfHom f)).left
  map_id V := by
    change (trE hS e s (le_refl V)).left = 𝟙 _
    rw [trE_refl]
    rfl
  map_comp f g := by
    change (trE hS e s ((leOfHom f).trans (leOfHom g))).left = _
    rw [trE_trans]
    rfl

/-- The natural map from the diagram of torsors to the diagram of affine opens. -/
def glueNat : glueFunctor hS e s ⟶ X.directedAffineCover.functorOfLocallyDirected where
  app V := (PV hS e s V).p
  naturality V' V f := by
    change (trE hS e s (leOfHom f)).left ≫ (PV hS e s V).p =
      (PV hS e s V').p ≫ X.homOfLE (hle (leOfHom f))
    exact congrArg (fun k ↦ k.left) (trE_projE hS e s (leOfHom f))

/-- The relative gluing data of the local torsors. -/
def glueData : X.directedAffineCover.RelativeGluingData where
  functor := glueFunctor hS e s
  natTrans := glueNat hS e s
  equifibered _ _ f := isPullback_trE hS e s (leOfHom f)

/-- The glued scheme. -/
abbrev EG : Scheme.{u} := (glueData hS e s).glued

/-- The glued morphism to `X`. -/
abbrev pG : EG hS e s ⟶ X := (glueData hS e s).toBase

/-- The inclusion of a local torsor into the glued scheme. -/
abbrev ιG (V : X.affineOpens) : (PV hS e s V).E ⟶ EG hS e s :=
  colimit.ι (glueData hS e s).functor V

lemma ιG_pG (V : X.affineOpens) : ιG hS e s V ≫ pG hS e s = (PV hS e s V).p ≫ V.1.ι :=
  (glueData hS e s).ι_toBase V

lemma trE_ιG {V' V : X.affineOpens} (h : V' ≤ V) :
    (trE hS e s h).left ≫ ιG hS e s V = ιG hS e s V' :=
  colimit.w (glueData hS e s).functor (homOfLE h)

lemma isPullback_ιG (V : X.affineOpens) :
    IsPullback (ιG hS e s V) (PV hS e s V).p (pG hS e s) V.1.ι :=
  ((glueData hS e s).isPullback_natTrans_ι_toBase V).flip

lemma mem_range_ιG (V : X.affineOpens) (z : EG hS e s) (hz : (pG hS e s).base z ∈ V.1) :
    z ∈ Set.range (ιG hS e s V).base := by
  have := (glueData hS e s).preimage_toBase_eq_range_ι V
  change z ∈ Set.range (colimit.ι (glueData hS e s).functor V).base
  rw [← this]
  change (pG hS e s).base z ∈ Set.range V.1.ι.base
  rw [Scheme.Opens.range_ι]
  exact hz

lemma exists_mem_range_ιG (z : EG hS e s) : ∃ V, z ∈ Set.range (ιG hS e s V).base := by
  obtain ⟨V, hV⟩ := exists_affine_mem ((pG hS e s).base z)
  exact ⟨V, mem_range_ιG hS e s V z hV⟩

/-- The action of `m` on the diagram of torsors. -/
def actNat (m : M) : glueFunctor hS e s ⟶ glueFunctor hS e s where
  app V := (PV hS e s V).act m
  naturality V' V f := by
    change (trE hS e s (leOfHom f)).left ≫ (PV hS e s V).act m =
      (PV hS e s V').act m ≫ (trE hS e s (leOfHom f)).left
    exact congrArg (fun k ↦ k.left) (trE_act hS e s (leOfHom f) m)

/-- The glued action of `m`. -/
def actG (m : M) : EG hS e s ⟶ EG hS e s :=
  colimMap (F := (glueData hS e s).functor) (G := (glueData hS e s).functor) (actNat hS e s m)

@[reassoc]
lemma ιG_actG (V : X.affineOpens) (m : M) :
    ιG hS e s V ≫ actG hS e s m = (PV hS e s V).act m ≫ ιG hS e s V :=
  ι_colimMap _ _

/-- The glued morphism is finite. Registered as an instance. -/
instance isFinite_pG : IsFinite (pG hS e s) := by
  refine IsZariskiLocalAtTarget.of_openCover X.directedAffineCover fun V ↦ ?_
  have h := isPullback_ιG hS e s V
  have e1 : X.directedAffineCover.pullbackHom (pG hS e s) V =
      h.isoPullback.inv ≫ (PV hS e s V).p := by
    rw [Iso.eq_inv_comp]
    exact IsPullback.isoPullback_hom_snd h
  rw [e1]
  infer_instance

/-- The glued morphism is étale. Registered as an instance. -/
instance etale_pG : AlgebraicGeometry.Etale (pG hS e s) := by
  refine IsZariskiLocalAtTarget.of_openCover X.directedAffineCover fun V ↦ ?_
  have h := isPullback_ιG hS e s V
  have e1 : X.directedAffineCover.pullbackHom (pG hS e s) V =
      h.isoPullback.inv ≫ (PV hS e s V).p := by
    rw [Iso.eq_inv_comp]
    exact IsPullback.isoPullback_hom_snd h
  rw [e1]
  infer_instance

lemma surj_pG : Function.Surjective (pG hS e s).base := by
  intro x
  obtain ⟨V, hV⟩ := exists_affine_mem x
  obtain ⟨z, hz⟩ := (PV hS e s V).surj ⟨x, hV⟩
  refine ⟨(ιG hS e s V).base z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ιG_pG, Scheme.Hom.comp_apply, hz]
  rfl

lemma exists_lift_pt {Y : Scheme.{u}} {y : Y} (x : Spec (Y.residueField y) ⟶ EG hS e s)
    (V : X.affineOpens) (hV : x.base (IsLocalRing.closedPoint _) ∈ Set.range (ιG hS e s V).base) :
    ∃ x' : Spec (Y.residueField y) ⟶ (PV hS e s V).E, x' ≫ ιG hS e s V = x := by
  have hr : Set.range x.base ⊆ Set.range (ιG hS e s V).base := by
    rintro _ ⟨t, rfl⟩
    have : t = IsLocalRing.closedPoint _ := Subsingleton.elim _ _
    subst this
    exact hV
  exact ⟨IsOpenImmersion.lift _ x hr, IsOpenImmersion.lift_fac _ _ _⟩

/-- The pointwise torsor structure on the glued scheme. -/
def gluePt : PtTorsor X M where
  E := EG hS e s
  p := pG hS e s
  isFinite_p := inferInstance
  etale_p := inferInstance
  act := actG hS e s
  act_p m := by
    refine colimit.hom_ext fun V ↦ ?_
    change ιG hS e s V ≫ actG hS e s m ≫ pG hS e s = ιG hS e s V ≫ pG hS e s
    rw [ιG_actG_assoc, ιG_pG, (PV hS e s V).act_p_assoc]
  act_zero := by
    refine colimit.hom_ext fun V ↦ ?_
    change ιG hS e s V ≫ actG hS e s 0 = ιG hS e s V ≫ 𝟙 _
    rw [ιG_actG, (PV hS e s V).act_zero, Category.id_comp, Category.comp_id]
  act_add m n := by
    refine colimit.hom_ext fun V ↦ ?_
    change ιG hS e s V ≫ actG hS e s (m + n) = ιG hS e s V ≫ actG hS e s m ≫ actG hS e s n
    rw [ιG_actG, ιG_actG_assoc, ιG_actG, (PV hS e s V).act_add, Category.assoc]
  free_pt Y y x m hx := by
    obtain ⟨V, hV⟩ := exists_mem_range_ιG hS e s (x.base (IsLocalRing.closedPoint _))
    obtain ⟨x', rfl⟩ := exists_lift_pt hS e s x V hV
    refine (PV hS e s V).free _ inferInstance x' m ?_
    rw [← cancel_mono (ιG hS e s V), Category.assoc, ← ιG_actG, ← Category.assoc, hx]
  trans_pt Y y x x' hxx' := by
    obtain ⟨V, hV⟩ := exists_mem_range_ιG hS e s (x.base (IsLocalRing.closedPoint _))
    have hV' : x'.base (IsLocalRing.closedPoint _) ∈ Set.range (ιG hS e s V).base := by
      apply mem_range_ιG
      obtain ⟨z, hz⟩ := hV
      have h1 : (pG hS e s).base (x'.base (IsLocalRing.closedPoint _)) =
          (pG hS e s).base (x.base (IsLocalRing.closedPoint _)) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hxx']
      rw [h1, ← hz, ← Scheme.Hom.comp_apply, ιG_pG, Scheme.Hom.comp_apply]
      exact ((PV hS e s V).p.base z).2
    obtain ⟨w, rfl⟩ := exists_lift_pt hS e s x V hV
    obtain ⟨w', rfl⟩ := exists_lift_pt hS e s x' V hV'
    have hw : w ≫ (PV hS e s V).p = w' ≫ (PV hS e s V).p := by
      rw [← cancel_mono V.1.ι, Category.assoc, Category.assoc, ← ιG_pG]
      simpa only [Category.assoc] using hxx'
    obtain ⟨m, hm⟩ := (PV hS e s V).trans _ inferInstance w w' hw
    refine ⟨m, ?_⟩
    rw [hm, Category.assoc, Category.assoc, ιG_actG]

/-- The glued finite étale torsor. -/
def glueTorsor : FEtTorsor X M := (gluePt hS e s).toFEt (surj_pG hS e s)

/-- The map from a local torsor to the glued torsor in the small étale site. -/
def jV (V : X.affineOpens) : Eobj (UV V) (PV hS e s V) ⟶ Eobj (topEtale X) (glueTorsor hS e s) :=
  MorphismProperty.Over.homMk (ιG hS e s V) (by
    change ιG hS e s V ≫ pG hS e s ≫ 𝟙 X = (PV hS e s V).p ≫ V.1.ι ≫ 𝟙 X
    rw [Category.comp_id, Category.comp_id, ιG_pG]) trivial

lemma jV_cov : ⋃ V, Set.range (jV hS e s V).left = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨V, hV⟩ := exists_mem_range_ιG hS e s z
  exact Set.mem_iUnion.2 ⟨V, hV⟩

lemma jV_act (V : X.affineOpens) (m : M) :
    jV hS e s V ≫ actE _ _ m = actE _ _ m ≫ jV hS e s V :=
  MorphismProperty.Over.Hom.ext (ιG_actG hS e s V m)

end Pieces

end WeilConjectures.P1Proper.TorsorClass


