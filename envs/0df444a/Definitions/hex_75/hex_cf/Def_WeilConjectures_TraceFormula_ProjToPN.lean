-- Prove2me | Definitions.hex_75.hex_cf.Def_WeilConjectures_TraceFormula_ProjToPN
-- name    : WeilConjectures_TraceFormula_ProjToPN
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:11:39.259219+00:00
-- url     : https://prove2.me/theorems/75cff464-35c3-5d06-afb8-a40173b3ce9f
-- title:
--   Morphisms to projective space given by coordinates
-- statement:
--   - `resT`: restriction of sections; `Describes a V c`: on $V$, the morphism $a$ to $\mathbb P^M_R$ has coordinates $c$ (preimages of standard charts are the non-vanishing loci of the $c_k$, ratios are $c_j/c_k$).
--   - `OT T`: the structure sheaf as a module; `toPN f c`: the morphism given by global sections $c$ without common zero.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9d.hex_3c.Def_WeilConjectures_TraceFormula_ProjToPNBasic
import Theorems.hex_e1.hex_f5.Thm_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_of_iSup_eq_top

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Morphisms to projective space given by coordinates -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization Opposite

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Restriction of sections of `T` from `V` to `U`. -/
abbrev resT {T : Scheme.{0}} {U V : T.Opens} (h : U ≤ V) : Γ(T, V) ⟶ Γ(T, U) :=
  T.presheaf.map (homOfLE h).op

lemma resT_resT {T : Scheme.{0}} {U V W : T.Opens} (h : U ≤ V) (h' : V ≤ W) (s : Γ(T, W)) :
    resT h (resT h' s) = resT (h.trans h') s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma resT_self {T : Scheme.{0}} {U : T.Opens} (h : U ≤ U) (s : Γ(T, U)) : resT h s = s := by
  change T.presheaf.map (𝟙 _) s = s
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma isUnit_resT_basicOpen {T : Scheme.{0}} {V U : T.Opens} (s : Γ(T, V))
    (h : U ≤ T.basicOpen s) : IsUnit (resT (h.trans (T.basicOpen_le s)) s) := by
  have h1 : IsUnit (resT (T.basicOpen_le s) s) := T.toRingedSpace.isUnit_res_basicOpen s
  have h2 := h1.map (resT h).hom
  exact (resT_resT h (T.basicOpen_le s) s) ▸ h2

lemma basicOpen_resT {T : Scheme.{0}} {U V : T.Opens} (h : U ≤ V) (s : Γ(T, V)) :
    T.basicOpen (resT h s) = U ⊓ T.basicOpen s :=
  Scheme.basicOpen_res _ _ _

lemma appLE_resT {X Y : Scheme.{0}} (a : X ⟶ Y) {U : Y.Opens} {V W : X.Opens} (e : V ≤ a ⁻¹ᵁ U)
    (h : W ≤ V) (s : Γ(Y, U)) : resT h (a.appLE U V e s) = a.appLE U W (h.trans e) s := by
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]

lemma appLE_resT' {X Y : Scheme.{0}} (a : X ⟶ Y) {U U' : Y.Opens} {W : X.Opens}
    (e : W ≤ a ⁻¹ᵁ U) (h : U ≤ U') (s : Γ(Y, U')) :
    a.appLE U W e (resT h s) = a.appLE U' W (e.trans (a.preimage_mono h)) s := by
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]

lemma appLE_eq_resT_app {X Y : Scheme.{0}} (a : X ⟶ Y) {U : Y.Opens} {W : X.Opens}
    (e : W ≤ a ⁻¹ᵁ U) (s : Γ(Y, U)) : a.appLE U W e s = resT e (a.app U s) := rfl

lemma appLE_appLE {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens}
    {W : X.Opens} (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (s : Γ(Z, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ s) =
      (f ≫ g).appLE U W (e₂.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE e₁)).le) s := by
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]

variable {R : Type} [CommRing R] {M : ℕ} {T : Scheme.{0}}

/-- On `V`, the morphism `a` to projective space is given by the coordinates `c`. -/
structure Describes (a : T ⟶ PS R M) (V : T.Opens) (c : Fin (M + 1) → Γ(T, V)) : Prop where
  preimage : ∀ k, a ⁻¹ᵁ DX R M k ⊓ V = T.basicOpen (c k)
  ratio : ∀ k j (h : T.basicOpen (c k) ≤ a ⁻¹ᵁ DX R M k),
    a.appLE (DX R M k) (T.basicOpen (c k)) h (rX R M k j) * resT (T.basicOpen_le (c k)) (c k) =
      resT (T.basicOpen_le (c k)) (c j)

namespace Describes

variable {a : T ⟶ PS R M} {V : T.Opens} {c : Fin (M + 1) → Γ(T, V)}

lemma le (hd : Describes a V c) (k : Fin (M + 1)) : T.basicOpen (c k) ≤ a ⁻¹ᵁ DX R M k :=
  (hd.preimage k).symm.le.trans inf_le_left

lemma iSup_eq (hd : Describes a V c) : ⨆ k, T.basicOpen (c k) = V := by
  have h := Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)
    (fun j : Fin (M + 1) ↦ (X j : MvPolynomial (Fin (M + 1)) R)) (ProjSpace.irrelevant_le_span_X R M)
  have h2 : ⨆ k, a ⁻¹ᵁ DX R M k = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, h]
    rfl
  simp_rw [← hd.preimage]
  rw [← iSup_inf_eq, h2, top_inf_eq]

lemma ratio_eq (hd : Describes a V c) (k j : Fin (M + 1)) {W : T.Opens}
    (hW : W ≤ T.basicOpen (c k)) :
    a.appLE (DX R M k) W (hW.trans (hd.le k)) (rX R M k j) *
      resT (hW.trans (T.basicOpen_le (c k))) (c k) = resT (hW.trans (T.basicOpen_le (c k))) (c j) := by
  have h := congrArg (resT hW) (hd.ratio k j (hd.le k))
  rwa [map_mul, appLE_resT, resT_resT, resT_resT] at h

lemma res (hd : Describes a V c) {W : T.Opens} (hW : W ≤ V) :
    Describes a W (fun k ↦ resT hW (c k)) where
  preimage k := by
    rw [basicOpen_resT, ← hd.preimage k, inf_comm W, inf_assoc, inf_eq_right.2 hW]
  ratio k j h := by
    have hW' : T.basicOpen (resT hW (c k)) ≤ T.basicOpen (c k) := by
      rw [basicOpen_resT]; exact inf_le_right
    have := hd.ratio_eq k j hW'
    rw [resT_resT, resT_resT]
    exact this

lemma comp (hd : Describes a V c) {T' : Scheme.{0}} (h : T' ⟶ T) :
    Describes (h ≫ a) (h ⁻¹ᵁ V) (fun k ↦ h.app V (c k)) where
  preimage k := by
    rw [← Scheme.preimage_basicOpen, ← hd.preimage k, Scheme.Hom.preimage_inf,
      Scheme.Hom.comp_preimage]
  ratio k j hh := by
    have hle : T'.basicOpen (h.app V (c k)) ≤ h ⁻¹ᵁ T.basicOpen (c k) := by
      rw [Scheme.preimage_basicOpen]
    have e2 := congrArg (h.appLE (T.basicOpen (c k)) _ hle) (hd.ratio k j (hd.le k))
    rw [map_mul, appLE_appLE, appLE_resT', appLE_resT', appLE_eq_resT_app h,
      appLE_eq_resT_app h] at e2
    exact e2

lemma unit (hd : Describes a V c) (u : Γ(T, V)) (hu : IsUnit u) :
    Describes a V (fun k ↦ u * c k) where
  preimage k := by
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ hu, ← hd.preimage k, inf_comm V,
      inf_assoc, inf_idem]
  ratio k j h := by
    have hW : T.basicOpen (u * c k) ≤ T.basicOpen (c k) := by
      rw [Scheme.basicOpen_mul]; exact inf_le_right
    have e := hd.ratio_eq k j hW
    rw [map_mul, map_mul, ← e]
    ring

lemma of_le (a : T ⟶ PS R M) {V : T.Opens} (k₀ : Fin (M + 1)) (hV : V ≤ a ⁻¹ᵁ DX R M k₀) :
    Describes a V (fun j ↦ a.appLE (DX R M k₀) V hV (rX R M k₀ j)) where
  preimage j := by
    rw [Scheme.basicOpen_appLE, ← DX_inf, Scheme.Hom.preimage_inf, ← inf_assoc,
      inf_eq_left.2 hV, inf_comm]
  ratio j m h := by
    let W := T.basicOpen (a.appLE (DX R M k₀) V hV (rX R M k₀ j))
    have hW : W ≤ a ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)
        (X k₀ * X j) := by
      rw [Proj.basicOpen_mul, Scheme.Hom.preimage_inf]
      exact le_inf ((T.basicOpen_le _).trans hV) h
    have e := congrArg (a.appLE _ W hW) (rX_mul k₀ j m)
    rw [map_mul, resX, appLE_resT', appLE_resT', appLE_resT'] at e
    rw [appLE_resT, appLE_resT, e]
    ring

theorem eq {a b : T ⟶ PS R M} (hab : a ≫ ProjSpace.π R M = b ≫ ProjSpace.π R M)
    (H : ∀ x : T, ∃ (V : T.Opens) (c : Fin (M + 1) → Γ(T, V)), x ∈ V ∧ Describes a V c ∧
      Describes b V c) : a = b := by
  refine Scheme.hom_ext_of_forall a b fun x ↦ ?_
  obtain ⟨V, c, hxV, ha, hb⟩ := H x
  rw [← ha.iSup_eq] at hxV
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hxV
  refine ⟨T.basicOpen (c k), hk, ?_⟩
  rw [← Scheme.Hom.resLE_comp_ι a (ha.le k), ← Scheme.Hom.resLE_comp_ι b (hb.le k)]
  congr 1
  have : IsAffine (DX R M k).toScheme :=
    Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R M k) one_pos
  have key : a.appLE (DX R M k) (T.basicOpen (c k)) (ha.le k) =
      b.appLE (DX R M k) (T.basicOpen (c k)) (hb.le k) := by
    ext s
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (Proj.basicOpenIsoAway _ _ (ProjSpace.X_mem_one R M k) one_pos).hom).2 s
    rw [show (Proj.basicOpenIsoAway _ _ (ProjSpace.X_mem_one R M k) one_pos).hom =
      Proj.awayToSection _ (X k) from rfl]
    have hy : y ∈ Algebra.adjoin R (Set.range (ProjSpace.ratio R M k)) := by
      rw [ProjSpace.adjoin_range_ratio]; trivial
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      have hu := isUnit_resT_basicOpen (c k) le_rfl
      have e1 := ha.ratio_eq k j le_rfl
      have e2 := hb.ratio_eq k j le_rfl
      exact (hu.mul_left_inj).1 (e1.trans e2.symm)
    | algebraMap r =>
      rw [awayToSection_algebraMap, appLE_appLE, appLE_appLE]
      exact congrArg (fun φ : Γ(Spec (.of R), ⊤) ⟶ Γ(T, T.basicOpen (c k)) ↦
        φ ((Scheme.ΓSpecIso (.of R)).inv r)) (appLE_congr_hom hab _ _ _ _)
    | add z w _ _ hz hw => rw [map_add, map_add, map_add, hz, hw]
    | mul z w _ _ hz hw => rw [map_mul, map_mul, map_mul, hz, hw]
  apply ext_of_isAffine
  simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, key]

end Describes

section ToPN

/-- The structure sheaf of `T` as a sheaf of modules. -/
abbrev OT (T : Scheme.{0}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

variable (f : T ⟶ Spec (.of R)) (c : Fin (M + 1) → Γ(T, ⊤))
  (hc : ⨆ i, T.basicOpen (c i) = ⊤)

lemma frame_c (i : Fin (M + 1)) (V : T.Opens) (hV : V ≤ T.basicOpen (c i)) :
    Function.Bijective fun g : Γ(T, V) ↦ g •
      ((OT T).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (c i) : Γ(OT T, V)) := by
  change Function.Bijective fun g : Γ(T, V) ↦ g * resT (le_top : V ≤ ⊤) (c i)
  have hu := isUnit_resT_basicOpen (c i) hV
  exact (Units.mulRight hu.unit).bijective

include hc in
lemma exists_toPN : ∃ 𝔓 : (OT T).ProjPresentation f M,
    𝔓.σ = (c : Fin (M + 1) → Γ(OT T, ⊤)) ∧ ∀ i, T.basicOpen (c i) ≤ 𝔓.toProj ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i) :=
  Scheme.Modules.exists_projPresentation_of_iSup_eq_top f (OT T) M c (fun i ↦ T.basicOpen (c i)) hc
    (frame_c c)

/-- The morphism to projective space given by global sections without common zero. -/
def toPN : T ⟶ PS R M := (exists_toPN f c hc).choose.toProj

lemma toPN_π : toPN f c hc ≫ ProjSpace.π R M = f := (exists_toPN f c hc).choose.toProj_π

theorem describes_toPN : Describes (toPN f c hc) ⊤ c := by
  obtain ⟨hσ, hU⟩ := (exists_toPN f c hc).choose_spec
  let 𝔓 := (exists_toPN f c hc).choose
  have hrat : ∀ k j, (toPN f c hc).app (DX R M k) (rX R M k j) *
      resT (le_top : toPN f c hc ⁻¹ᵁ DX R M k ≤ ⊤) (c k) =
      resT (le_top : toPN f c hc ⁻¹ᵁ DX R M k ≤ ⊤) (c j) := by
    intro k j
    have := 𝔓.app_ratio_smul k j
    rw [hσ] at this
    exact this
  have hpre : ∀ k, toPN f c hc ⁻¹ᵁ DX R M k ⊓ ⊤ = T.basicOpen (c k) := by
    intro k
    rw [inf_top_eq]
    refine le_antisymm ?_ (hU k)
    let P := toPN f c hc ⁻¹ᵁ DX R M k
    have hj : ∀ j, P ⊓ T.basicOpen (c j) ≤ T.basicOpen (c k) := by
      intro j
      rw [← basicOpen_resT (le_top : P ≤ ⊤), ← hrat k j, Scheme.basicOpen_mul,
        basicOpen_resT]
      exact inf_le_right.trans inf_le_right
    calc P = P ⊓ ⨆ j, T.basicOpen (c j) := by rw [hc, inf_top_eq]
      _ = ⨆ j, P ⊓ T.basicOpen (c j) := inf_iSup_eq _ _
      _ ≤ T.basicOpen (c k) := iSup_le hj
  refine ⟨hpre, fun k j h ↦ ?_⟩
  have e := congrArg (resT (hU k)) (hrat k j)
  rw [map_mul] at e
  erw [resT_resT, resT_resT] at e
  exact e

end ToPN

end WeilConjectures.TraceFormula.Proj


