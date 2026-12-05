-- Prove2me | Definitions.hex_d7.hex_66.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy1
-- name    : WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:12:30.454293+00:00
-- url     : https://prove2.me/theorems/d7668323-bf2f-5b3a-8994-2f8959bf2b98
-- title:
--   The glued scheme is finite étale and carries a global frame
-- statement:
--   For $L$ locally framed with values in a finite $M_0$: `pG` is finite and étale (instances), `PG` the glued scheme as an étale object, `jV` its charts, which cover it and through which maps over $V$ factor; the frames on the charts agree on overlaps (`compat_z`) and glue to `zG` (`exists_zG`, `zG_jV`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_da.hex_27.Def_WeilConjectures_TraceFormula_FinitenessCoverGlueHeavy
import Definitions.hex_73.hex_22.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The glued scheme is finite étale and carries a global frame -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X} {M₀ : Type u} [AddCommGroup M₀]
  [Finite M₀] (hL : LocFramed L M₀)

lemma mem_range_ιG (V : X.affineOpens) (z : EG hL) (hz : pG hL z ∈ V.1) :
    z ∈ Set.range (ιG hL V) := by
  have := (glueData hL).preimage_toBase_eq_range_ι V
  change z ∈ Set.range (colimit.ι (glueData hL).functor V).base
  rw [← this]
  change pG hL z ∈ Set.range V.1.ι.base
  rw [Scheme.Opens.range_ι]
  exact hz

/-- `pG` is finite. Registered as an instance. -/
instance isFinite_pG : IsFinite (pG hL) := by
  refine IsZariskiLocalAtTarget.of_openCover X.directedAffineCover fun V ↦ ?_
  have h := isPullback_ιG hL V
  have e1 : X.directedAffineCover.pullbackHom (pG hL) V =
      h.isoPullback.inv ≫ (RV hL V).π.left := by
    rw [Iso.eq_inv_comp]
    exact IsPullback.isoPullback_hom_snd h
  rw [e1]
  infer_instance

/-- `pG` is étale. Registered as an instance. -/
instance etale_pG : AlgebraicGeometry.Etale (pG hL) := by
  refine IsZariskiLocalAtTarget.of_openCover X.directedAffineCover fun V ↦ ?_
  have h := isPullback_ιG hL V
  have e1 : X.directedAffineCover.pullbackHom (pG hL) V =
      h.isoPullback.inv ≫ (RV hL V).π.left := by
    rw [Iso.eq_inv_comp]
    exact IsPullback.isoPullback_hom_snd h
  rw [e1]
  infer_instance

/-- The glued representing scheme as an étale object over `X`. -/
abbrev PG : X.Etale := Scheme.Etale.mk (pG hL)

lemma ιG_pG' (V : X.affineOpens) : ιG hL V ≫ pG hL = (RV hL V).P.hom := by
  rw [ιG_pG, ← MorphismProperty.Over.w (RV hL V).π]
  rfl

/-- The chart `RV V ⟶ PG` over the affine open `V`. -/
def jV (V : X.affineOpens) : (RV hL V).P ⟶ PG hL :=
  MorphismProperty.Over.homMk (ιG hL V) (ιG_pG' hL V) trivial

lemma jV_cov (z : (PG hL).left) : ∃ V, z ∈ Set.range (jV hL V).left := by
  obtain ⟨V, hV⟩ := exists_affine_mem (pG hL z)
  exact ⟨V, mem_range_ιG hL V z hV⟩

lemma exists_lift_jV {Y : X.Etale} (V : X.affineOpens) (c : Y ⟶ PG hL)
    (hc : ∀ y, Y.hom y ∈ V.1) :
    ∃ c' : Y ⟶ (RV hL V).P, c' ≫ jV hL V = c := by
  have hr : Set.range c.left ⊆ Set.range (ιG hL V) := by
    rintro _ ⟨y, rfl⟩
    apply mem_range_ιG
    have := MorphismProperty.Over.w c
    change c.left ≫ pG hL = Y.hom at this
    rw [show pG hL (c.left y) = Y.hom y from congrArg (fun k : Y.left ⟶ X ↦ k y) this]
    exact hc y
  let c' := IsOpenImmersion.lift (ιG hL V) c.left hr
  have hc' : c' ≫ ιG hL V = c.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨MorphismProperty.Over.homMk c' (by
    rw [← ιG_pG', ← Category.assoc, hc']
    exact MorphismProperty.Over.w c) trivial, ?_⟩
  exact MorphismProperty.Over.Hom.ext hc'

lemma compat_z (V V' : X.affineOpens) (Y : X.Etale) (a : Y ⟶ (RV hL V).P)
    (b : Y ⟶ (RV hL V').P) (hab : a ≫ jV hL V = b ≫ jV hL V') :
    frRes (RV hL V).z a = frRes (RV hL V').z b := by
  have hW : ∀ y₀ : Y.left, ∃ W : X.affineOpens, W ≤ V ∧ W ≤ V' ∧ Y.hom y₀ ∈ W.1 := by
    intro y₀
    have h1 : Y.hom y₀ ∈ V.1 := by
      rw [← MorphismProperty.Over.w a, Scheme.Hom.comp_apply,
        ← MorphismProperty.Over.w (RV hL V).π, Scheme.Hom.comp_apply]
      exact ((RV hL V).π.left (a.left y₀)).2
    have h2 : Y.hom y₀ ∈ V'.1 := by
      rw [← MorphismProperty.Over.w b, Scheme.Hom.comp_apply,
        ← MorphismProperty.Over.w (RV hL V').π, Scheme.Hom.comp_apply]
      exact ((RV hL V').π.left (b.left y₀)).2
    obtain ⟨W, hW, hx, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show Y.hom y₀ ∈ V.1 ⊓ V'.1 from ⟨h1, h2⟩)
    exact ⟨⟨W, hW⟩, fun z hz ↦ (hle hz).1, fun z hz ↦ (hle hz).2, hx⟩
  choose W hWV hWV' hWx using hW
  let O : Y.left → Y.left.Opens := fun y₀ ↦ Y.hom ⁻¹ᵁ (W y₀).1
  ext m
  refine eq_of_fam L (fun y₀ ↦ openHom (O y₀)) (fun y₀ ↦ ⟨y₀, ?_⟩) fun y₀ ↦ ?_
  · exact (mem_range_ι' (O y₀) y₀).2 (hWx y₀)
  obtain ⟨c', hc'⟩ := exists_lift_jV hL (W y₀) (openHom (O y₀) ≫ a ≫ jV hL V) (fun y ↦ y.2)
  have ha : openHom (O y₀) ≫ a = c' ≫ trE hL (hWV y₀) := by
    apply MorphismProperty.Over.Hom.ext
    rw [← cancel_mono (ιG hL V)]
    change (O y₀).ι ≫ a.left ≫ ιG hL V = c'.left ≫ (trE hL (hWV y₀)).left ≫ ιG hL V
    rw [trE_ιG]
    exact (congrArg (fun k ↦ k.left) hc').symm
  have hb : openHom (O y₀) ≫ b = c' ≫ trE hL (hWV' y₀) := by
    apply MorphismProperty.Over.Hom.ext
    rw [← cancel_mono (ιG hL V')]
    change (O y₀).ι ≫ b.left ≫ ιG hL V' = c'.left ≫ (trE hL (hWV' y₀)).left ≫ ιG hL V'
    rw [trE_ιG]
    have := (congrArg (fun k ↦ k.left) hc').symm
    rw [hab] at this
    exact this
  change L.obj.map _ (frRes (RV hL V).z a m) = L.obj.map _ (frRes (RV hL V').z b m)
  rw [← frRes_apply, ← frRes_apply, frRes_frRes, frRes_frRes, ha, hb, ← frRes_frRes,
    ← frRes_frRes, trE_z, trE_z]

lemma exists_zG : ∃ z : M₀ →+ Γs L (PG hL), ∀ V, frRes z (jV hL V) = (RV hL V).z := by
  have hglue : ∀ m, ∃ s : Γs L (PG hL), ∀ V, L.obj.map (jV hL V).op s = (RV hL V).z m :=
    fun m ↦ exists_glue_fam L (jV hL) (jV_cov hL) _ fun V V' Y a b hab ↦
      DFunLike.congr_fun (compat_z hL V V' Y a b hab) m
  choose s hs using hglue
  refine ⟨{ toFun := s
            map_zero' := eq_of_fam L (jV hL) (jV_cov hL) fun V ↦ by
              rw [hs, map_zero, map_zero]
            map_add' := fun m m' ↦ eq_of_fam L (jV hL) (jV_cov hL) fun V ↦ by
              rw [hs, map_add, map_add, hs, hs] }, fun V ↦ ?_⟩
  ext m
  exact hs m V

/-- The frame of `L` over `PG` glued from the frames of the charts. -/
def zG : M₀ →+ Γs L (PG hL) := (exists_zG hL).choose

lemma zG_jV (V : X.affineOpens) : frRes (zG hL) (jV hL V) = (RV hL V).z :=
  (exists_zG hL).choose_spec V

end WeilConjectures.TraceFormula.Finiteness


