-- Prove2me | Definitions.hex_5f.hex_85.Def_WeilConjectures_HigherDirectImage_CurveSecBC
-- name    : WeilConjectures_HigherDirectImage_CurveSecBC
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:25.996753+00:00
-- url     : https://prove2.me/theorems/5f8577b6-a611-5d2a-b186-92baba5b5057
-- title:
--   Base change of a section to a field
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. Let $V$ be affine and $t\in\Gamma(X,V)$ with $\ker(\mathrm{secEval})=(t)$; let $\rho:\operatorname{Spec}L\to\operatorname{Spec}R$ ($L$ a field), $Y=X\times_RL$ with $g:Y\to X$, $\sigma_L$ the pulled-back section and $x=\sigma_L(\operatorname{Spec}L)$. The file introduces `secBC` ($\sigma_L$), `secBCPt` ($x$) and `baseMap` ($R\to L$), and proves: evaluation commutes with base change, $x\in g^{-1}V$, $g^{-1}(X\setminus\sigma(\operatorname{Spec}R))\cup g^{-1}V=Y$, and a germ at $x$ is a unit iff its evaluation is nonzero.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_a0.hex_bb.Def_WeilConjectures_HigherDirectImage_CurveDivGerm
import Definitions.hex_55.hex_83.Def_WeilConjectures_HigherDirectImage_CurveSecEval

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of a section to a field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing TensorProduct

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

lemma appLE_self_eq_of_eq_id {S : Scheme.{0}} (h : S ⟶ S) (hh : h = 𝟙 S) (W : S.Opens)
    (e : W ≤ h ⁻¹ᵁ W) (a : Γ(S, W)) : h.appLE W W e a = a := by
  subst hh
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  rw [show (homOfLE e).op = 𝟙 (op W) from rfl]
  erw [S.presheaf.map_id, Category.comp_id]
  rfl

lemma appLE_congr_apply {S T : Scheme.{0}} {f f' : S ⟶ T} (h : f = f') {U : T.Opens} {W : S.Opens}
    (e : W ≤ f ⁻¹ᵁ U) (e' : W ≤ f' ⁻¹ᵁ U) (a : Γ(T, U)) : f.appLE U W e a = f'.appLE U W e' a := by
  subst h
  rfl

section BC

variable {R : Type} [CommRing R] {X : Scheme.{0}} {c : X ⟶ Spec (.of R)} {σ : Spec (.of R) ⟶ X}
  {L : Type} [Field L] {ρ : Spec (.of L) ⟶ Spec (.of R)} {Y : Scheme.{0}} {g : Y ⟶ X}
  {cY : Y ⟶ Spec (.of L)}

variable (hσ : σ ≫ c = 𝟙 _) (hP : IsPullback g cY c ρ)

/-- The section of `Y` pulled back from `σ`. -/
def secBC : Spec (.of L) ⟶ Y :=
  hP.flip.lift (𝟙 _) (ρ ≫ σ) (by rw [Category.id_comp, Category.assoc, hσ, Category.comp_id])

lemma secBC_cY : secBC hσ hP ≫ cY = 𝟙 _ := hP.flip.lift_fst _ _ _

lemma secBC_g : secBC hσ hP ≫ g = ρ ≫ σ := hP.flip.lift_snd _ _ _

lemma isPullback_secBC : IsPullback (secBC hσ hP) ρ g σ :=
  IsPullback.of_right' (by rw [hσ]; exact IsPullback.id_horiz ρ) hP.flip

/-- The point of the pulled-back section. -/
abbrev secBCPt : Y := secBC hσ hP (default : Spec (.of L))

lemma g_secBC_apply (q : Spec (.of L)) : g (secBC hσ hP q) = σ (ρ q) := by
  rw [← Scheme.Hom.comp_apply, secBC_g, Scheme.Hom.comp_apply]

lemma top_le_secBC {V : X.Opens} (hσV : ⊤ ≤ σ ⁻¹ᵁ V) : ⊤ ≤ secBC hσ hP ⁻¹ᵁ (g ⁻¹ᵁ V) :=
  fun q _ ↦ by
    change g (secBC hσ hP q) ∈ V
    rw [g_secBC_apply]
    exact hσV trivial

variable (ρ) in

/-- The ring map `R → L`. -/
def baseMap : R →+* L :=
  (Scheme.ΓSpecIso (.of L)).hom.hom.comp
    ((ρ.appLE ⊤ ⊤ le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom)

lemma ΓSpecIso_inv_hom_apply' {A : Type} [CommRing A] (x : Γ(Spec (.of A), ⊤)) :
    (Scheme.ΓSpecIso (.of A)).inv ((Scheme.ΓSpecIso (.of A)).hom x) = x := by
  simp

lemma secEval_bc {V : X.Opens} (hσV : ⊤ ≤ σ ⁻¹ᵁ V) (h' : ⊤ ≤ secBC hσ hP ⁻¹ᵁ (g ⁻¹ᵁ V))
    (a : Γ(X, V)) :
    secEval (secBC hσ hP) (g ⁻¹ᵁ V) h' (g.appLE V (g ⁻¹ᵁ V) le_rfl a) =
      baseMap ρ (secEval σ V hσV a) := by
  change (Scheme.ΓSpecIso _).hom ((g.appLE V (g ⁻¹ᵁ V) le_rfl ≫ (secBC hσ hP).appLE _ ⊤ h') a) =
    (Scheme.ΓSpecIso _).hom (ρ.appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso _).inv
      ((Scheme.ΓSpecIso _).hom (σ.appLE V ⊤ hσV a))))
  rw [ΓSpecIso_inv_hom_apply', ← CommRingCat.comp_apply (σ.appLE V ⊤ hσV),
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
    appLE_congr_apply (secBC_g hσ hP)]

include hP in

lemma appLE_secPull {V : X.Opens} {W : Y.Opens} (hW : W ≤ g ⁻¹ᵁ V) (r : R) :
    g.appLE V W hW (secPull c V r) = secPull cY W (baseMap ρ r) := by
  change (c.appLE ⊤ V le_top ≫ g.appLE V W hW) ((Scheme.ΓSpecIso _).inv r) =
    cY.appLE ⊤ W le_top ((Scheme.ΓSpecIso _).inv ((Scheme.ΓSpecIso _).hom
      (ρ.appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso _).inv r))))
  rw [ΓSpecIso_inv_hom_apply', ← CommRingCat.comp_apply (ρ.appLE ⊤ ⊤ le_top),
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE, appLE_congr_apply hP.w]

lemma secBCPt_mem {V : X.Opens} (hσV : ⊤ ≤ σ ⁻¹ᵁ V) : secBCPt hσ hP ∈ g ⁻¹ᵁ V :=
  top_le_secBC hσ hP hσV (Set.mem_univ _)

theorem preimage_secCompl_sup (hZ : IsClosed (Set.range σ)) {V : X.Opens}
    (hσV : ⊤ ≤ σ ⁻¹ᵁ V) : g ⁻¹ᵁ secCompl σ hZ ⊔ g ⁻¹ᵁ V = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  have h : g y ∈ secCompl σ hZ ⊔ V := by rw [secCompl_sup hZ hσV]; trivial
  rw [TopologicalSpace.Opens.mem_sup] at h ⊢
  exact h

lemma isUnit_germ_secBCPt_iff {V : X.Opens} (hσV : ⊤ ≤ σ ⁻¹ᵁ V) (s : Γ(Y, g ⁻¹ᵁ V)) :
    IsUnit (Y.presheaf.germ (g ⁻¹ᵁ V) _ (secBCPt_mem hσ hP hσV) s) ↔
      secEval (secBC hσ hP) (g ⁻¹ᵁ V) (top_le_secBC hσ hP hσV) s ≠ 0 := by
  have h1 := Scheme.basicOpen_appLE (secBC hσ hP) ⊤ (g ⁻¹ᵁ V) (top_le_secBC hσ hP hσV) s
  rw [basicOpen_eq_of_affine', top_inf_eq] at h1
  rw [← Y.mem_basicOpen s _ (secBCPt_mem hσ hP hσV)]
  change (default : Spec (.of L)) ∈ secBC hσ hP ⁻¹ᵁ Y.basicOpen s ↔ _
  rw [← h1]
  refine (PrimeSpectrum.mem_basicOpen _ _).trans ?_
  rw [show (default : Spec (.of L)).asIdeal = ⊥ from rfl, Ideal.mem_bot]
  rfl

lemma appTop_restrict_topIso_inv {X' Y' : Scheme.{0}} (f : Y' ⟶ X') (V : X'.Opens)
    (a : Γ(X', V)) : (f ∣_ V).appTop (V.topIso.inv a) = (f ⁻¹ᵁ V).topIso.inv (f.app V a) := by
  change (V.topIso.inv ≫ (f ∣_ V).appTop) a = (f.app V ≫ (f ⁻¹ᵁ V).topIso.inv) a
  rw [morphismRestrict_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv,
    Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  erw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  rfl

lemma germAt_topIso_inv {X' : Scheme.{0}} (V : X'.Opens) (a : Γ(X', V)) (y : X') (hy : y ∈ V) :
    germAt V (V.topIso.inv a) y hy = X'.presheaf.germ V y hy a := by
  rw [germAt, Scheme.Opens.topIso_inv]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

end BC

end WeilConjectures.HigherDirectImage.Curve


