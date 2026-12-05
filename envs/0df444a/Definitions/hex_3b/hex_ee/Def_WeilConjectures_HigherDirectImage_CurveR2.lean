-- Prove2me | Definitions.hex_3b.hex_ee.Def_WeilConjectures_HigherDirectImage_CurveR2
-- name    : WeilConjectures_HigherDirectImage_CurveR2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:11:36.703462+00:00
-- url     : https://prove2.me/theorems/3beeaee1-3ae0-5dcc-8fc9-bc14ab9ab34d
-- title:
--   The degree-two data
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. The file introduces `rhoT`: $O^{sh}_{\bar s}\to\bar\kappa_{\bar t}$ and the structure `R2Data`: a Zariski cover $U,V$ of $X_{O,\bar s}$ and $t\in\Gamma(V)$ invertible on $U\cap V$ whose pullback to $\bar X_{0,\bar t}$ is invertible on the preimage of $U\cap V$ and is a uniformizer at the unique point outside the preimage of $U$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e0.hex_07.Def_WeilConjectures_HigherDirectImage_CurveClosedRes
import Definitions.hex_72.hex_2b.Def_WeilConjectures_HigherDirectImage_CurveDivMV
import Definitions.hex_96.hex_31.Def_WeilConjectures_HigherDirectImage_CurveH2Gen
import Definitions.hex_4c.hex_7f.Def_WeilConjectures_HigherDirectImage_CurveMVRes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The degree-two data -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

lemma ext_comp_zero_aux {C : Type*} [Category C] [Abelian C] [HasExt C] {P Q R S : C}
    (a : Ext P Q 0) (b : Ext Q R 1) (e : Ext R S 1) (h : b.comp e (rfl : 1 + 1 = 2) = 0) :
    (a.comp b (zero_add 1)).comp e (rfl : 1 + 1 = 2) = 0 := by
  rw [Ext.comp_assoc _ _ _ (zero_add 1) rfl (by lia), h, Ext.comp_zero]

/-- The map `O^sh_s → κ̄_t`. -/
abbrev rhoT : OSh s ⟶ CommRingCat.of (AlgebraicClosure (kap t)) := Spec.preimage (ptT α)

lemma ptT_eq : ptT α = Spec.map (rhoT α) := (Spec.map_preimage _).symm

lemma gT_fO : gT D α ≫ fO D s = cbar D t ≫ Spec.map (CommRingCat.ofHom (rhoT α).hom) := by
  rw [(isPullback_gT D α).w, ptT_eq]
  rfl

variable [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

/-- A Zariski cover with a local equation of a point on the geometric fibre at `t`. -/
structure R2Data where
  U : (XO D s).Opens
  V : (XO D s).Opens
  hUV : U ⊔ V = ⊤
  tV : Γ(V.toScheme, ⊤)
  ht : IsUnit ((mvInterToV U V).appTop tV)
  ht' : IsUnit ((mvInterToV (gT D α ⁻¹ᵁ U) (gT D α ⁻¹ᵁ V)).appTop ((gT D α ∣_ V).appTop tV))
  x : X0bar D t
  hxV : x ∈ gT D α ⁻¹ᵁ V
  hxU : ∀ y : X0bar D t, y ∉ gT D α ⁻¹ᵁ U ↔ y = x
  hord : Ideal.span {germAt (gT D α ⁻¹ᵁ V) ((gT D α ∣_ V).appTop tV) x hxV} =
    IsLocalRing.maximalIdeal ((X0bar D t).presheaf.stalk x)

variable {D α}

omit [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f] in
lemma R2Data.unit_eq (d : R2Data D α) :
    Units.map (mvInterMap (gT D α) d.U d.V).appTop.hom.toMonoidHom (mvUnit d.U d.V d.tV d.ht) =
      mvUnit (gT D α ⁻¹ᵁ d.U) (gT D α ⁻¹ᵁ d.V) ((gT D α ∣_ d.V).appTop d.tV) d.ht' := by
  ext1
  change (mvInterMap (gT D α) d.U d.V).appTop ((mvInterToV d.U d.V).appTop d.tV) =
    (mvInterToV (gT D α ⁻¹ᵁ d.U) (gT D α ⁻¹ᵁ d.V)).appTop ((gT D α ∣_ d.V).appTop d.tV)
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, mvInterMap_toV]

end WeilConjectures.HigherDirectImage.Curve


