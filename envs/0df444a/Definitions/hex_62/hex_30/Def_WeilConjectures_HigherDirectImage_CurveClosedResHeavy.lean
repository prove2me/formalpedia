-- Prove2me | Definitions.hex_62.hex_30.Def_WeilConjectures_HigherDirectImage_CurveClosedResHeavy
-- name    : WeilConjectures_HigherDirectImage_CurveClosedResHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:47:30.689884+00:00
-- url     : https://prove2.me/theorems/62301c21-ca20-59b3-ba4c-7eafa6646d91
-- title:
--   A criterion for the bijectivity of `closedSp`
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. For a specialization $\alpha:\bar t\to\bar s$, $\varphi:X_{O,\bar t}\to X_{O,\bar s}$ is the induced map and `closedSp α`: $H^q(X_{0,\bar s},F)\to H^q(X_{0,\bar t},F)$ is the composite of the inverse of the (bijective) restriction $H^q(X_{O,\bar s},F)\to H^q(X_{0,\bar s},F)$, pullback along $\varphi$, and restriction to $X_{0,\bar t}$. If $H^q$ of both closed fibres has prime order $\ell$ and the restriction of some $x\in H^q(X_{O,\bar s},F)$ along $g_T$ is nonzero, then `closedSp α` is bijective.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Curve.res_gbar_closedSp` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_94.hex_b8.Thm_WeilConjectures_HigherDirectImage_Curve_res_gbar_closedSp
import Definitions.hex_4f.hex_2f.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy4
import Definitions.hex_e0.hex_07.Def_WeilConjectures_HigherDirectImage_CurveClosedRes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A criterion for the bijectivity of `closedSp` -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

section Smooth

variable [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

theorem bijective_closedSp_of_res_gT_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : A))
    (x : Ext (freeSheaf (smallEtaleSiteTopology (XO D s)) (topEtale _))
      ((smallEtalePullback (pO D s)).obj (const D.X (TorsionColim.zmodAb.{0} ℓ))) 2)
    (hx : res (gT D α) _ 2 x ≠ 0) :
    Function.Bijective (closedSp D α K 2 (const D.X (TorsionColim.zmodAb.{0} ℓ))
      (isTorsionSheaf_const_zmod D.X ℓ)) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨θ, hθ, he⟩ := WeilConjectures.HigherDirectImage.Curve.res_gbar_closedSp D α K 2 _ (isTorsionSheaf_const_zmod D.X ℓ) x
  refine bijective_of_natCard_prime _ (Fact.out : ℓ.Prime) (natCard_fibre_two D s ℓ hℓ)
    (natCard_fibre_two D t ℓ hℓ) (y := res (i0 D s) _ 2 x) fun h0 ↦ hx ?_
  rw [h0, map_zero] at he
  have := congrArg (fun z ↦ z.comp (Ext.mk₀ (inv θ)) (add_zero 2)) he
  simpa [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀] using this.symm

end Smooth

end WeilConjectures.HigherDirectImage.Curve


