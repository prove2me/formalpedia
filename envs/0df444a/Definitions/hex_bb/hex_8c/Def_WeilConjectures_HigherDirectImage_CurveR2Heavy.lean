-- Prove2me | Definitions.hex_bb.hex_8c.Def_WeilConjectures_HigherDirectImage_CurveR2Heavy
-- name    : WeilConjectures_HigherDirectImage_CurveR2Heavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:14.95575+00:00
-- url     : https://prove2.me/theorems/bb8cd855-c3fe-5766-ad68-464c2e3104d2
-- title:
--   Bijectivity of `closedSp` in degree two
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. For $\ell$ prime invertible on $A$, data `R2Data` give a class in $H^2(X_{O,\bar s},\mathbb Z/\ell)$ nonzero on $\bar X_{0,\bar t}$; hence `closedSp α` is bijective in degree $2$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Curve.exists_res_gT_ne_zero` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ), p. 111. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 28.1 (tag 03PL), Kummer sequence, p. 31. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_bb.hex_aa.Thm_WeilConjectures_HigherDirectImage_Curve_exists_res_gT_ne_zero
import Definitions.hex_62.hex_30.Def_WeilConjectures_HigherDirectImage_CurveClosedResHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Bijectivity of `closedSp` in degree two -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

variable [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

variable {D α}

theorem bijective_closedSp_two_of_r2Data (K : Type) [Field K] [PerfectField K] [Algebra K A]
    [Algebra.FiniteType K A] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : A)) (d : R2Data D α) :
    Function.Bijective (closedSp D α K 2 (const D.X (TorsionColim.zmodAb.{0} ℓ))
      (isTorsionSheaf_const_zmod D.X ℓ)) := by
  obtain ⟨x, hx⟩ := WeilConjectures.HigherDirectImage.Curve.exists_res_gT_ne_zero ℓ hℓ d
  exact bijective_closedSp_of_res_gT_ne_zero D α K ℓ hℓ x hx

end WeilConjectures.HigherDirectImage.Curve


