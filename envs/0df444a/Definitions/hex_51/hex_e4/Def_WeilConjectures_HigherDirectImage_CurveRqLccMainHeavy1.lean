-- Prove2me | Definitions.hex_51.hex_e4.Def_WeilConjectures_HigherDirectImage_CurveRqLccMainHeavy1
-- name    : WeilConjectures_HigherDirectImage_CurveRqLccMainHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:38.017623+00:00
-- url     : https://prove2.me/theorems/51e4f20c-62be-54c7-a3a3-31e04f2f691c
-- title:
--   Specialization in degree one
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. `FiniteFibreHyp q`: $H^q(X_{0,\bar s},\mathbb Z/n)$ is finite at every geometric point; `SpFibreHyp q`: `closedSp α` is bijective on $H^q(-,\mathbb Z/n)$ for every specialization $\alpha$. For $A$ of finite type over a perfect field and $\ell$ prime invertible on $A$, `SpFibreHyp 1` holds with $\mathbb Z/\ell$ coefficients.
--
--   **Formalization Note.** This file uses the separately published statements `WeilConjectures.HigherDirectImage.Curve.bijective_closedSp_one` and `WeilConjectures.HigherDirectImage.Curve.geomSecHyp` (imported as statements).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ), p. 111. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.1 (tag 0A5G), p. 160. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_97.hex_44.Thm_WeilConjectures_HigherDirectImage_Curve_bijective_closedSp_one
import Theorems.hex_c7.hex_35.Thm_WeilConjectures_HigherDirectImage_Curve_geomSecHyp
import Definitions.hex_51.hex_80.Def_WeilConjectures_HigherDirectImage_CurveLccHeavy1
import Definitions.hex_e8.hex_fd.Def_WeilConjectures_HigherDirectImage_CurveRqLccMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Specialization in degree one -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.P1Proper.ElemFib

variable {A : Type} [CommRing A] (D : ElemFibData A)
  [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

theorem spFibreHyp_one (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : A)) :
    SpFibreHyp D ℓ K 1 := fun _ _ _ _ _ _ _ _ α ↦
  WeilConjectures.HigherDirectImage.Curve.bijective_closedSp_one K (WeilConjectures.HigherDirectImage.Curve.geomSecHyp (α := α)) ℓ hℓ

end WeilConjectures.HigherDirectImage.Curve


