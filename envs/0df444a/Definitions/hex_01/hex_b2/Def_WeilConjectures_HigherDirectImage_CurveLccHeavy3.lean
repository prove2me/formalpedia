-- Prove2me | Definitions.hex_01.hex_b2.Def_WeilConjectures_HigherDirectImage_CurveLccHeavy3
-- name    : WeilConjectures_HigherDirectImage_CurveLccHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:44:33.788248+00:00
-- url     : https://prove2.me/theorems/01b25c93-cf63-569e-a057-35348602826b
-- title:
--   Bijective specialization pullbacks from the fibre hypothesis
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. For a specialization $\alpha:\bar t\to\bar s$, $\varphi:X_{O,\bar t}\to X_{O,\bar s}$ is the induced map and `closedSp α`: $H^q(X_{0,\bar s},F)\to H^q(X_{0,\bar t},F)$ is the composite of the inverse of the (bijective) restriction $H^q(X_{O,\bar s},F)\to H^q(X_{0,\bar s},F)$, pullback along $\varphi$, and restriction to $X_{0,\bar t}$. `FiniteFibreHyp q`: $H^q(X_{0,\bar s},\mathbb Z/n)$ is finite at every geometric point; `SpFibreHyp q`: `closedSp α` is bijective on $H^q(-,\mathbb Z/n)$ for every specialization $\alpha$. Under `SpFibreHyp q`, `PhiSpBijective` holds for $R^qf_*(\mathbb Z/n)$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Closed.bijective_phiSp_iff_closedSp` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remarks 75.1 and 75.2 (tags 0GJ3, 0GJ4), p. 132. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_fb.hex_14.Thm_WeilConjectures_HigherDirectImage_Closed_bijective_phiSp_iff_closedSp
import Definitions.hex_51.hex_80.Def_WeilConjectures_HigherDirectImage_CurveLccHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Bijective specialization pullbacks from the fibre hypothesis -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A) (n : ℕ) [NeZero n]

variable (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

theorem phiSpBijective_of_hyp (q : ℕ) (h : SpFibreHyp D n K q) :
    Sp.PhiSpBijective D.f q (const D.X (zmodAb.{0} n)) := by
  intro Ω Ω' _ _ _ _ s t α
  exact (WeilConjectures.HigherDirectImage.Closed.bijective_phiSp_iff_closedSp D α K q _ (isTorsionSheaf_const_zmod D.X n)).2
    (h Ω Ω' s t α)

end WeilConjectures.HigherDirectImage.Curve


