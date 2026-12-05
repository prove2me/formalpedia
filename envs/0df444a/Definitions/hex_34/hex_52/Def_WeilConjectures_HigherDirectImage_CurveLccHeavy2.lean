-- Prove2me | Definitions.hex_34.hex_52.Def_WeilConjectures_HigherDirectImage_CurveLccHeavy2
-- name    : WeilConjectures_HigherDirectImage_CurveLccHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:47:27.803417+00:00
-- url     : https://prove2.me/theorems/345269cf-8ff5-5a6b-8b9c-6a90ffb39064
-- title:
--   Finite stalks from the fibre hypothesis
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. `FiniteFibreHyp q`: $H^q(X_{0,\bar s},\mathbb Z/n)$ is finite at every geometric point; `SpFibreHyp q`: `closedSp α` is bijective on $H^q(-,\mathbb Z/n)$ for every specialization $\alpha$. Under `FiniteFibreHyp q`, the stalks of $R^qf_*(\mathbb Z/n)$ are finite.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 91.11 (tag 095T), proper base change, and its proof, p. 186–187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3a.hex_e3.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy3
import Definitions.hex_b5.hex_ba.Def_WeilConjectures_HigherDirectImage_CurveLcc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite stalks from the fibre hypothesis -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A) (n : ℕ) [NeZero n]

variable (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

include K in

theorem finiteStalks_of_hyp (q : ℕ) (h : FiniteFibreHyp D n q) :
    Sp.FiniteStalks ((higherDirectImage D.f q).obj (const D.X (zmodAb.{0} n))) := by
  intro Ω _ _ s
  have := h Ω s
  exact Finite.of_equiv _
    (Closed.stalkEquivElemFibRes D s K q _ (isTorsionSheaf_const_zmod D.X n)).toEquiv.symm

end WeilConjectures.HigherDirectImage.Curve


