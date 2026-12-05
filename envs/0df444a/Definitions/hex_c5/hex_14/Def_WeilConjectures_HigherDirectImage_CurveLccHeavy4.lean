-- Prove2me | Definitions.hex_c5.hex_14.Def_WeilConjectures_HigherDirectImage_CurveLccHeavy4
-- name    : WeilConjectures_HigherDirectImage_CurveLccHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:57:12.368723+00:00
-- url     : https://prove2.me/theorems/c51474ff-dc88-5a2e-bd67-ebf0f6c01964
-- title:
--   Finite locally constant higher direct images of an elementary fibration
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. `FiniteFibreHyp q`: $H^q(X_{0,\bar s},\mathbb Z/n)$ is finite at every geometric point; `SpFibreHyp q`: `closedSp α` is bijective on $H^q(-,\mathbb Z/n)$ for every specialization $\alpha$. For $A$ of finite type over a perfect field and $f$ geometrically connected and universally open, if `FiniteFibreHyp q` and `SpFibreHyp q` hold for every $q\ge1$, then $R^qf_*(\mathbb Z/n)$ is finite locally constant for every $q$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 75.5 (tag 0GJ7), p. 133. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 91.11 (tag 095T), proper base change, and its proof, p. 186–187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_34.hex_52.Def_WeilConjectures_HigherDirectImage_CurveLccHeavy2
import Definitions.hex_01.hex_b2.Def_WeilConjectures_HigherDirectImage_CurveLccHeavy3
import Definitions.hex_e7.hex_4a.Def_WeilConjectures_HigherDirectImage_CurveRqHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite locally constant higher direct images of an elementary fibration -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A) (n : ℕ) [NeZero n]

variable (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

theorem rqLcc_of_elemFib [GeometricallyConnected D.f] [UniversallyOpen D.f]
    (hfin : ∀ q, 1 ≤ q → FiniteFibreHyp D n q) (hsp : ∀ q, 1 ≤ q → SpFibreHyp D n K q) :
    P1Proper.JShriek.RqLcc D.f (const D.X (zmodAb.{0} n)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  exact Sp.rqLcc_const_of_phiSp D.f (zmodAb.{0} n)
    (fun q hq ↦ finiteStalks_of_hyp D n K q (hfin q hq))
    (fun q hq ↦ phiSpBijective_of_hyp D n K q (hsp q hq))

end WeilConjectures.HigherDirectImage.Curve


