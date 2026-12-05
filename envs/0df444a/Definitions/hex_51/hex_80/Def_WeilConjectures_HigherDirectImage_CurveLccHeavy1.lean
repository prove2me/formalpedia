-- Prove2me | Definitions.hex_51.hex_80.Def_WeilConjectures_HigherDirectImage_CurveLccHeavy1
-- name    : WeilConjectures_HigherDirectImage_CurveLccHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:59:02.168901+00:00
-- url     : https://prove2.me/theorems/51805ed8-a18e-5000-bb05-f0171b05bd94
-- title:
--   The specialization hypothesis on closed fibres
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. For a specialization $\alpha:\bar t\to\bar s$, $\varphi:X_{O,\bar t}\to X_{O,\bar s}$ is the induced map and `closedSp α`: $H^q(X_{0,\bar s},F)\to H^q(X_{0,\bar t},F)$ is the composite of the inverse of the (bijective) restriction $H^q(X_{O,\bar s},F)\to H^q(X_{0,\bar s},F)$, pullback along $\varphi$, and restriction to $X_{0,\bar t}$. `FiniteFibreHyp q`: $H^q(X_{0,\bar s},\mathbb Z/n)$ is finite at every geometric point; `SpFibreHyp q`: `closedSp α` is bijective on $H^q(-,\mathbb Z/n)$ for every specialization $\alpha$. The file introduces `SpFibreHyp`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_29.hex_25.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy2
import Definitions.hex_b5.hex_ba.Def_WeilConjectures_HigherDirectImage_CurveLcc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The specialization hypothesis on closed fibres -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A) (n : ℕ) [NeZero n]

variable (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

/-- `closedSp α` is bijective on `H^q(-, ℤ/n)` for every specialization. -/
def SpFibreHyp (q : ℕ) : Prop :=
  ∀ (Ω Ω' : Type) [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    (s : Spec (.of Ω) ⟶ Spec (.of A)) (t : Spec (.of Ω') ⟶ Spec (.of A))
    (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s),
    Function.Bijective (Closed.closedSp D α K q (const D.X (zmodAb.{0} n))
      (isTorsionSheaf_const_zmod D.X n))

end WeilConjectures.HigherDirectImage.Curve


