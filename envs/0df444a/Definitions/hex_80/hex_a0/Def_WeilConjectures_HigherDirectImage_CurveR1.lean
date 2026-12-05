-- Prove2me | Definitions.hex_80.hex_a0.Def_WeilConjectures_HigherDirectImage_CurveR1
-- name    : WeilConjectures_HigherDirectImage_CurveR1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:11:35.295045+00:00
-- url     : https://prove2.me/theorems/80a039bb-d794-5a8a-aff8-9ee2f15ec8b5
-- title:
--   The geometric section hypothesis
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. `GeomSecHyp D α`: every finite étale $E\to X_{O,\bar s}$ with a section over $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ has a section over $\bar X_{0,\bar s}\to X_{O,\bar s}$.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 11.2 (tag 0BQL) and Proposition 11.3 (tag 0BQM), p. 27. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e0.hex_07.Def_WeilConjectures_HigherDirectImage_CurveClosedRes
import Definitions.hex_f2.hex_f0.Def_WeilConjectures_HigherDirectImage_CurveGenus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The geometric section hypothesis -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed WeilConjectures.Etale.GabberAffine WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.P1Proper.TorsorClass

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

/-- Finite étale covers with a section over the geometric fibre at `t` have one over the geometric fibre at `s`. -/
def GeomSecHyp : Prop :=
  ∀ (E : Scheme.{0}) (p : E ⟶ XO D s) [IsFinite p] [AlgebraicGeometry.Etale p]
    (σ : X0bar D t ⟶ E), σ ≫ p = gT D α → ∃ σ' : X0bar D s ⟶ E, σ' ≫ p = gbar D s ≫ i0 D s

variable [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

end WeilConjectures.HigherDirectImage.Curve


