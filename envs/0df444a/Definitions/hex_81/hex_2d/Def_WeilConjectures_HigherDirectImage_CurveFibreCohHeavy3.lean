-- Prove2me | Definitions.hex_81.hex_2d.Def_WeilConjectures_HigherDirectImage_CurveFibreCohHeavy3
-- name    : WeilConjectures_HigherDirectImage_CurveFibreCohHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:47:12.739262+00:00
-- url     : https://prove2.me/theorems/812de9e5-23fe-5832-8ade-701c0bf2da53
-- title:
--   Specialization in degrees at least three
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. `FiniteFibreHyp q`: $H^q(X_{0,\bar s},\mathbb Z/n)$ is finite at every geometric point; `SpFibreHyp q`: `closedSp α` is bijective on $H^q(-,\mathbb Z/n)$ for every specialization $\alpha$. `SpFibreHyp q` holds for $q\ge3$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.11 (tag 03RT), p. 156. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_09.hex_2d.Def_WeilConjectures_HigherDirectImage_CurveFibreCohHeavy2
import Definitions.hex_51.hex_80.Def_WeilConjectures_HigherDirectImage_CurveLccHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Specialization in degrees at least three -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.TorsionColim WeilConjectures.HigherDirectImage.Res

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

section Smooth

variable [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

theorem spFibreHyp_ge_three (K : Type) [Field K] [PerfectField K] [Algebra K A]
    [Algebra.FiniteType K A] (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) (q : ℕ) (hq : 3 ≤ q) :
    SpFibreHyp D n K q := by
  intro Ω Ω' _ _ _ _ s t α
  have hs := subsingleton_fibre_ge_three' D Ω n hn q hq s
  have ht := subsingleton_fibre_ge_three' D Ω' n hn q hq t
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩

end Smooth

end WeilConjectures.HigherDirectImage.Curve


