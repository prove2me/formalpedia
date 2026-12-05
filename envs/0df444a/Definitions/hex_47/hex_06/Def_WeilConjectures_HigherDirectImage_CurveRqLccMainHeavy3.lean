-- Prove2me | Definitions.hex_47.hex_06.Def_WeilConjectures_HigherDirectImage_CurveRqLccMainHeavy3
-- name    : WeilConjectures_HigherDirectImage_CurveRqLccMainHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:19:46.13557+00:00
-- url     : https://prove2.me/theorems/470601c5-dd6b-5751-885f-5e083d9c7f46
-- title:
--   Extension by zero for relative curves
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. With $j$ the complement of a closed subscheme $D$ finite étale over the base, $R^qf_*(j_!\mathbb Z/n)$ is finite locally constant for every $q$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 75.5 (tag 0GJ7), p. 133. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L), p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_0e.Def_WeilConjectures_HigherDirectImage_CurveRqLccMainHeavy2
import Definitions.hex_94.hex_39.Def_WeilConjectures_P1Proper_JShriekHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero for relative curves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.P1Proper.ElemFib

variable {A : Type} [CommRing A] (D : ElemFibData A)
  [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

include K in

theorem isFiniteLocallyConstant_shriek_zmod (n : ℕ) [NeZero n]
    (hn : IsUnit (n : A)) {Z : Scheme.{0}} (i : Z ⟶ D.X) [IsClosedImmersion i]
    [IsFinite (i ≫ D.f)] [AlgebraicGeometry.Etale (i ≫ D.f)] (q : ℕ) :
    IsFiniteLocallyConstant ((higherDirectImage D.f q).obj
      ((shriek (jCompl i)).obj (const _ (zmodAb.{0} n)))) :=
  P1Proper.JShriek.isFiniteLocallyConstant_higherDirectImage_shriek_const D.f i (zmodAb.{0} n)
    (rqLcc_const_zmod D K n hn) q

end WeilConjectures.HigherDirectImage.Curve


