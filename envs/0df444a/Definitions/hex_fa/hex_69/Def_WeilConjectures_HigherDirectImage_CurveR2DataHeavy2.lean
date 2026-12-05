-- Prove2me | Definitions.hex_fa.hex_69.Def_WeilConjectures_HigherDirectImage_CurveR2DataHeavy2
-- name    : WeilConjectures_HigherDirectImage_CurveR2DataHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:29:24.363579+00:00
-- url     : https://prove2.me/theorems/fa69f703-a4d6-5ea7-9e01-b571610b0a18
-- title:
--   Existence of the degree-two data
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. For every specialization $\alpha$, `R2Data D α` is nonempty.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_76.Def_WeilConjectures_HigherDirectImage_CurveR2DataHeavy1
import Definitions.hex_68.hex_c9.Def_WeilConjectures_HigherDirectImage_CurveSecMainHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Existence of the degree-two data -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

variable {D} {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

theorem nonempty_r2Data : Nonempty (R2Data D α) := by
  obtain ⟨σ, hσ⟩ := exists_section_fO D s
  obtain ⟨V, -, -, f, -, hUV, ht, hY⟩ := exists_secLocalEq_interface (R := OSh s) hσ
  obtain ⟨-, x, hxV, hxU, hord, ht'⟩ := hY _ (ptT α) _ (gT D α) (cbar D t) (isPullback_gT D α)
  exact ⟨⟨_, V, hUV, V.topIso.inv f, ht, ht', x, hxV, hxU, hord⟩⟩

end WeilConjectures.HigherDirectImage.Curve


