-- Prove2me | Definitions.hex_34.hex_29.Def_WeilConjectures_HigherDirectImage_CurveR2Data
-- name    : WeilConjectures_HigherDirectImage_CurveR2Data
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:17:27.035151+00:00
-- url     : https://prove2.me/theorems/34292e24-0002-54a7-a457-c3860e98f50a
-- title:
--   The closed fibre is nonempty
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. The file registers the instance that $X_{0}$ is nonempty.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_f0.Def_WeilConjectures_HigherDirectImage_CurveGenus
import Definitions.hex_3b.hex_ee.Def_WeilConjectures_HigherDirectImage_CurveR2
import Definitions.hex_5f.hex_85.Def_WeilConjectures_HigherDirectImage_CurveSecBC
import Definitions.hex_9d.hex_74.Def_WeilConjectures_HigherDirectImage_CurveSecLocalEq
import Definitions.hex_38.hex_5d.Def_WeilConjectures_HigherDirectImage_CurveSepPoint

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The closed fibre is nonempty -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

section Point

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- The closed fibre is nonempty. Registered as an instance. -/
instance nonempty_X0 : Nonempty (X0 D s) := ⟨gbar D s (Nonempty.some inferInstance)⟩

end Point

variable {D} {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

end WeilConjectures.HigherDirectImage.Curve


