-- Prove2me | Definitions.hex_f7.hex_11.Def_WeilConjectures_HigherDirectImage_CurveFibreHeavy
-- name    : WeilConjectures_HigherDirectImage_CurveFibreHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:07:30.467167+00:00
-- url     : https://prove2.me/theorems/f711274d-190e-56f5-a526-485aad56d5c9
-- title:
--   Cohomology of the closed fibre over $\bar\kappa$
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. `resBarEquiv`: $H^q(X_0,F)\cong H^q(\bar X_0,\bar g^*F)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 45.2 (tag 04DZ), p. 65. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 45.4 (tag 03SI), topological invariance of étale cohomology, p. 67. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_19.hex_41.Def_WeilConjectures_HigherDirectImage_CurveRadIntClosureHeavy
import Definitions.hex_8f.hex_49.Def_WeilConjectures_HigherDirectImage_CurveFibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of the closed fibre over $\bar\kappa$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.GabberAffine WeilConjectures.HigherDirectImage.Res

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

section Smooth

variable [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

/-- `H^q(X_0, F) ≃ H^q(X̄_0, F|)` by restriction. -/
def resBarEquiv (F : SmallEtaleAbelianSheaf (X0 D s)) (q : ℕ) :
    Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _)) F q ≃+
      Ext (freeSheaf (smallEtaleSiteTopology (X0bar D s)) (topEtale _))
        ((smallEtalePullback (gbar D s)).obj F) q :=
  AddEquiv.ofBijective (res (gbar D s) F q) (bijective_res_algebraicClosure (c0 D s) F q)

end Smooth

end WeilConjectures.HigherDirectImage.Curve


