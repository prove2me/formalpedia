-- Prove2me | Definitions.hex_c0.hex_73.Def_WeilConjectures_HigherDirectImage_CurveFibreCohHeavy1
-- name    : WeilConjectures_HigherDirectImage_CurveFibreCohHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:10:28.218601+00:00
-- url     : https://prove2.me/theorems/c073e6a8-da51-5a4b-996c-30e3ca23f589
-- title:
--   $H^q(X_0,\mathbb Z/n)\cong H^q(\bar X_0,\mu_n)$
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. `fibreHEquiv`: $H^q(X_0,\mathbb Z/n)\cong H^q(\bar X_0,\mu_n)$ for $n$ invertible on $A$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 45.2 (tag 04DZ), p. 65. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 45.4 (tag 03SI), topological invariance of étale cohomology, p. 67. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 28.1 (tag 03PL), Kummer sequence, p. 31. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_11.Def_WeilConjectures_HigherDirectImage_CurveFibreHeavy
import Definitions.hex_37.hex_d4.Def_WeilConjectures_HigherDirectImage_CurveFibreCoh

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^q(X_0,\mathbb Z/n)\cong H^q(\bar X_0,\mu_n)$ -/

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

/-- `H^q(X_0, ℤ/n) ≃ H^q(X̄_0, μ_n)`. -/
def fibreHEquiv (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) (q : ℕ) :
    Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _)) (coeff0 D s n) q ≃+
      (mu (X0bar D s) n).H q :=
  (resBarEquiv D s (coeff0 D s n) q).trans <|
    (extIsoEquiv (coeffBarIso D s n) q).trans <|
      (extIsoEquiv (constIsoMu (cbar D s) n (exists_primitiveRoot_bar s n hn).choose_spec) q).trans
        (extTopEquiv _ q)

end Smooth

end WeilConjectures.HigherDirectImage.Curve


