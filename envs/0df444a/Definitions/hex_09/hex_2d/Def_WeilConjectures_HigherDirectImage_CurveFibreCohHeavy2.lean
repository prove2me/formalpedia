-- Prove2me | Definitions.hex_09.hex_2d.Def_WeilConjectures_HigherDirectImage_CurveFibreCohHeavy2
-- name    : WeilConjectures_HigherDirectImage_CurveFibreCohHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:11:49.511122+00:00
-- url     : https://prove2.me/theorems/092d6e04-cef0-593d-96c6-176d3bbd8fab
-- title:
--   Vanishing in degrees at least three
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. `FiniteFibreHyp q`: $H^q(X_{0,\bar s},\mathbb Z/n)$ is finite at every geometric point; `SpFibreHyp q`: `closedSp α` is bijective on $H^q(-,\mathbb Z/n)$ for every specialization $\alpha$. $H^q(X_0,\mathbb Z/n)=0$ for $q\ge3$; hence `FiniteFibreHyp q` for $q\ge3$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.11 (tag 03RT), p. 156. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_92.hex_13.Def_WeilConjectures_Etale_CurveCohomologyHeavy1
import Definitions.hex_c0.hex_73.Def_WeilConjectures_HigherDirectImage_CurveFibreCohHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing in degrees at least three -/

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

theorem subsingleton_fibre_ge_three (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) (m : ℕ) :
    Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _))
      (coeff0 D s n) (m + 3)) := by
  have := subsingleton_H_mu (cbar D s) n (natCast_ne_zero_bar s n hn) m
  exact (fibreHEquiv D s n hn (m + 3)).toEquiv.subsingleton

omit [IsSepClosed Ω] in
variable (Ω) in
lemma subsingleton_fibre_ge_three' (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) (q : ℕ) (hq : 3 ≤ q)
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _))
      (coeff0 D s n) q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact subsingleton_fibre_ge_three D s n hn m

theorem finiteFibreHyp_ge_three (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) (q : ℕ) (hq : 3 ≤ q) :
    FiniteFibreHyp D n q := fun Ω _ _ s ↦
  have := subsingleton_fibre_ge_three' D Ω n hn q hq s
  Finite.of_subsingleton

end Smooth

end WeilConjectures.HigherDirectImage.Curve


