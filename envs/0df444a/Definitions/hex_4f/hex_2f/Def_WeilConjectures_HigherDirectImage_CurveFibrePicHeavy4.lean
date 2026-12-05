-- Prove2me | Definitions.hex_4f.hex_2f.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy4
-- name    : WeilConjectures_HigherDirectImage_CurveFibrePicHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:13:21.044386+00:00
-- url     : https://prove2.me/theorems/4f2ff3e5-ec5c-52ac-ace4-67f447d94735
-- title:
--   Finiteness in degree two
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. `FiniteFibreHyp q`: $H^q(X_{0,\bar s},\mathbb Z/n)$ is finite at every geometric point; `SpFibreHyp q`: `closedSp α` is bijective on $H^q(-,\mathbb Z/n)$ for every specialization $\alpha$. $\#H^2(X_0,\mathbb Z/n)=n$; hence `FiniteFibreHyp 2`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ), p. 111. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 45.2 (tag 04DZ), p. 65. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 45.4 (tag 03SI), topological invariance of étale cohomology, p. 67. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c0.hex_73.Def_WeilConjectures_HigherDirectImage_CurveFibreCohHeavy1
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finiteness in degree two -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale AlgebraicCurve

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

section Curve

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

end Curve

variable {A : Type} [CommRing A] (D : ElemFibData A)
  [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

section Point

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

theorem natCard_fibre_two (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) :
    Nat.card (Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _)) (coeff0 D s n) 2) =
      n := by
  rw [Nat.card_congr ((fibreHEquiv D s n hn 2).trans
    (H2muEquivZMod (cbar D s) n (natCast_ne_zero_bar s n hn))).toEquiv, Nat.card_zmod]

end Point

theorem finiteFibreHyp_two (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) : FiniteFibreHyp D n 2 :=
  fun Ω _ _ s ↦ Nat.finite_of_card_ne_zero (by rw [natCard_fibre_two D s n hn]; exact NeZero.ne n)

end WeilConjectures.HigherDirectImage.Curve


