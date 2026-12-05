-- Prove2me | Definitions.hex_f7.hex_16.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy3
-- name    : WeilConjectures_HigherDirectImage_CurveFibrePicHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:12:39.894723+00:00
-- url     : https://prove2.me/theorems/f71608fe-d2d2-5186-b212-55f0360c8bd9
-- title:
--   Finiteness in degree one
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. `FiniteFibreHyp q`: $H^q(X_{0,\bar s},\mathbb Z/n)$ is finite at every geometric point; `SpFibreHyp q`: `closedSp α` is bijective on $H^q(-,\mathbb Z/n)$ for every specialization $\alpha$. $\#H^1(X_0,\mathbb Z/\ell)=\ell^{2g}$, $g$ the genus of $\bar X_0$; hence `FiniteFibreHyp 1` for $\ell$ prime.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ), p. 111. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 45.2 (tag 04DZ), p. 65. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 45.4 (tag 03SI), topological invariance of étale cohomology, p. 67. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c0.hex_73.Def_WeilConjectures_HigherDirectImage_CurveFibreCohHeavy1
import Definitions.hex_49.hex_4a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finiteness in degree one -/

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

theorem natCard_fibre_one (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : A)) :
    Nat.card (Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _)) (coeff0 D s ℓ) 1) =
      ℓ ^ (2 * curveGenus (cbar D s)) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  rw [Nat.card_congr (fibreHEquiv D s ℓ hℓ 1).toEquiv]
  exact natCard_H1mu (cbar D s) ℓ (natCast_ne_zero_bar s ℓ hℓ)

end Point

theorem finiteFibreHyp_one (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : A)) :
    FiniteFibreHyp D ℓ 1 :=
  fun Ω _ _ s ↦ Nat.finite_of_card_ne_zero (by
    rw [natCard_fibre_one D s ℓ hℓ]
    exact pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)

end WeilConjectures.HigherDirectImage.Curve


