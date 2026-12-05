-- Prove2me | Definitions.hex_00.hex_0e.Def_WeilConjectures_HigherDirectImage_CurveRqLccMainHeavy2
-- name    : WeilConjectures_HigherDirectImage_CurveRqLccMainHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:08:58.108021+00:00
-- url     : https://prove2.me/theorems/000e4c64-9556-5b81-8a5a-818c1afdb380
-- title:
--   $R^qf_*\mathbb Z/n$ is finite locally constant for relative curves
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. For $A$ of finite type over a perfect field and $n$ invertible on $A$, $R^qf_*(\mathbb Z/n)$ is finite locally constant for every $q$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Curve.rqLcc_const_zmod_of_prime` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 75.5 (tag 0GJ7), p. 133. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 91.11 (tag 095T), proper base change, and its proof, p. 186–187. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_21.hex_73.Thm_WeilConjectures_HigherDirectImage_Curve_rqLcc_const_zmod_of_prime
import Definitions.hex_81.hex_2d.Def_WeilConjectures_HigherDirectImage_CurveFibreCohHeavy3
import Definitions.hex_f7.hex_16.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy3
import Definitions.hex_c5.hex_14.Def_WeilConjectures_HigherDirectImage_CurveLccHeavy4
import Definitions.hex_a0.hex_3c.Def_WeilConjectures_HigherDirectImage_CurveR2DataHeavy3
import Definitions.hex_51.hex_e4.Def_WeilConjectures_HigherDirectImage_CurveRqLccMainHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $R^qf_*\mathbb Z/n$ is finite locally constant for relative curves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.P1Proper.ElemFib

variable {A : Type} [CommRing A] (D : ElemFibData A)
  [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

include K in

theorem rqLcc_const_zmod (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) :
    P1Proper.JShriek.RqLcc D.f (const D.X (zmodAb.{0} n)) := by
  refine WeilConjectures.HigherDirectImage.Curve.rqLcc_const_zmod_of_prime D.f n fun ℓ hℓ hdvd ↦ ?_
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓA : IsUnit (ℓ : A) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) hn
  refine rqLcc_of_elemFib D ℓ K (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · rcases (by lia : q = 1 ∨ q = 2 ∨ 3 ≤ q) with rfl | rfl | h3
    · exact finiteFibreHyp_one D ℓ hℓA
    · exact finiteFibreHyp_two D ℓ hℓA
    · exact finiteFibreHyp_ge_three D ℓ hℓA q h3
  · rcases (by lia : q = 1 ∨ q = 2 ∨ 3 ≤ q) with rfl | rfl | h3
    · exact spFibreHyp_one D K ℓ hℓA
    · exact spFibreHyp_two K ℓ hℓA
    · exact spFibreHyp_ge_three D K ℓ hℓA q h3

end WeilConjectures.HigherDirectImage.Curve


