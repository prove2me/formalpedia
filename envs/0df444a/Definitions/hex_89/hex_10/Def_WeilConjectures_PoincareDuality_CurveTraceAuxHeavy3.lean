-- Prove2me | Definitions.hex_89.hex_10.Def_WeilConjectures_PoincareDuality_CurveTraceAuxHeavy3
-- name    : WeilConjectures_PoincareDuality_CurveTraceAuxHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:30:48.200173+00:00
-- url     : https://prove2.me/theorems/89103505-b369-5cb3-a73a-1eaaace13267
-- title:
--   Degree-two cohomology of a curve with divisible coefficients
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $j:U\to X$ the open complement of a closed subscheme $Z$, $\ell$ a prime invertible in $K$ and $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$. `H2qShEquiv`: $H^2(X,\mathbb Q_\ell/\mathbb Z_\ell)\cong\mathbb Q_\ell/\mathbb Z_\ell$, as the colimit of $H^2(X,\Lambda_\nu)\cong\Lambda_\nu$.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, construction of the trace for curves, pp. 136–137 (PDF pp. 152–153): H²(X, μ_n) ≅ ℤ/n through the Kummer sequence, and for a non-complete curve through its smooth compactification. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_af.hex_30.Def_WeilConjectures_PoincareDuality_CurveTraceAuxHeavy1
import Definitions.hex_3d.hex_08.Def_WeilConjectures_PoincareDuality_CurveTraceAuxHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Degree-two cohomology of a curve with divisible coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.CurveTr

open WeilConjectures.Etale WeilConjectures.TraceFormula.Assembly WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable (X : Scheme.{0})

section Curve

variable {K : Type} [Field K] [IsAlgClosed K] {Cb : Scheme.{0}} [IsIntegral Cb]
  (c : Cb ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  {ℓ} (hℓ : (ℓ : K) ≠ 0)
  {ζ : ℕ → K} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1))) (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)

include hζℓ in

/-- `H²(X, ℚ_ℓ/ℤ_ℓ) ≅ ℚ_ℓ/ℤ_ℓ` for a smooth proper curve. -/
def H2qShEquiv : (qSh ℓ Cb).H 2 ≃+ QlZl ℓ :=
  have := isNoetherian_curve c
  haveI := preserves_H ℓ Cb 2
  (((isColimitOfPreserves (Hq Cb 2)
    (isColimitQSh ℓ Cb)).coconePointsIsoOfNatIso (isColimitQ ℓ)
      (wIso c hℓ hζ hζℓ)).addCommGroupIsoToAddEquiv).trans AddEquiv.ulift

end Curve

end WeilConjectures.PoincareDuality.CurveTr


