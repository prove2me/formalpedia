-- Prove2me | Definitions.hex_9a.hex_6a.Def_Chemotaxis_Paper1_WholeLineChiPosEquilibriumDescent
-- name    : Chemotaxis_Paper1_WholeLineChiPosEquilibriumDescent
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:27:37.582382+00:00
-- url     : https://prove2.me/theorems/9a6a190c-09ba-50ec-baa6-199956c22f8a
-- title:
--   Exponential ceiling profile and its restart values
-- statement:
--   Let $M_*$ be the selected equilibrium ceiling, $\mu$ the supercritical decay rate, and $h$ the canonical whole-line restart interval associated with the parameters and bounded uniformly continuous initial data $u_0$. For real $C,t$ and $n\in\mathbb N$, define
--   $$
--   B_C(t)=M_*+(C-M_*)e^{-\mu t},\qquad B_{C,n}=B_C(nh).
--   $$
--
--   The first profile gives the continuous-time relaxation toward the equilibrium ceiling. The second records the same profile at the canonical restart times.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosEquilibriumDescent.lean, lines 22-722, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_fa.hex_3d.Def_Chemotaxis_Paper1_WholeLineCauchyCanonicalSegments
import Definitions.hex_21.hex_55.Def_Chemotaxis_Paper1_WholeLineChiPosEquilibriumRoot
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The relaxing ceiling based at the exact positive-sensitivity equilibrium. -/
def wholeLineCauchyChiPosEquilibriumDescent
    (p : CMParams) (C t : ℝ) : ℝ :=
  chiPosEquilibriumCeiling p +
    (C - chiPosEquilibriumCeiling p) *
      Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * t)
/-- The supercritical ceiling evaluated at the canonical restart times. -/
def wholeLineCauchyStepChiPosEquilibriumDescent
    (p : CMParams) (u₀ : WholeLineBUC) (C : ℝ) (n : ℕ) : ℝ :=
  wholeLineCauchyChiPosEquilibriumDescent p C
    ((n : ℝ) * wholeLineCauchyGlobalStep p u₀)
end Chemotaxis.Paper1
end
end


