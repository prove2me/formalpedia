-- Prove2me | Definitions.hex_c4.hex_7d.Def_UnstructuredDemand_Case1_v2
-- name    : UnstructuredDemand_Case1_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T16:47:39.868187+00:00
-- url     : https://prove2.me/theorems/c47d1b2e-a953-5ca3-a38e-3da568be58e4
-- title:
--   The diagnostic $LM_1$ of equation (17) for combined market-level and micro data, with the Euclidean norm
-- statement:
--   The diagnostic of equation (17) for Case 1 (market-level data combined with microdata):
--   $$LM_1=\big\|\sqrt T\,\hat H^{-1/2}\hat S\big\|_2^2,$$
--   where $\hat S$ is the score (`case1Score`), $\hat H$ is the estimated information matrix (`case1HHat`), $\hat H^{-1/2}$ is the inverse of its positive definite square root (zero by convention when $\hat H$ has no such root), and $\|\cdot\|_2$ is the Euclidean norm. When $\hat H$ is positive definite this is $T\,\hat S'\hat H^{-1}\hat S$.
--
--   **Formalization Note.** `case1LM1_v2` replaces `case1LM1` of `Def_UnstructuredDemand_Case1`, which is the same expression with the sup norm of `Fin dγ → ℝ` in place of the Euclidean norm. All other objects of that file are reused unchanged.
-- source:
--   Christensen and Compiani, From Unstructured Data to Demand Counterfactuals: Theory and Practice, arXiv:2601.05374v2, equation (17), p. 15 (PDF 16); Proposition 4, p. 38 (PDF 39)

import Mathlib
import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1
import Definitions.hex_f2.hex_c2.Def_UnstructuredDemand_Asymptotics_v2

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Topology

namespace UnstructuredDemand

variable {Ω : Type*} [MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}

/-- The diagnostic `LM₁ = ‖√T Ĥ^{-1/2} Ŝ‖²` of equation (17), with the Euclidean norm:
`LM₁ = T Ŝ' Ĥ⁻¹ Ŝ` whenever `Ĥ` is positive definite.  (`case1LM1` uses the sup norm of
`Fin dγ → ℝ`.) -/
noncomputable def case1LM1_v2
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (n : ℕ) (w : Ω) : ℝ :=
  euclNorm ((Real.sqrt n) • Matrix.mulVec (matrixInvSqrt (case1HHat E n w)) (case1Score E n w)) ^ 2

end UnstructuredDemand


