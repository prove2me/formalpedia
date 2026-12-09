-- Prove2me | solution 1 for Noba2021.Bridges.discountedLedgerInfiniteHorizonLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:06:30.913926+00:00
-- url     : https://prove2.me/submissions/92b50411-2060-4982-9d8f-08a307a86641

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (w L R β J : ℝ) (Z Ln Rn Jn : ℕ → ℝ)
    (hZ : Tendsto Z atTop (𝓝 0))
    (hL : Tendsto Ln atTop (𝓝 L)) (hR : Tendsto Rn atTop (𝓝 R))
    (hJ : Tendsto Jn atTop (𝓝 J))
    (h : ∀ᶠ n in atTop, Z n-w+Ln n-β*Rn n=Jn n) :
    L-β*R-w=J := by
  have H := (((hZ.sub_const w).add hL).sub (hR.const_mul β)).congr' h
  have H' := tendsto_nhds_unique H hJ
  linarith
