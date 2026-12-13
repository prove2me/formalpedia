-- Prove2me | Definitions.hex_64.hex_4b.Def_EH_LFunctionStrip
-- name    : EH_LFunctionStrip
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:12:00.246517+00:00
-- url     : https://prove2.me/theorems/644bf099-1109-5381-9dc7-9c5cad2735f2
-- title:
--   The partial-summation series for periodic L-functions
-- statement:
--   For $\Phi : \mathbb{Z}/q \to \mathbb{C}$ defines the partial sums $S(n) = \sum_{m=1}^{n}\Phi(m)$ (`periodicSum`), the differences $n^{-s} - (n+1)^{-s}$ (`cpowDiff`), and the series
--   $$\sum_{n \ge 1} S(n)\big(n^{-s} - (n+1)^{-s}\big)$$
--   (`stripSeries`), which represents $L(s, \Phi)$ for $\operatorname{Re} s > 0$ when $\sum_i \Phi(i) = 0$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LFunctionStrip.lean

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds

open Finset Filter Topology

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- `S(n) = ∑_{1 ≤ m ≤ n} Φ(m)`. -/
noncomputable def periodicSum (Φ : ZMod q → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Ico 1 (n + 1), Φ (m : ZMod q)

/-- `n^{-s} − (n + 1)^{-s}`. -/
noncomputable def cpowDiff (n : ℕ) (s : ℂ) : ℂ := (n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)

/-- The series `∑_{n ≥ 1} S(n) (n^{-s} − (n + 1)^{-s})`. -/
noncomputable def stripSeries (Φ : ZMod q → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, periodicSum Φ (n + 1) * cpowDiff (n + 1) s

end ElliottHalberstam


