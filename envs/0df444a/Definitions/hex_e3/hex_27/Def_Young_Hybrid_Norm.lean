-- Prove2me | Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
-- name    : Young_Hybrid_Norm
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:27:07.508234+00:00
-- url     : https://prove2.me/theorems/e3270a1b-088a-51b0-8fbb-a712568a0d9b
-- title:
--   Young hybrid large sieve: Norm definitions
-- statement:
--   Definitions for module `Norm` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.youngNorm`: $\Delta (Q, k, T, N)$: the least $D \ge  0$ with $YoungBound \Theta  Q k T N D$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Norm.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# The norm `Δ(Q, k, T, N)` as a number

`youngNorm Θ Q k T N` is the least `D ≥ 0` with `YoungBound Θ Q k T N D`. It exists for
`Q, T, N ≥ 1`, `k ≥ 1` by the trivial bound, and is attained (`youngBound_youngNorm`). The
monotonicity lemmas of Young's Section 2 compare `Δ` with itself, so they need it as a number.
-/

open Finset

namespace Young.Hybrid

variable {Θ : ThetaSel} {Q T N D D' : ℝ} {k : ℕ}



/-- `Δ(Q, k, T, N)`: the least `D ≥ 0` with `YoungBound Θ Q k T N D`. -/
noncomputable def youngNorm (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (T N : ℝ) : ℝ :=
  sInf {D | 0 ≤ D ∧ YoungBound Θ Q k T N D}













end Young.Hybrid


