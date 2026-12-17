-- Prove2me | Definitions.hex_98.hex_e3.Def_Young_Hybrid_DualLimit
-- name    : Young_Hybrid_DualLimit
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:54:17.826439+00:00
-- url     : https://prove2.me/theorems/98e315e3-f032-55da-9179-167a28555cf3
-- title:
--   Young hybrid large sieve: DualLimit definitions
-- statement:
--   Definitions for module `DualLimit` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.cutoff`: A continuous cutoff, $0$ outside $dyadic T$ and $1$ on $T/2 + 1/(n+1) \le  |t| \le  T - 1/(n+1)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualLimit.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_b0.hex_fa.Def_Young_Hybrid_SideYoung
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# From compactly supported coefficients to the dual bound (Theorem 1.5, stage E2)

`DualBound` asks for `Σ_x |Σ ∫_{dyadic T} β Λ|² ≤ D Σ ∫_{dyadic T} |β|²` for continuous `β`, while
the bilinear calculus works with continuous, compactly supported `β` (`SideSieve`).
`dualBound_of_sideSieve`: a side sieve on `dyadic T` gives the dual bound.
The proof multiplies `β` by continuous cutoffs `h_n`, supported in `dyadic T`, with
`h_n → 1_{dyadic T}` away from the four boundary points, and uses dominated convergence.
-/

open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace Young.Hybrid

/-- A continuous cutoff, `0` outside `dyadic T` and `1` on `T/2 + 1/(n+1) ≤ |t| ≤ T - 1/(n+1)`. -/
noncomputable def cutoff (T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (min ((n + 1) * (|t| - T / 2)) ((n + 1) * (T - |t|))))

















variable {k : ℕ}



end Young.Hybrid


