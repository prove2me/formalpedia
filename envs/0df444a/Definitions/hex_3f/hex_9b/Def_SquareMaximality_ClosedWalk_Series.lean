-- Prove2me | Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
-- name    : SquareMaximality_ClosedWalk_Series
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:12:04.637658+00:00
-- url     : https://prove2.me/theorems/3f9b010a-b6c7-5928-b863-4b3cfc2a9c22
-- title:
--   Series
-- statement:
--   Definitions and structural lemmas for Series, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit true
namespace SquareMaximality
namespace ClosedWalk
open Filter Finset
open scoped Topology
noncomputable def centralRatio (n : ℕ) : ℝ :=
  (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n
noncomputable def boundaryCentralCoeff (n : ℕ) : ℝ :=
  centralRatio (n + 1) / (n + 1 : ℝ)
noncomputable def centralLogGenerating (t : ℝ) : ℝ :=
  ∑' n : ℕ, boundaryCentralCoeff n * t ^ (n + 1)
noncomputable def centralLogClosedForm (t : ℝ) : ℝ :=
  -2 * Real.log ((1 + Real.sqrt (1 - t)) / 2)
noncomputable def signedBoundaryCentralCoeff (n : ℕ) : ℝ :=
  boundaryCentralCoeff n * (-1 : ℝ) ^ (n + 1)
noncomputable def evenCentralLogTerm (a : ℕ) : ℝ :=
  (Nat.choose (4 * (a + 1)) (2 * (a + 1)) : ℝ) /
    ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1)))
end ClosedWalk
end SquareMaximality


