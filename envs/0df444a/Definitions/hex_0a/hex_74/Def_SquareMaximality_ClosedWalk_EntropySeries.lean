-- Prove2me | Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
-- name    : SquareMaximality_ClosedWalk_EntropySeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T13:12:28.936211+00:00
-- url     : https://prove2.me/theorems/0a74aee0-6cb0-55af-8033-036eb9128620
-- title:
--   Entropy Series
-- statement:
--   Definitions and structural lemmas for Entropy Series, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
noncomputable def normalizedCentralBinom (n : ℕ) : ℝ :=
  (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n
noncomputable def centralLogTerm (n : ℕ) : ℝ :=
  normalizedCentralBinom (n + 1) / (n + 1 : ℝ)
noncomputable def sineLogTerm (n : ℕ) (θ : ℝ) : ℝ :=
  centralLogTerm n * Real.sin θ ^ (2 * (n + 1))
noncomputable def arctanLogProduct (u : ℝ) : ℝ :=
  Real.arctan u * Real.log u
noncomputable def arctanLogDerivative (u : ℝ) : ℝ :=
  Real.arctan u / u + Real.log u / (1 + u ^ 2)
end ClosedWalk
end SquareMaximality


