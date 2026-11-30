-- Prove2me | solution 1 for BN.inner_adjMatrix_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:51:26.978659+00:00
-- url     : https://prove2.me/submissions/1a7d4eca-b3ed-434a-b52b-a8767c83517b

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Theorems.hex_55.hex_25.Thm_BN_inner_adjMatrix_eq_trace_mul
import Theorems.hex_cd.hex_32.Thm_BN_trace_adjMatrix_mul_self

set_option autoImplicit true
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution :
    inner (G.adjMatrix ℝ) (G.adjMatrix ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
  rw [inner_adjMatrix_eq_trace_mul, trace_adjMatrix_mul_self, ← Nat.cast_sum,
    G.sum_degrees_eq_twice_card_edges]
  exact_mod_cast rfl
end BN
