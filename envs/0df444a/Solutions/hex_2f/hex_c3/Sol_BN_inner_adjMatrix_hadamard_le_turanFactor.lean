-- Prove2me | solution 1 for BN.inner_adjMatrix_hadamard_le_turanFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:19:26.368477+00:00
-- url     : https://prove2.me/submissions/25b2a4e4-5e49-40e1-85be-219978e11542

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
import Theorems.hex_17.hex_63.Thm_BN_inner_adjMatrix_hadamard_self_eq_sum_posPart_sq
import Theorems.hex_e5.hex_be.Thm_BN_gram_le


set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution {X : Matrix V V ℝ}
    (hX : ChiVec3Feasible G X) :
    inner (G.adjMatrix ℝ) (X ⊙ X) ≤ turanFactor G * inner X X := by
  rw [inner_adjMatrix_hadamard_self_eq_sum_posPart_sq hX.2.2.2]
  exact gram_le (G := G) hX.1 hX.2.1
end BN
