-- Prove2me | solution 2 for BN.adjMatrix_hadamard_posPart_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:17:32.859604+00:00
-- url     : https://prove2.me/submissions/dcfb79d2-752b-4785-85af-5793582767a7

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution (X : Matrix V V ℝ) (i : V) :
    (G.adjMatrix ℝ ⊙ posPart X) i i = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
