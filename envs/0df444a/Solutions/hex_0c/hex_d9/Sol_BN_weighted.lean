-- Prove2me | solution 1 for BN.weighted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:05:21.178138+00:00
-- url     : https://prove2.me/submissions/aa67255f-4ef2-4d8d-bf49-5e6f43a08179

import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_45.hex_44.Def_BN_M_Main
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Theorems.hex_e5.hex_13.Thm_BN_SpectralSlice_F_le_turanFactor_mul_inner

set_option autoImplicit true
open BN
open Matrix Module WithLp Submodule
open scoped InnerProductSpace Matrix
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
variable [Nontrivial n]
namespace BN
theorem _root_.solution {G : SimpleGraph n} [DecidableRel G.Adj]
    (hB : B.IsHermitian) (hnn : ∀ i j, 0 ≤ B i j)
    (hdiag : ∀ i, B i i = 0)
    (hsupp : ∀ i j, ¬ G.Adj i j → B i j = 0) :
    F hB ≤ turanFactor G * inner B B :=
  (spectralSlice hB hnn).F_le_turanFactor_mul_inner hdiag hsupp
end BN
