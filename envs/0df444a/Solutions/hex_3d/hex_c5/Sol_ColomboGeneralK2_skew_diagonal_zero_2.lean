-- Prove2me | solution 2 for ColomboGeneralK2.skew_diagonal_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:23:24.21815+00:00
-- url     : https://prove2.me/submissions/1137d190-7417-4c6d-91e8-922192b76cde

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare

set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (A : Matrix (Fin n) (Fin n) Real)
    (hA : ∀ i j, A j i = -A i j) (i : Fin n) : A i i = 0 := by
  have := hA i i
  linarith
end ColomboGeneralK2
