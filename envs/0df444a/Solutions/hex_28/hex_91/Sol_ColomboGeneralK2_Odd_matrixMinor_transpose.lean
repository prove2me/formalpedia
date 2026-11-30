-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_transpose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:46:12.94057+00:00
-- url     : https://prove2.me/submissions/4e6bf963-cc58-44e7-8f71-4b5677cdde0e

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {r c k : Nat}
    (A : Matrix (Fin r) (Fin c) ℝ)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c) :
    matrixMinor A.transpose cols rows = matrixMinor A rows cols := by
  rw [matrixMinor, matrixMinor, ← Matrix.det_transpose]
  congr 1
end ColomboGeneralK2.Odd
