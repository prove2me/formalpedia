-- Prove2me | solution 1 for ColomboGeneralK2.Odd.MonotoneColumnIntervalSupport.entry_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:20.933719+00:00
-- url     : https://prove2.me/submissions/38ef7d30-bacb-405c-927d-d0a81a3a38ba

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
namespace MonotoneColumnIntervalSupport
theorem _root_.solution {r c : Nat}
    {A : Matrix (Fin r) (Fin c) ℝ} (S : MonotoneColumnIntervalSupport A)
    (i : Fin r) (j : Fin c) : 0 ≤ A i j := by
  by_cases hlo : S.lo j ≤ i
  · by_cases hhi : i ≤ S.hi j
    · exact (S.entry_pos i j hlo hhi).le
    · rw [S.entry_zero i j (Or.inr (lt_of_not_ge hhi))]
  · rw [S.entry_zero i j (Or.inl (lt_of_not_ge hlo))]
end MonotoneColumnIntervalSupport
end ColomboGeneralK2.Odd
