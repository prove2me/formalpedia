-- Prove2me | solution 2 for ColomboGeneralK2.Odd.boehm_E2_algB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:37:53.661854+00:00
-- url     : https://prove2.me/submissions/fc6c3dfd-4356-444e-88a5-1e90b9c7d418

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution (A B C D τ x : ℝ) (hCA : C - A ≠ 0) (hCB : C - B ≠ 0) (hDB : D - B ≠ 0) :
    (x - A) / (C - A) * ((C - τ) / (C - B)) + (D - x) / (D - B) * ((τ - B) / (C - B)) =
      (τ - A) / (C - A) * ((C - x) / (C - B)) + (D - τ) / (D - B) * ((x - B) / (C - B)) := by
  field_simp [hCA, hCB, hDB]
  ring
end ColomboGeneralK2.Odd
