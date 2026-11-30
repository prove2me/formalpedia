-- Prove2me | solution 2 for ColomboGeneralK2.Odd.knotAt_eq_iff_between
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:48:35.654635+00:00
-- url     : https://prove2.me/submissions/fb82c7d9-7721-4994-aaf8-ec954e3fb299

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
import Theorems.hex_33.hex_9a.Thm_ColomboGeneralK2_Odd_knotAt_eq_of_between
import Theorems.hex_25.hex_81.Thm_ColomboGeneralK2_Odd_knotAt_eq_ge_insertPos
import Theorems.hex_40.hex_bc.Thm_ColomboGeneralK2_Odd_knotAt_eq_lt_add

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {j : Nat} (hjn : j < n) :
    knotAt K j = τ ↔ insertPos K τ ≤ j ∧ j < insertPos K τ + eqCount K τ := by
  constructor
  · intro hjτ
    exact ⟨knotAt_eq_ge_insertPos hK τ hjn hjτ, knotAt_eq_lt_add hK τ hjn hjτ⟩
  · intro h
    exact knotAt_eq_of_between hK τ h.1 h.2 hjn
end ColomboGeneralK2.Odd
