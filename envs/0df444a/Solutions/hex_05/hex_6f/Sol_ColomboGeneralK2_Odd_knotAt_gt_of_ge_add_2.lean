-- Prove2me | solution 2 for ColomboGeneralK2.Odd.knotAt_gt_of_ge_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:40:22.747739+00:00
-- url     : https://prove2.me/submissions/fed467ec-1250-4afc-b624-de102e72493f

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
import Theorems.hex_40.hex_bc.Thm_ColomboGeneralK2_Odd_knotAt_eq_lt_add
import Theorems.hex_9b.hex_e1.Thm_ColomboGeneralK2_Odd_insertPos_ge_of_le
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt



set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {j : Nat} (hjn : j < n)
    (hpq : insertPos K τ + eqCount K τ ≤ j) : τ < knotAt K j := by
  have hne : knotAt K j ≠ τ := by
    intro hjτ
    have hlt : j < insertPos K τ + eqCount K τ := knotAt_eq_lt_add hK τ hjn hjτ
    exact (not_lt_of_ge hpq) hlt
  have hge : τ ≤ knotAt K j := by
    rw [knotAt_lt K j hjn]
    exact insertPos_ge_of_le hK τ (i := ⟨j, hjn⟩)
      (le_trans (Nat.le_add_right (insertPos K τ) (eqCount K τ)) hpq)
  exact lt_of_le_of_ne hge hne.symm
end ColomboGeneralK2.Odd
