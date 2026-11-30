-- Prove2me | solution 1 for ColomboGeneralK2.Odd.fineCollocation_tn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:06.728137+00:00
-- url     : https://prove2.me/submissions/38f9a288-e56e-453d-96a5-ea6aaac05189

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
import Theorems.hex_2b.hex_4f.Thm_ColomboGeneralK2_Odd_selectorMatrix_isTotallyNonnegative
import Theorems.hex_4c.hex_0a.Thm_ColomboGeneralK2_Odd_fineSelector_strictMono
import Theorems.hex_c4.hex_ec.Thm_ColomboGeneralK2_Odd_fineCollocation_selector

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ)
    [instN : NeZero (4 * m - 2 + 2 * m * (m - 1))]
    (hx : StrictMono x) (hinside : SamplesInsideAnchors D x) :
    IsTotallyNonnegative (fineCollocation D x) := by
  have hsel := fineCollocation_selector D x hx hinside
  have hsm : StrictMono (fun r => fineSelectorVal D x r) := fineSelector_strictMono D x hx
  have hsm' : StrictMono (fineSelectorPos D x hinside) := by
    intro r s hrs
    apply Fin.lt_def.mpr
    exact hsm hrs
  have htn := selectorMatrix_isTotallyNonnegative (fineSelectorPos D x hinside) hsm'
  rw [← hsel]
  exact htn
end ColomboGeneralK2.Odd
