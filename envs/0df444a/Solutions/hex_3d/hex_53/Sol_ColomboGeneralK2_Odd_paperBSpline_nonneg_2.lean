-- Prove2me | solution 2 for ColomboGeneralK2.Odd.paperBSpline_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:48:21.779233+00:00
-- url     : https://prove2.me/submissions/22fcb774-0f87-499c-a9ba-2b11c6f3951c

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Theorems.hex_28.hex_eb.Thm_ColomboGeneralK2_Odd_splineOn_nonneg
import Theorems.hex_b4.hex_73.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mono

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m)
    (i : Fin (3 * m - 1)) (y : ℝ) : 0 ≤ paperBSpline D i y := by
  unfold paperBSpline
  letI : NeZero (4 * m - 2) := ⟨by have hm' := D.hm; omega⟩
  exact splineOn_nonneg D.openKnot_mono (i : Nat) (m - 2) y
end ColomboGeneralK2.Odd
