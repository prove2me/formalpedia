-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamRightCommon_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:30.83839+00:00
-- url     : https://prove2.me/submissions/682f591f-391f-4358-8e68-25f5af4b1098

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_a1.hex_75.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamRightCommon_eq_prod_Ico
import Theorems.hex_98.hex_27.Thm_ColomboGeneralK2_Odd_FanMinorWindow_right_diagonal_supported_iff
import Theorems.hex_7b.hex_85.Thm_ColomboGeneralK2_Odd_TwoFanData_z_lt_openKnot_of_mergeOpenIndex_lt


set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D) (hq0 : 0 < W.q)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) (t : Fin W.b) :
    0 < W.seamRightCommon hq0
      (D.u ⟨W.c + (t : Nat), by
        have := W.cb_le
        have := t.isLt
        omega⟩) := by
  let j : Fin m := ⟨W.c + (t : Nat), by
    have := W.cb_le
    have := t.isLt
    omega⟩
  change 0 < W.seamRightCommon hq0 (D.u j)
  rw [W.seamRightCommon_eq_prod_Ico hq0]
  apply Finset.prod_pos
  intro h hh
  rw [sub_pos]
  unfold seamKnot
  have hdiag := (W.right_diagonal_supported_iff t).mp
    (hsupp (Fin.natAdd W.ell t))
  have hhlo := (Finset.mem_Ico.mp hh).1
  have hhhi := (Finset.mem_Ico.mp hh).2
  have hm := D.hm
  rw [dif_pos (by
    have hrows := W.rows_le
    omega)]
  change D.z (D.beta j) < D.openKnot _
  apply D.z_lt_openKnot_of_mergeOpenIndex_lt
  change m - 1 + (D.beta j : Nat) < W.rho + (h + 1)
  change m - 1 + (D.beta j : Nat) ≤ W.rho + W.ell + (t : Nat) at hdiag
  change W.q - 1 ≤ h at hhlo
  have ht := t.isLt
  have hqeq : W.q = W.ell + W.b := rfl
  omega
end ColomboGeneralK2.Odd.FanMinorWindow
