-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.alpha_block_growth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:14.79796+00:00
-- url     : https://prove2.me/submissions/5b767eec-330f-4b50-a13f-4259478d30ec

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_0c.hex_0b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_strictMono_fin_add_le


set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D) (hq : 0 < W.q) (t : Fin W.q) :
    (D.alpha (W.firstLabel hq) : Nat) + (t : Nat) ≤
      (D.alpha ⟨W.c + (t : Nat), by
        have := W.cq_le
        have := t.isLt
        omega⟩ : Nat) := by
  exact FanMinorWindow.strictMono_fin_add_le D.alpha D.alpha_strictMono
    (W.firstLabel hq) (t : Nat) (by
      change W.c + (t : Nat) < m
      have := W.cq_le
      have := t.isLt
      omega)
end ColomboGeneralK2.Odd.OneFanWindow
