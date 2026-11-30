-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.prod_seamColumnScale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:44.873353+00:00
-- url     : https://prove2.me/submissions/9d5e72b4-728f-4bd8-832f-108c362b9bdd

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_c9.hex_38.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamColumnScale_eq_sign_mul_positive
section
open scoped BigOperators
open Finset Matrix Polynomial
namespace ColomboGeneralK2.Odd
noncomputable section
namespace FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
private theorem prod_fin_if_lt_const {q b : Nat} (hbq : b ≤ q) (a : ℝ) :
    (∏ t : Fin q, if (t : Nat) < b then a else 1) = a ^ b := by
  rw [← Finset.prod_filter]
  rw [Finset.prod_const]
  congr 1
  rw [Fin.card_filter_val_lt, Nat.min_eq_right hbq]
end FanMinorWindow
end
end ColomboGeneralK2.Odd
end

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D)
    (hq0 : 0 < W.q) (hq : W.q ≤ m - 1) :
    (∏ t : Fin W.q, W.seamColumnScale hq0 t) =
      (-1 : ℝ) ^ (W.b * (W.q - 1)) *
        ∏ t : Fin W.q, W.seamPositiveScale hq0 t := by
  calc
    (∏ t : Fin W.q, W.seamColumnScale hq0 t) =
        ∏ t : Fin W.q,
          ((if (t : Nat) < W.b then (-1 : ℝ) ^ (W.q - 1) else 1) *
            W.seamPositiveScale hq0 t) := by
              apply Finset.prod_congr rfl
              intro t ht
              exact W.seamColumnScale_eq_sign_mul_positive hq0 hq t
    _ = (∏ t : Fin W.q,
          if (t : Nat) < W.b then (-1 : ℝ) ^ (W.q - 1) else 1) *
          ∏ t : Fin W.q, W.seamPositiveScale hq0 t := by
            rw [Finset.prod_mul_distrib]
    _ = ((-1 : ℝ) ^ (W.q - 1)) ^ W.b *
          ∏ t : Fin W.q, W.seamPositiveScale hq0 t := by
            rw [prod_fin_if_lt_const (show W.b ≤ W.q by unfold q; omega)]
    _ = _ := by rw [← pow_mul, Nat.mul_comm]
end ColomboGeneralK2.Odd.FanMinorWindow
