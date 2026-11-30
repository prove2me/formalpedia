-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.F_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:17:04.299448+00:00
-- url     : https://prove2.me/submissions/e2f4da4e-a535-403a-b19b-737011ac1b01

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts
open Formalism.MainNotions.DIV.HookProducts.HookLengthProduct
open Finset
namespace Formalism.MainNotions.DIV.HookProducts.HookLengthProduct
theorem _root_.solution (m : ℕ) (a : ℕ → ℕ) (h : a m = 0) :
    F (m + 1) a = (∏ i ∈ range m, (a i + m - a m - i)) * F m a := by
  unfold F
  rw [Finset.prod_range_succ, ← Finset.prod_mul_distrib]
  have hl : a m + (m + 1) - 1 - m = 0 := by omega
  rw [hl, Nat.factorial_zero, mul_one]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi' : i < m := Finset.mem_range.mp hi
  have e1 : a i + (m + 1) - 1 - i = (a i + m - 1 - i) + 1 := by omega
  have e2 : a i + m - a m - i = (a i + m - 1 - i) + 1 := by omega
  rw [e1, e2, Nat.factorial_succ]
end Formalism.MainNotions.DIV.HookProducts.HookLengthProduct
