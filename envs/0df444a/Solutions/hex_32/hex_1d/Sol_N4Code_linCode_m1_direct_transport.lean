-- Prove2me | solution 1 for N4Code.linCode_m1_direct_transport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:28.521749+00:00
-- url     : https://prove2.me/submissions/2330efc7-3cf3-4ed2-be51-363987dd241e

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_d5.hex_58.Thm_N4Code_universalStrictBetter_of_equiv_left
import Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left
import Theorems.hex_fd.hex_3a.Thm_N4Code_universalStrictBetter_of_cast
import Theorems.hex_d1.hex_6b.Thm_N4Code_equivalent_of_cast
import Theorems.hex_6f.hex_ce.Thm_N4Code_equivalent_refl
import Theorems.hex_88.hex_35.Thm_N4Code_equivalent_symm
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n a b c : ℕ} (_ha : 1 ≤ a) (hsum : a + b + c = n)
    (hsum' : (a - 1) + (b + 1) + c = n)
    (h : UniversalStrictBetter
      (cast (congrArg Code (by omega : (a - 1) + (b + 1) + c = a + b + c))
        (linearCode (a - 1) (b + 1) c))
      (linearCode a b c)) :
    UniversalStrictBetter (linCode (a - 1) (b + 1) c hsum') (linCode a b c hsum) := by
  have h1' : UniversalStrictBetter
      (cast (congrArg Code (by omega : (a - 1) + (b + 1) + c = n))
        (linearCode (a - 1) (b + 1) c))
      (cast (congrArg Code (by omega : a + b + c = n)) (linearCode a b c)) := by
    simpa using (universalStrictBetter_of_cast (by omega : a + b + c = n) h)
  have e1 : Equivalent (linCode (a - 1) (b + 1) c hsum')
      (cast (congrArg Code (by omega : (a - 1) + (b + 1) + c = n))
        (linearCode (a - 1) (b + 1) c)) := by
    have e0 : Equivalent
        (linearCode (a - 1) (b + 1) c)
        (linearCode (a - 1) (b + 1) c) := equivalent_refl _
    have e1' := equivalent_of_cast (by omega : (a - 1) + (b + 1) + c = n) e0
    simpa [linCode] using e1'
  have e2 : Equivalent (linCode a b c hsum)
      (cast (congrArg Code (by omega : a + b + c = n)) (linearCode a b c)) := by
    have e0 : Equivalent (linearCode a b c) (linearCode a b c) := equivalent_refl _
    have e1' := equivalent_of_cast (by omega : a + b + c = n) e0
    simpa [linCode, hsum] using e1'
  exact universalStrictBetter_of_eq_left
    (universalStrictBetter_of_equiv_left (equivalent_symm e1) h1')
    (universalEqual_of_equivalent
      (cast (congrArg Code (by omega : a + b + c = n)) (linearCode a b c))
      (linCode a b c hsum)
      (equivalent_symm e2))
end N4Code
