-- Prove2me | solution 1 for QseriesFormalization.Ch10.norm_epsNatMul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:01:19.261849+00:00
-- url     : https://prove2.me/submissions/c057452d-72b2-465a-8cf4-641c4b52e423

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Theorems.hex_21.hex_65.Thm_QseriesFormalization_Ch10_norm_epsMul

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (n : Nat) (x : PhiInt) :
    PhiInt.norm (epsNatMul n x) = PhiInt.norm x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [epsNatMul, norm_epsMul, ih]
end QseriesFormalization.Ch10
