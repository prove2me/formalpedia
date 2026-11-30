-- Prove2me | solution 1 for QseriesFormalization.Ch10.norm_epsMul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:54:56.182852+00:00
-- url     : https://prove2.me/submissions/b9b481be-6916-4a26-8d88-4f209cd71e39

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Theorems.hex_e6.hex_10.Thm_QseriesFormalization_Ch10_epsMul_eq_mul
import Theorems.hex_e0.hex_6d.Thm_QseriesFormalization_Ch10_PhiInt_norm_eps


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (x : PhiInt) : PhiInt.norm (epsMul x) = PhiInt.norm x := by
  rw [epsMul_eq_mul, PhiInt.norm_mul, PhiInt.norm_eps, one_mul]
end QseriesFormalization.Ch10
