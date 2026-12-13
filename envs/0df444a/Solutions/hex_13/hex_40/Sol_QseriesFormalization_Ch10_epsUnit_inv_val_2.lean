-- Prove2me | solution 2 for QseriesFormalization.Ch10.epsUnit_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:27.354292+00:00
-- url     : https://prove2.me/submissions/cbc4ddc8-4a6f-4203-b984-51becd31f908

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
theorem solution : ((epsUnit⁻¹ : PhiIntˣ) : PhiInt) = PhiInt.epsInv := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold PhiInt; try unfold PhiInt.epsInv; first | rfl | simp_all | ring | omega | grind | aesop)
