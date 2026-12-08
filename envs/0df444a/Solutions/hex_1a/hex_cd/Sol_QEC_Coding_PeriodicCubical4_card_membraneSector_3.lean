-- Prove2me | solution 3 for QEC.Coding.PeriodicCubical4.card_membraneSector
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:15:06.523837+00:00
-- url     : https://prove2.me/submissions/2ee2dc48-1cb8-4cc0-8086-1ea9faddd60a

import Definitions.hex_68.hex_83.Def_QEC_Coding_FourDimensionalToricCode_EnergyBarrierLowerBound
import Definitions.hex_ed.hex_6e.Def_QEC_Coding_FourDimensionalToricCode_MembraneSweep
import Definitions.hex_00.hex_45.Def_QEC_Coding_FourDimensionalToricCode_CoordinateSymmetry
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators
open PauliSymplectic StabilizerCode.LocalStabilizerHamiltonian
set_option maxHeartbeats 1000000
theorem solution : Fintype.card MembraneSector = 63 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Fintype.card; try unfold MembraneSector; first | rfl | omega | ring | norm_num | simp_all | grind)
