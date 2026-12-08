-- Prove2me | solution 3 for GlobalTheory.SignedHC.example_discrete_parameter
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:07.354297+00:00
-- url     : https://prove2.me/submissions/b8963f03-21cf-4ac8-8082-04dac18c2ad1

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
theorem solution : exGrid.parD0 = {(2, true), (1, true), (0, true), (-1, true), (-7, false)} := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold exGrid.parD0; try unfold true; try unfold false; first | rfl | ring | abel | norm_num | simp_all | grind)
