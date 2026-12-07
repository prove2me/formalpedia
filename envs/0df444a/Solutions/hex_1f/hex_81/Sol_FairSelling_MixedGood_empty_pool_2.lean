-- Prove2me | solution 2 for FairSelling.MixedGood.empty_pool
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:20.642484+00:00
-- url     : https://prove2.me/submissions/7934b656-163a-4401-8984-4e227c6c8abc

import Mathlib
import Definitions.hex_ee.hex_d2.Def_RequestProject_TPSSefxPhaseImp
import Definitions.hex_f5.hex_c7.Def_RequestProject_TPSSefxMixedExample
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.MixedGood
theorem solution : (PhaseTPS.emptyPStage (Fin 3) 2).pool = Finset.univ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
