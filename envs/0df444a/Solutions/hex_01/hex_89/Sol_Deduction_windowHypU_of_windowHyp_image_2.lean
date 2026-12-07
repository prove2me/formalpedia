-- Prove2me | solution 2 for Deduction.windowHypU_of_windowHyp_image
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:30:32.186084+00:00
-- url     : https://prove2.me/submissions/4434b8f1-f20c-46ed-8f16-778dbc664df0

import Definitions.hex_d9.hex_2f.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauZeroFreeCriterion
import Definitions.hex_6b.hex_aa.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_WindowHypUOfWindowHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory Set Filter Topology
noncomputable section
open Deduction
theorem solution (a b : ℝ) :
    Real.exp '' Icc a b = Icc (Real.exp a) (Real.exp b) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
