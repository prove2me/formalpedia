-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.EisTube.continuous_ker_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:51:50.040135+00:00
-- url     : https://prove2.me/submissions/6833ce43-d40f-4bf4-a5a8-921cd3987475

import Mathlib
import Definitions.hex_5a.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableExpNegSumAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
universe u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTube
theorem solution {ι : Type} [Fintype ι] (t : ι → ℝ) :
    Continuous (fun z : ι → ℂ => ker z t) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
