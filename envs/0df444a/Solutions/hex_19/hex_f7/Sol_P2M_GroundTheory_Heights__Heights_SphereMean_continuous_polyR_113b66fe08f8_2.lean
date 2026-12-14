-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_SphereMean_continuous_polyR_113b66fe08f8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:40.132814+00:00
-- url     : https://prove2.me/submissions/36631d8e-ee24-40e6-977d-782bc11e1a3b

import Mathlib
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
import Definitions.hex_3a.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SphereMeanCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Measure Set Real
noncomputable section
open GroundTheory.Heights₂.Heights.SphereMean
theorem solution (m : ℕ) : Continuous (polyR m) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold polyR; first | fun_prop | continuity | measurability | simp_all | aesop)
