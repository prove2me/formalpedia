-- Prove2me | Definitions.hex_52.hex_e3.Def_DSubmissionAdaptiveNativeOptimalCoefficientNumerics2
-- name    : DSubmissionAdaptiveNativeOptimalCoefficientNumerics2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:44:24.139868+00:00
-- url     : https://prove2.me/theorems/52e3c7e5-876e-548f-8c23-b97fe1bf17a9
-- title:
--   D module Submission.AdaptiveNative.OptimalCoefficientNumerics
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_10.hex_6f.Def_DSubmissionAdaptiveNativeLinearMiddleOptimalEnvelope3
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! Exact rational gap certificate for the best upper coefficient under the
verifier's 40-digit reduced numerator/denominator cap. The logarithm bound uses a finite rational series and a geometric tail. -/
namespace AdaptiveDFT.OptimalCoefficientNumerics
open Finset
noncomputable section

def logUpper : ℝ :=
  (10986122886681096913952452369225257046474905578227494517346943336374942932186089668736157548137320888 : ℝ) / 10^100

def rootUpper : ℝ :=
  (8164965809277260327324280249019637973219824935522233761442308557503201258191050088466198110348800783 : ℝ) / 10^100

def axisUpper : ℝ :=
  (12102959906117234270461895157424395248436911266545671400747222159447600333708232916321716248956555683 : ℝ) / 10^100

def localCoefficient : ℝ :=
  (6595495586570192432812382660950532239130382600714532640245915364441034914408513783611817489 : ℝ) / 10^90

def upperCoefficient : ℝ :=
  (5210722708630210502952804499851418771201 : ℝ) / 790042634436801239517618397987980435415

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option exponentiation.threshold 512 in
theorem log_three_lt : Real.log 3 < logUpper := by
  have h := Real.log_div_le_sum_range_add (x := (1/2 : ℝ)) (by norm_num) (by norm_num) 200
  rw [show (1+(1/2:ℝ))/(1-1/2)=3 by norm_num] at h
  have hs : (2:ℝ) *
      ((∑ i ∈ range 200, (1/2:ℝ)^(2*i+1)/(2*(i:ℝ)+1)) +
        (1/2:ℝ)^(2*200+1)/(1-(1/2:ℝ)^2)) < logUpper := by
    norm_num [logUpper, Finset.sum_range_succ]
  linarith only [h,hs]

theorem axis_lt : 2*Real.sqrt (Real.log 3/3)<axisUpper := by
  have h : Real.sqrt (Real.log 3/3)<axisUpper/2 := by
    apply (Real.sqrt_lt' (by norm_num [axisUpper])).2
    have hnum : logUpper/3 < (axisUpper/2)^2 := by norm_num [logUpper,axisUpper]
    linarith only [log_three_lt,hnum]
  linarith

theorem root_lt : Real.sqrt (2/3:ℝ)<rootUpper :=
  (Real.sqrt_lt' (by norm_num [rootUpper])).2 (by norm_num [rootUpper])

theorem setup_lt : (5/8:ℝ)<localCoefficient := by norm_num [localCoefficient]

theorem local_lt_upper : localCoefficient<upperCoefficient := by
  norm_num [localCoefficient,upperCoefficient]

theorem gap : 2*Real.sqrt (Real.log 3/3) <
    localCoefficient*(1-Real.sqrt (2/3:ℝ)) := by
  have hC : 0<localCoefficient := by norm_num [localCoefficient]
  have h := mul_lt_mul_of_pos_left root_lt hC
  have hn : axisUpper+localCoefficient*rootUpper<localCoefficient := by
    norm_num [axisUpper,localCoefficient,rootUpper]
  nlinarith only [axis_lt,h,hn]

end
end AdaptiveDFT.OptimalCoefficientNumerics


