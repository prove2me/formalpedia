-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_KThetaMean_continuous_exp_qf_add_4a3dae30bfe7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:29:16.091479+00:00
-- url     : https://prove2.me/submissions/81c9c27e-a715-48c3-89a8-7dbfa3a1da49

import Mathlib
import Definitions.hex_6f.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsTheta
import Definitions.hex_fb.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ThetaGauss
import Definitions.hex_47.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PThetaMean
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
open Matrix Real MeasureTheory
open GroundTheory.Heights₂.Heights.KThetaMean
variable {g : ℕ}
theorem solution (Y : Matrix (Fin g) (Fin g) ℝ) (c : ℝ) (a : Fin g → ℝ) :
    Continuous fun x : Fin g → ℝ => exp (-c * qf Y (x + a)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold exp; first | fun_prop | continuity | measurability | simp_all | aesop)
