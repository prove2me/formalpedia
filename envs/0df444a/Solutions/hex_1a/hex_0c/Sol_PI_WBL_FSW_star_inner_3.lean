-- Prove2me | solution 3 for PI.WBL.FSW.star_inner
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:59.951585+00:00
-- url     : https://prove2.me/submissions/226dfe2f-7020-4912-a7ca-023adf09c17e

import Definitions.hex_5b.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_SmoothStep
import Definitions.hex_13.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_TrWSmulComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.FSW
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
theorem solution (x y : Wp) : star ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := by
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
  | (try unfold star; first | rfl | ring | abel | norm_num | simp_all | grind)
