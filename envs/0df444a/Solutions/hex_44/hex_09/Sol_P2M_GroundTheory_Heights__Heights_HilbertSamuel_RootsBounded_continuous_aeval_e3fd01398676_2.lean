-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RootsBounded_continuous_aeval_e3fd01398676
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:29:06.199083+00:00
-- url     : https://prove2.me/submissions/5a3583f5-036e-4458-a493-f3694998deb4

import Mathlib
import Definitions.hex_3d.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRootsBounded
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial Filter Topology NNReal
theorem solution {e : ℕ} (g : MvPolynomial (Fin e) ℚ) :
    Continuous fun y : Fin e → ℂ => aeval y g := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold aeval; first | fun_prop | continuity | measurability | simp_all | aesop)
