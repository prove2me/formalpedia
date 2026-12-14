-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatPrimeDense_continuous_aeval_9170a0851d8e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:57.765309+00:00
-- url     : https://prove2.me/submissions/47b3a37e-0e12-4797-afd1-9c21edd60ae9

import Mathlib
import Definitions.hex_e1.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatPrimeDense
import Definitions.hex_fb.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFiniteSeparatingModel
import Definitions.hex_90.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRootsNear
import Definitions.hex_3d.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRootsBounded
import Definitions.hex_d9.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPolyNonvanishDense
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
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
open MvPolynomial Filter Topology
theorem solution {σ : Type} (g : MvPolynomial σ ℚ) :
    Continuous fun z : σ → ℂ => aeval z g := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold aeval; first | fun_prop | continuity | measurability | simp_all | aesop)
