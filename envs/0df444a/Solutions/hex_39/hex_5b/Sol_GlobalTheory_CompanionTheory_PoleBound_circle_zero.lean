-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PoleBound.circle_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:06:52.119478+00:00
-- url     : https://prove2.me/submissions/1c58f124-8695-42a0-a123-af71dbaf4445

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_90.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoleReality
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
open PositivityTheory.Rg.Rsw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PoleBound
namespace GlobalTheory.CompanionTheory.PoleBound
theorem _root_.solution (c : ℂ) (ε : ℝ) (hε : 0 < ε) (g : ℂ → ℂ) (hc : ContinuousOn g (closedBall c ε))
    (hd : DifferentiableOn ℂ g (ball c ε)) : (∮ z in C(c, ε), g z) = 0 :=
  Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hε.le Set.countable_empty hc
    fun _ hz => hd.differentiableAt (isOpen_ball.mem_nhds hz.1)
end GlobalTheory.CompanionTheory.PoleBound
