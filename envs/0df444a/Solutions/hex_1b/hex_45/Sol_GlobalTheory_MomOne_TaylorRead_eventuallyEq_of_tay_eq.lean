-- Prove2me | solution 1 for GlobalTheory.MomOne.TaylorRead.eventuallyEq_of_tay_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:40:14.245881+00:00
-- url     : https://prove2.me/submissions/bae95ba1-a022-416c-b998-c6dc2f8a4eb5

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TaylorRead
namespace GlobalTheory.MomOne.TaylorRead
theorem _root_.solution {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (h : tay F = tay G) : F =ᶠ[𝓝 0] G := by
  have hd : ∀ n, iteratedDeriv n F 0 = iteratedDeriv n G 0 := by
    intro n
    have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have := congrArg (coeff n) h
    simp only [tay, coeff_mk] at this
    exact (div_left_inj' h1).mp this
  have hs : AnalyticAt ℂ (F - G) 0 := hF.sub hG
  have htop : analyticOrderAt (F - G) 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hs]
    intro i _
    rw [iteratedDeriv_sub hF.contDiffAt hG.contDiffAt, hd, sub_self]
  filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz
  exact sub_eq_zero.mp hz
end GlobalTheory.MomOne.TaylorRead
