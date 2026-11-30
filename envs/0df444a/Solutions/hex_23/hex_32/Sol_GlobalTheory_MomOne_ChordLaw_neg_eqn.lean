-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.neg_eqn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:24:50.58255+00:00
-- url     : https://prove2.me/submissions/a9ebf1d0-1278-42f7-93fb-43c15a1de464

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChordLaw
variable {A B : Type} [CommRing A] [CommRing B]
variable {R : Type} [CommRing R] [Algebra R A]
namespace GlobalTheory.MomOne.ChordLaw
theorem _root_.solution [IsDomain A] {W : WeierstrassCurve A} {u w s t : A} (h : eqn W u w = 0)
    (hN : 1 - W.a₁ * u - W.a₃ * w ≠ 0)
    (hs : (1 - W.a₁ * u - W.a₃ * w) * s = -u) (ht : (1 - W.a₁ * u - W.a₃ * w) * t = -w) :
    eqn W s t = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 3 hN)
  set N := 1 - W.a₁ * u - W.a₃ * w with hNd
  have : N ^ 3 * eqn W s t = (N * s) ^ 3 + W.a₁ * (N * s) * (N * t) * N + W.a₂ * (N * s) ^ 2 * (N * t)
      + W.a₃ * (N * t) ^ 2 * N + W.a₄ * (N * s) * (N * t) ^ 2 + W.a₆ * (N * t) ^ 3 - (N * t) * N ^ 2 := by
    simp only [eqn]; ring
  rw [this, hs, ht, hNd]
  simp only [eqn] at h
  linear_combination -h
end GlobalTheory.MomOne.ChordLaw
