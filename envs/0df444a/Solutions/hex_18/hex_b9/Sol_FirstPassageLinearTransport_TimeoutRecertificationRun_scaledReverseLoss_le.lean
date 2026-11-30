-- Prove2me | solution 1 for FirstPassageLinearTransport.TimeoutRecertificationRun.scaledReverseLoss_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:12:39.302898+00:00
-- url     : https://prove2.me/submissions/eab6cedc-7127-4c24-9de5-2bc8bd51ff43

import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
import Definitions.hex_24.hex_54.Def_FirstPassageLinearTransport_ShrinkingBarrierRun
import Definitions.hex_08.hex_bb.Def_FirstPassageLinearTransport_RankScaledLoss
import Definitions.hex_43.hex_a3.Def_FirstPassageLinearTransport_TimeoutRun
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_TimeoutRecertificationRun_toCertifiedRankChain
import Theorems.hex_ac.hex_1f.Thm_FirstPassageLinearTransport_CertifiedRankChain_scaledReverseLoss_le
import Theorems.hex_5a.hex_f3.Thm_FirstPassageLinearTransport_MixedRecertificationRun_toCertifiedRankChain
import Theorems.hex_80.hex_0f.Thm_FirstPassageLinearTransport_RecertificationRun_toCertifiedRankChain


set_option autoImplicit true
open FirstPassageLinearTransport
noncomputable section
namespace FirstPassageLinearTransport
namespace TimeoutRecertificationRun
theorem _root_.solution
    {P : TimeoutHighRunData} {K₀ : ℝ} {rStar : ℚ}
    {L M S n elapsed q : ℕ}
    (hrStar : 0 < rStar) (hStarHi : rStar ≤ P.rHi)
    (hStarLo : (rStar : ℝ) ≤ movingLowRatio K₀ L)
    (hrun : TimeoutRecertificationRun P K₀ L M S n elapsed q) :
    scaledReverseLoss (2 ^ q) n elapsed ≤ ((q + 2 : ℕ) : ℚ) / rStar :=
  (hrun.toCertifiedRankChain hrStar hStarHi hStarLo).scaledReverseLoss_le hrStar
end TimeoutRecertificationRun
end FirstPassageLinearTransport
