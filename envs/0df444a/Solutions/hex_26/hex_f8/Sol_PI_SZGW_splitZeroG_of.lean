-- Prove2me | solution 1 for PI.SZGW.splitZeroG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:59.133145+00:00
-- url     : https://prove2.me/submissions/9f4bd7f8-25e4-4a8e-b177-01115355607a

import Definitions.hex_4b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_ZcFacts
import Definitions.hex_23.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_SplitZeroGBd
import Theorems.hex_f2.hex_57.Thm_PI_SZGW_splitZeroG_bd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.SZGW
open PI.BeDiagZp PI.BeDiagZp.Asm PI.BeDiagZp.ContPf
namespace PI.SZGW
theorem _root_.solution (hZS : ZpSimeq) (hZI : ZpInt) (hZC : ZcFacts) : PI.SplitZeroG.SplitZeroG := by
  intro p _ l ex ph _ hex hlex _ S hp2 _ _ hgrp hconj hbi hphi hα
  obtain ⟨α, hαS, a, b, hab, hu⟩ := hα
  have hc : Simeq (be l ex ph (mulBy l ex (zc a) (Xv 0)) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p])
      (be l ex ph (Xv 0) (mulBy l ex (zc b) (Xv 1))) := by
    have h := hconj α hαS
    rw [hab] at h
    exact h
  exact splitZeroG_bd hZS hZI hZC hex hlex hp2 hgrp hbi hphi a b hu hc
end PI.SZGW
