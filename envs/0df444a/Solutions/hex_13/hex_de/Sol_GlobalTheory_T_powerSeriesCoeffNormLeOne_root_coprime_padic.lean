-- Prove2me | solution 1 for GlobalTheory.T.powerSeriesCoeffNormLeOne_root_coprime_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:11:16.400078+00:00
-- url     : https://prove2.me/submissions/a3cfa6e1-23d3-417d-acc2-a6d8935e05eb

import Mathlib
import Definitions.hex_2c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesCoeffNormLeOneRootCoprimePadic
import Mathlib
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_f5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesCoeffNormLeOneRootCoprimePadicStatement
import Theorems.hex_f9.hex_90.Thm_GlobalTheory_RootInt_intSer_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (N : ℕ), 0 < N → Nat.Coprime N p →
    ∀ s : PowerSeries ℂ_[p], PowerSeries.constantCoeff s = 1 →
      GlobalTheory.EvenTheta.IntSer (s ^ N) → GlobalTheory.EvenTheta.IntSer s := by
  first | exact @GlobalTheory.RootInt.intSer_root | exact GlobalTheory.RootInt.intSer_root | (intros; apply GlobalTheory.RootInt.intSer_root <;> assumption)
end _root_.GlobalTheory.T
