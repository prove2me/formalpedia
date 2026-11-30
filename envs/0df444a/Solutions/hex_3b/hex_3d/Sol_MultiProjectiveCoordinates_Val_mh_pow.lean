-- Prove2me | solution 1 for MultiProjectiveCoordinates.Val.mh_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:38:15.895154+00:00
-- url     : https://prove2.me/submissions/7330a42f-044c-4ef8-97d4-446b7f31a7aa

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_24.hex_91.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_AevalCoordProd
import Theorems.hex_c3.hex_8a.Thm_MultiProjectiveCoordinates_Val_mh_mul
import Theorems.hex_2b.hex_10.Thm_MultiProjectiveCoordinates_Val_mh_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MultiProjectiveCoordinates MultiProjectiveCoordinates.Val
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace MultiProjectiveCoordinates.Val
theorem _root_.solution {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (n : ℕ) :
    IsMultiHomog (f ^ n) (n • a) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact mh_one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact mh_mul ih hf
end MultiProjectiveCoordinates.Val
