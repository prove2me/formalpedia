-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Model.gramOf_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:32.557796+00:00
-- url     : https://prove2.me/submissions/ea13a850-6230-4c62-bfc5-ca91a2c2d80c

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Model
open Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.Model
theorem _root_.solution {N : ℕ} (hd : Fin N → ℝ) : gramOf hd 1 = diagonal (fun i => (hd i : ℂ)) := by
  simp [gramOf]
end GlobalTheory.CompanionTheory.Ar.PB.Model
