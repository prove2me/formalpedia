-- Prove2me | solution 1 for GlobalTheory.T.isOpen_flag_domain_nondegenerate_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:46:46.671901+00:00
-- url     : https://prove2.me/submissions/169fa491-9c00-4d9d-b6e9-183c5bcb3823

import Mathlib
import Definitions.hex_cb.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvariance
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_7a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvarianceStatement
import Theorems.hex_39.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_PB_flagDomain_open_and_minors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N j : ℕ), j ≤ N → IsOpen {g : Matrix (Fin N) (Fin N) ℂ | InFlagDomain N j g} ∧ ∀ g : Matrix (Fin N) (Fin N) ℂ, InFlagDomain N j g → ∀ k, (gramHead (sigForm N j) k g).det ≠ 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.flagDomain_open_and_minors | exact GlobalTheory.CompanionTheory.Ar.PB.flagDomain_open_and_minors | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.flagDomain_open_and_minors <;> assumption)
end _root_.GlobalTheory.T
