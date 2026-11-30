-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.star_mul_real_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:27.007436+00:00
-- url     : https://prove2.me/submissions/a4f13a24-cebd-4149-a0b0-0932cb4cbb39

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
theorem _root_.solution (r : ℝ) (z : ℂ) : (star z * ((r : ℂ) * z)).re = r * Complex.normSq z := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring
end GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
