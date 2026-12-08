-- Prove2me | solution 2 for PI.FglPhSplit.Wk.deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:31:13.394572+00:00
-- url     : https://prove2.me/submissions/57f9f309-d7f6-4ca6-8475-b7a228174d73

import Definitions.hex_47.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_Development
import Definitions.hex_48.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_AddPreservesExpCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FglPhSplit PI.FglPhSplit.Wk
open PI.FglPhSplit MvPowerSeries Finset
variable {K : Type} [Field K] {σ : Type}
theorem solution (α : σ →₀ ℕ) : (α.sum fun _ k => k) = Finsupp.degree α := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
