-- Prove2me | solution 1 for GlobalTheory.T.potential_log_growth_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:41:59.412732+00:00
-- url     : https://prove2.me/submissions/4ae6f22a-12a1-418b-87f1-4becc2527775

import Mathlib
import Definitions.hex_63.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBound
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBoundStatement
import Theorems.hex_78.hex_82.Thm_GlobalTheory_HodgeLogBd_abs_ph_le_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ => ∀ c, ∃ C : ℝ, ∀ u σ x, x ∉ (T.M c).Z σ → |(T.F c).ph u σ x| ≤ C * ‖u‖ * Real.log ((T.M c).r σ x) := by
  first | exact @GlobalTheory.HodgeLogBd.abs_ph_le_log | exact GlobalTheory.HodgeLogBd.abs_ph_le_log | (intros; apply GlobalTheory.HodgeLogBd.abs_ph_le_log <;> assumption)
end _root_.GlobalTheory.T
