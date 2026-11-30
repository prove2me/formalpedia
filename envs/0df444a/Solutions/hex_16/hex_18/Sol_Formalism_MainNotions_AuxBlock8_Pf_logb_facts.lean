-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.logb_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:40:54.136145+00:00
-- url     : https://prove2.me/submissions/f042b758-d2ec-4c31-984a-cf06d48d389a

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_07.hex_7b.Thm_Formalism_MainNotions_AuxBlock8_Pf_two_le_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (s : Scale) (p : ℕ) (hp : p.Prime) :
    0 ≤ Real.logb p s.a ∧ 0 ≤ Real.logb p (2 * s.a) ∧ Real.logb p (2 * s.a) ≤ 2 * Real.logb p s.a := by
  have ha := two_le_a s
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  refine ⟨Real.logb_nonneg hp1 (by linarith), Real.logb_nonneg hp1 (by linarith), ?_⟩
  rw [Real.logb_mul (by norm_num) (ne_of_gt (by linarith))]
  have h2 : Real.logb p 2 ≤ Real.logb p s.a := Real.logb_le_logb_of_le hp1 (by norm_num) ha
  linarith
end Formalism.MainNotions.AuxBlock8.Pf
