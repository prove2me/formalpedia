-- Prove2me | solution 1 for GlobalTheory.LevelsOrbits.thlEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:46:50.070272+00:00
-- url     : https://prove2.me/submissions/f182c86b-4f71-4d02-9d52-1ace1f4cfdf8

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CyclicSolvable
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSums
import Theorems.hex_ac.hex_91.Thm_GlobalTheory_LevelsOrbits_levels_nonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.L2.DIV Formalism.BasicNotions Formalism.UnitaryBoundIntegral
open GlobalTheory GlobalTheory.LevelsOrbits
namespace GlobalTheory.LevelsOrbits
theorem _root_.solution : ThlEq := by
  intro k l _ hl
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hm := Nat.sInf_mem (levels_nonempty k l hl)
  refine ⟨hm.1, hm.2.1, hm.2.2, ?_⟩
  unfold thl
  refine IsGreatest.csSup_eq ⟨⟨_, hm.1, hm.2.1, hm.2.2, rfl⟩, ?_⟩
  rintro t ⟨i, h1, h2, h3, rfl⟩
  have hi : i0 k l ≤ i := Nat.sInf_le ⟨h1, h2, h3⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hi)
end GlobalTheory.LevelsOrbits
