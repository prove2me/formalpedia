-- Prove2me | solution 1 for GlobalTheory.HybridLargeSieve.kernel_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:07:18.052271+00:00
-- url     : https://prove2.me/submissions/7620874c-0dd0-4beb-9ee5-776d71e8e121

import Mathlib
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralNormSqLp
import Definitions.hex_23.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultiplicativeLargeSieveStatement
import Definitions.hex_35.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HybridLargeSieve

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.HybridLargeSieve
namespace GlobalTheory.HybridLargeSieve
theorem _root_.solution (n δ x : ℝ) :
    (if x < n ∧ n ≤ x * Real.exp δ then 1 / x else 0) =
      (Set.Ico (n / Real.exp δ) n).indicator (fun x => 1 / x) x := by
  have he := Real.exp_pos δ
  by_cases hx : x < n ∧ n ≤ x * Real.exp δ
  · have hmem : x ∈ Set.Ico (n / Real.exp δ) n := ⟨(div_le_iff₀ he).2 hx.2, hx.1⟩
    rw [if_pos hx, Set.indicator_of_mem hmem]
  · have hmem : x ∉ Set.Ico (n / Real.exp δ) n := fun hm => hx ⟨hm.2, (div_le_iff₀ he).1 hm.1⟩
    rw [if_neg hx, Set.indicator_of_notMem hmem]
end GlobalTheory.HybridLargeSieve
