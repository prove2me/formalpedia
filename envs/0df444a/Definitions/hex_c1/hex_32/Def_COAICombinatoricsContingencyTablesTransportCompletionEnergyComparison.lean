-- Prove2me | Definitions.hex_c1.hex_32.Def_COAICombinatoricsContingencyTablesTransportCompletionEnergyComparison
-- name    : COAICombinatoricsContingencyTablesTransportCompletionEnergyComparison
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:39:40.305479+00:00
-- url     : https://prove2.me/theorems/c132c21e-0964-5c25-8ccb-81654cd8e77b
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportCompletionEnergyComparison
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_ab.hex_9c.Def_COAICombinatoricsContingencyTablesTransportCompletionChainFlow

namespace OAI

/-! # From literal acceptance counts to weighted graph energy -/

namespace ContingencyTables.CompletionTranslation

open scoped BigOperators Classical
open CommonBasesFPRAS

variable {X I J : Type*} [Fintype X] [Nonempty X] [Fintype I] [Fintype J]

/-- This is the actual chain energy comparison. The half-acceptance
premise is supplied by the proved reference-star small-entry estimate. -/
theorem completionChain_energy_lower
    (R : X → Option I → ℕ) (P : X → Option J → ℕ)
    (htotal : ∀ x,(∑ i,R x i)=∑ j,P x j)
    (Adj : X → X → Prop) (hsym : ∀ x y,Adj x y ↔ Adj y x)
    (β : ℝ) (hβ : 0 ≤ β) (D : ℕ)
    (hdegree : ∀ x,(Finset.univ.filter (Adj x)).card ≤ D)
    (hproposal : (D:ℝ)*β ≤ 1/2)
    (haccept : ∀ x y,Adj x y → (blockCount R P x:ℝ)/2 ≤ acceptedCount R P x y)
    (H : X → ℝ) :
    β/(2*MetropolisChain.normalizer (fun z => (blockCount R P z:ℝ)))*
      ((∑ x,∑ y,if Adj x y then min (blockCount R P x:ℝ) (blockCount R P y:ℝ)*
        (H x-H y)^2 else 0)/2) ≤
      (completionChain R P htotal Adj hsym β hβ D hdegree hproposal).energy H := by
  let Z := MetropolisChain.normalizer (fun z => (blockCount R P z:ℝ))
  have hZ : 0 < Z := MetropolisChain.normalizer_pos _
    (fun z => by exact_mod_cast blockCount_pos R P htotal z)
  have hterm (x y : X) :
      β/2*(if Adj x y then min (blockCount R P x:ℝ) (blockCount R P y:ℝ)*(H x-H y)^2 else 0) ≤
      if Adj x y then β*(acceptedCount R P x y:ℝ)*(H x-H y)^2 else 0 := by
    by_cases hxy : Adj x y
    · rw [if_pos hxy,if_pos hxy]
      have hm : min (blockCount R P x:ℝ) (blockCount R P y:ℝ)/2 ≤ acceptedCount R P x y :=
        (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans (haccept x y hxy)
      have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hβ) (sq_nonneg (H x-H y))
      convert hs using 1
      all_goals first | rfl | ring
    · rw [if_neg hxy,if_neg hxy,mul_zero]
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset X)) =>
    Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset X)) => hterm x y))
  simp_rw [← Finset.mul_sum] at hsum
  rw [completionChain_energy]
  have hb := div_le_div_of_nonneg_right hsum (show 0 ≤ 2*Z by positivity)
  convert hb using 1
  all_goals
    first | rfl | (show _ = _; ring) | ring

end ContingencyTables.CompletionTranslation

end OAI


