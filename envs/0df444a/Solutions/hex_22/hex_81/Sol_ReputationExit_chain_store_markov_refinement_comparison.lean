-- Prove2me | solution 1 for ReputationExit.chain_store_markov_refinement_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:46:51.698656+00:00
-- url     : https://prove2.me/submissions/84bae5d9-a2e6-4985-87d2-dea99399db42

import Theorems.hex_aa.hex_5a.Thm_ReputationExit_chain_store_folk_theorem
import Theorems.hex_bf.hex_e3.Thm_ReputationExit_chain_store_markov_reputation_premium

set_option autoImplicit false



namespace ReputationExit.CMCAux

open ReputationExit ReputationExit.ChainStore

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) :
    K δ η ≤ (game δ ε η).toEnv.upperSeq (fight δ ε η) 1 1 ∧
      (game δ ε η).toEnv.upperMarkov (fight δ ε η) 1 1 = 2 * ε / (1 - ε) ∧
      2 * ε / (1 - ε) < K δ η ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = K δ η := by
  obtain ⟨h1, h2, h3⟩ := chain_store_markov_reputation_premium δ ε η hδ hε hη hη3 hεb (1 / 2)
    ⟨by norm_num, by norm_num⟩
  obtain ⟨-, hsub⟩ := chain_store_folk_theorem δ ε η hδ hε hη hη3 hεb (fight δ ε η)
  have hK : K δ η ∈ Set.Icc (2 * ε / (1 - ε)) (K δ η) := ⟨h3.le, le_rfl⟩
  refine ⟨(hsub hK).2, h1, h3, fun p hp => ?_⟩
  exact (chain_store_markov_reputation_premium δ ε η hδ hε hη hη3 hεb p hp).2.1

end ReputationExit.CMCAux


open ReputationExit ReputationExit.ChainStore in
theorem solution (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) :
    K δ η ≤ (game δ ε η).toEnv.upperSeq (fight δ ε η) 1 1 ∧
      (game δ ε η).toEnv.upperMarkov (fight δ ε η) 1 1 = 2 * ε / (1 - ε) ∧
      2 * ε / (1 - ε) < K δ η ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = K δ η :=
  ReputationExit.CMCAux.main δ ε η hδ hε hη hη3 hεb
