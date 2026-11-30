-- Prove2me | solution 1 for LinMatroidSecretary.Online.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:53:10.741957+00:00
-- url     : https://prove2.me/submissions/595d01a0-9b0e-4b75-bfa1-60e498bbd109

import Theorems.hex_d7.hex_b9.Thm_LinMatroidSecretary_Online_lemma_4
import Theorems.hex_80.hex_bb.Thm_LinMatroidSecretary_Online_chain_feasible

open LinMatroidSecretary.Online

theorem solution {F : Type*} [Field F] [Fintype F] {d : ℕ} {ι : Type*} [Fintype ι]
    [LinearOrder ι] (v : ι → Fin d → F) (Y : Finset ι) (k : ℕ) (hk : 1 ≤ k) (hkY : k < Y.card)
    (μ : ι → Dist F d) (hμ : StandingFamily v Y k μ) :
    ∃ p : ι → Submodule F (Fin d → F) → ℝ, LPFeasible v Y k μ p := by
  obtain ⟨p, hp, hg⟩ := lemma_4 v Y k hk hkY μ hμ
    (fun C hC hCX => chain_feasible v Y k hk hkY μ hμ C hC hCX)
  exact ⟨p, hp, hg⟩
