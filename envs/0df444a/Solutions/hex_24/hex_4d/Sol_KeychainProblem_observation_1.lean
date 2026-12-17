-- Prove2me | solution 1 for KeychainProblem.observation_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:40:19.259491+00:00
-- url     : https://prove2.me/submissions/9ae7b240-130d-40b4-b0a7-cb5a03841688

import Theorems.hex_9a.hex_c9.Thm_KeychainProblem_protocol2_optimal
import Definitions.hex_2c.hex_da.Def_KeychainProblem_Basic
open KeychainProblem

theorem solution (n : ℕ) (C : List (Finset (Fin n))) (p : Fin n → ℝ) (hp : IsProbVec p) :
    ∃ π : KPolicy n, π.Valid ∧ π.Deterministic ∧ π.Exploitative ∧
      ∀ π' : KPolicy n, π'.Valid → basicReward C p π' ≤ basicReward C p π := by
  obtain ⟨σ,hv,hd,he,hm⟩ := protocol2_optimal (fun i : Fin n => i) (fun _ => C) p hp.1
  exact ⟨_,hv,hd,he,hm⟩
