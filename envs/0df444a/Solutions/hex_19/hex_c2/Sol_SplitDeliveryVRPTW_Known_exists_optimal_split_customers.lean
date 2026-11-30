-- Prove2me | solution 1 for SplitDeliveryVRPTW.Known.exists_optimal_split_customers
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:44.251006+00:00
-- url     : https://prove2.me/submissions/a4b1bac5-abdc-4287-8fb6-44b19fb50b12

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution
import Theorems.hex_3e.hex_2e.Thm_SplitDeliveryVRPTW_Known_exists_optimal_elementary_no_shared_pair

namespace SplitDeliveryVRPTW.Known

variable {n : ℕ} {I : Instance n}

end SplitDeliveryVRPTW.Known

open SplitDeliveryVRPTW.Known

theorem solution {n : ℕ} (I : Instance n)
    (hTri : I.TriangleInequality) (hFeas : ∃ S : Solution I, S.Feasible) :
    ∃ S : Solution I, S.IsOptimal ∧
      ∀ a b : Fin S.m, a ≠ b → ∀ i j : Fin n,
        i ∈ (S.routes a).visits → i ∈ (S.routes b).visits →
        j ∈ (S.routes a).visits → j ∈ (S.routes b).visits → i = j := by
  obtain ⟨S, hS, -, hsp⟩ := exists_optimal_elementary_no_shared_pair I hTri hFeas
  exact ⟨S, hS, hsp⟩
