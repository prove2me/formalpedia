-- Prove2me | solution 1 for SplitDeliveryVRPTW.Known.exists_optimal_elementary_no_shared_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:42.274107+00:00
-- url     : https://prove2.me/submissions/12c3151c-29cd-4c8d-80d6-c3991cb7a0ff

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution
import Theorems.hex_8a.hex_ef.Thm_SplitDeliveryVRPTW_Known_exists_optimal_solution
import Theorems.hex_0b.hex_cd.Thm_SplitDeliveryVRPTW_Known_exists_merge_repeated_visit
import Theorems.hex_eb.hex_a1.Thm_SplitDeliveryVRPTW_Known_exists_exchange_shared_pair

namespace SplitDeliveryVRPTW.Known

variable {n : ℕ} {I : Instance n}

/-- Core: some optimal solution has elementary routes and no two distinct routes sharing two
distinct customers. -/
theorem exists_optimal_elementary_no_shared_pair (I : Instance n) (hTri : I.TriangleInequality)
    (hFeas : ∃ S : Solution I, S.Feasible) :
    ∃ S : Solution I, S.IsOptimal ∧ (∀ f, (S.routes f).visits.Nodup) ∧
      ∀ a b : Fin S.m, a ≠ b → ∀ i j : Fin n,
        i ∈ (S.routes a).visits → i ∈ (S.routes b).visits →
        j ∈ (S.routes a).visits → j ∈ (S.routes b).visits → i = j := by
  classical
  obtain ⟨S0, hS0⟩ := exists_optimal_solution I hTri hFeas
  have hex : ∃ k, ∃ S : Solution I, S.IsOptimal ∧ (∑ f, (S.routes f).visits.length) = k := ⟨_, S0, hS0, rfl⟩
  obtain ⟨S, hS, hk⟩ := Nat.find_spec hex
  have hmin : ∀ T : Solution I, T.Feasible → T.cost ≤ S.cost → (∑ f, (S.routes f).visits.length) ≤ (∑ f, (T.routes f).visits.length) := by
    intro T hT hc
    rw [hk]
    exact Nat.find_min' hex ⟨T, ⟨hT, fun U hU => hc.trans (hS.2 U hU)⟩, rfl⟩
  refine ⟨S, hS, fun f => ?_, fun a b hab i j hia hib hja hjb => ?_⟩
  · by_contra hf
    obtain ⟨T, hT, hc, hl⟩ := exists_merge_repeated_visit hTri S hS.1 f hf
    exact absurd (hmin T hT hc) (by omega)
  · by_contra hij
    obtain ⟨T, hT, hc, hl⟩ := exists_exchange_shared_pair hTri S hS.1 a b hab i j hij hia hib hja hjb
    exact absurd (hmin T hT hc) (by omega)

end SplitDeliveryVRPTW.Known

open SplitDeliveryVRPTW.Known

theorem solution {n : ℕ} (I : Instance n)
    (hTri : I.TriangleInequality) (hFeas : ∃ S : Solution I, S.Feasible) :
    ∃ S : Solution I, S.IsOptimal ∧ (∀ f, (S.routes f).visits.Nodup) ∧
      ∀ a b : Fin S.m, a ≠ b → ∀ i j : Fin n,
        i ∈ (S.routes a).visits → i ∈ (S.routes b).visits →
        j ∈ (S.routes a).visits → j ∈ (S.routes b).visits → i = j :=
  exists_optimal_elementary_no_shared_pair I hTri hFeas
