-- Prove2me | solution 1 for MultitaskContracts.incentivePrice_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:16:51.54774+00:00
-- url     : https://prove2.me/submissions/019cdd7d-33b6-4bc4-a10d-27928ccafbd6

import Mathlib
import Definitions.hex_9a.hex_b5.Def_MultitaskContracts_Instance
import Definitions.hex_70.hex_52.Def_MultitaskContracts_Instance_StrongestIndicator

open MultitaskContracts

/-- Summing eq. (3) over `Y ∋ k` with the marginals of eq. (1): `p_k P_S(K) ≤ P_K(K) q_k`. -/
theorem incentivePrice_key {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K)
    (h3 : I.StrongestIndicator) (S : Finset K) (k : K) (hk : k ∉ S) :
    I.p k * I.P S Finset.univ ≤ I.P Finset.univ Finset.univ * I.q k := by
  rw [← I.marginal_mem Finset.univ k (Finset.mem_univ k), ← I.marginal_not_mem S k hk,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun Y _ => h3 S Y

theorem solution {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K)
    (h3 : I.StrongestIndicator) :
    (∀ (S : Finset K) (k : K), k ∉ S →
      I.P S Finset.univ / I.P Finset.univ Finset.univ ≤ I.q k / I.p k ∧ I.q k / I.p k < 1) ∧
    ∀ S : Finset K, S ≠ Finset.univ → 0 < I.P Finset.univ Finset.univ - I.P S Finset.univ := by
  have hPK := I.P_univ_univ_pos
  have hp : ∀ k, 0 < I.p k := fun k => lt_of_le_of_lt (I.q_nonneg k) (I.q_lt_p k)
  refine ⟨fun S k hk => ⟨?_, ?_⟩, fun S hS => ?_⟩
  · rw [div_le_div_iff₀ hPK (hp k)]
    nlinarith [incentivePrice_key I h3 S k hk]
  · rw [div_lt_one (hp k)]; exact I.q_lt_p k
  · obtain ⟨k, hk⟩ : ∃ k, k ∉ S := by
      by_contra h
      push Not at h
      exact hS (Finset.eq_univ_iff_forall.mpr h)
    have key := incentivePrice_key I h3 S k hk
    have := I.q_lt_p k
    have := hp k
    nlinarith
