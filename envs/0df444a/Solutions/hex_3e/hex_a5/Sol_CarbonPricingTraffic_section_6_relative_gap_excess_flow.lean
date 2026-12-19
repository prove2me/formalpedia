-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_relative_gap_excess_flow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:51:05.889876+00:00
-- url     : https://prove2.me/submissions/75b4a42c-a120-4302-bf73-22711ff02c07

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (c : N.Flow → N.Flow) (x : N.Flow)
    (hx : x ∈ N.feasible) :
    let π : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c x ⟨i, p⟩)
    let gap : ℝ := ∑ ip, c x ip * x ip - ∑ i, N.d i * π i
    gap = ∑ ip, x ip * (c x ip - π ip.1) ∧ (∀ ip, 0 ≤ x ip * (c x ip - π ip.1)) ∧
    (∀ δ : ℝ, 0 < δ →
      δ * ∑ ip ∈ Finset.univ.filter (fun ip => π ip.1 + δ ≤ c x ip), x ip ≤ gap) ∧
    ∀ ε δ : ℝ, 0 < δ → gap ≤ ε * ∑ ip, c x ip * x ip →
      ∑ ip ∈ Finset.univ.filter (fun ip => π ip.1 + δ ≤ c x ip), x ip ≤
        ε * (∑ ip, c x ip * x ip) / δ := by
  intro π gap
  have hπ : ∀ ip : N.Path, π ip.1 ≤ c x ip := by
    rintro ⟨i, p⟩
    exact Finset.inf'_le _ (Finset.mem_univ p)
  have hd : ∀ i, N.d i * π i = ∑ p : N.P i, x ⟨i, p⟩ * π i := by
    intro i
    rw [← Finset.sum_mul, hx.2 i]
  have hid : gap = ∑ ip, x ip * (c x ip - π ip.1) := by
    show ∑ ip, c x ip * x ip - ∑ i, N.d i * π i = _
    simp_rw [hd]
    have hs : ∑ i, ∑ p : N.P i, x ⟨i, p⟩ * π i = ∑ ip : N.Path, x ip * π ip.1 :=
      (Fintype.sum_sigma (fun ip : N.Path => x ip * π ip.1)).symm
    rw [hs]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ip _ => ?_
    ring
  have hnn : ∀ ip, 0 ≤ x ip * (c x ip - π ip.1) := fun ip =>
    mul_nonneg (hx.1 ip) (by linarith [hπ ip])
  have markov : ∀ δ : ℝ, 0 < δ →
      δ * ∑ ip ∈ Finset.univ.filter (fun ip => π ip.1 + δ ≤ c x ip), x ip ≤ gap := by
    intro δ hδ
    rw [hid, Finset.mul_sum]
    calc ∑ ip ∈ Finset.univ.filter (fun ip => π ip.1 + δ ≤ c x ip), δ * x ip
        ≤ ∑ ip ∈ Finset.univ.filter (fun ip => π ip.1 + δ ≤ c x ip), x ip * (c x ip - π ip.1) := by
          refine Finset.sum_le_sum fun ip hip => ?_
          rw [Finset.mem_filter] at hip
          have := hx.1 ip
          nlinarith [hip.2]
      _ ≤ ∑ ip, x ip * (c x ip - π ip.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ip _ _ => hnn ip)
  refine ⟨hid, hnn, markov, fun ε δ hδ hg => ?_⟩
  rw [le_div_iff₀ hδ]
  have := markov δ hδ
  linarith
