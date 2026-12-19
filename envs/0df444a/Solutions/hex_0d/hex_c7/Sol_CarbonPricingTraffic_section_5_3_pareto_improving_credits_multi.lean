-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_pareto_improving_credits_multi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:32:23.665485+00:00
-- url     : https://prove2.me/submissions/4dc3bda4-d409-467a-ba05-0cd096f7cc04

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g0 : J → N.Path → ℝ) (p B : J → ℝ) (x x₀ : N.Flow)
    (hx : x ∈ N.WE τ (Inst.constExt g0) p) (h₀ : x₀ ∈ N.WE τ (Inst.constExt g0) 0)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g0) j x = B j) :
    let π : (J → ℝ) → N.Flow → N.I → ℝ := fun l y i =>
      Finset.univ.inf' Finset.univ_nonempty
        (fun q : N.P i => τ y ⟨i, q⟩ + ∑ j, l j * g0 j ⟨i, q⟩)
    let T : N.Flow → ℝ := fun y => ∑ ip, τ y ip * y ip
    (∀ κ : N.I → J → ℝ, (∀ j, ∑ i, N.d i * κ i j = B j) →
      ∑ i, N.d i * (π p x i - ∑ j, p j * κ i j - π 0 x₀ i) = T x - T x₀) ∧
    ((∃ j, 0 < p j) → Nonempty N.I → ∃ κ : N.I → J → ℝ, (∀ j, ∑ i, N.d i * κ i j = B j) ∧
      ∀ i, π p x i - ∑ j, p j * κ i j - π 0 x₀ i = (T x - T x₀) / ∑ i, N.d i) ∧
    ((∃ j, 0 < p j) → ((∃ κ : N.I → J → ℝ, (∀ j, ∑ i, N.d i * κ i j = B j) ∧
      ∀ i, π p x i - ∑ j, p j * κ i j ≤ π 0 x₀ i) ↔ T x ≤ T x₀)) := by
  classical
  intro π T
  have key : ∀ (l : J → ℝ) (y : N.Flow), y ∈ N.WE τ (Inst.constExt g0) l →
      ∑ i, N.d i * π l y i = T y + ∑ j, l j * ∑ ip, g0 j ip * y ip := by
    intro l y hy
    obtain ⟨⟨hnn, hd⟩, hw⟩ := hy
    have hi : ∀ i, N.d i * π l y i =
        ∑ q : N.P i, (τ y ⟨i, q⟩ + ∑ j, l j * g0 j ⟨i, q⟩) * y ⟨i, q⟩ := by
      intro i
      rw [← hd i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rcases (hnn ⟨i, q⟩).lt_or_eq with hpos | hz
      · have h1 : τ y ⟨i, q⟩ + ∑ j, l j * g0 j ⟨i, q⟩ ≤ π l y i :=
          Finset.le_inf' _ _ fun r _ => hw i q r hpos
        have h2 : π l y i ≤ τ y ⟨i, q⟩ + ∑ j, l j * g0 j ⟨i, q⟩ :=
          Finset.inf'_le _ (Finset.mem_univ q)
        rw [le_antisymm h2 h1]; ring
      · rw [← hz]; ring
    have e : ∀ ip : N.Path, (τ y ip + ∑ j, l j * g0 j ip) * y ip =
        τ y ip * y ip + ∑ j, l j * (g0 j ip * y ip) := by
      intro ip
      rw [add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun i _ => hi i,
      ← Fintype.sum_sigma (fun ip : N.Path => (τ y ip + ∑ j, l j * g0 j ip) * y ip),
      Finset.sum_congr rfl fun ip _ => e ip, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  have hB' : ∀ j, ∑ ip, g0 j ip * x ip = B j := hB
  have Hx := key p x hx
  have H0 := key 0 x₀ h₀
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at H0
  simp only [hB'] at Hx
  have swap : ∀ κ : N.I → J → ℝ,
      ∑ i, N.d i * ∑ j, p j * κ i j = ∑ j, p j * ∑ i, N.d i * κ i j := by
    intro κ
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have part1 : ∀ κ : N.I → J → ℝ, (∀ j, ∑ i, N.d i * κ i j = B j) →
      ∑ i, N.d i * (π p x i - ∑ j, p j * κ i j - π 0 x₀ i) = T x - T x₀ := by
    intro κ hκ
    have e : ∑ i, N.d i * (π p x i - ∑ j, p j * κ i j - π 0 x₀ i) =
        ∑ i, N.d i * π p x i - ∑ i, N.d i * ∑ j, p j * κ i j - ∑ i, N.d i * π 0 x₀ i := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, swap, Hx, H0]
    simp only [hκ]
    ring
  have part2 : (∃ j, 0 < p j) → Nonempty N.I → ∃ κ : N.I → J → ℝ,
      (∀ j, ∑ i, N.d i * κ i j = B j) ∧
      ∀ i, π p x i - ∑ j, p j * κ i j - π 0 x₀ i = (T x - T x₀) / ∑ i, N.d i := by
    rintro ⟨j₀, hj₀⟩ hI
    set D := ∑ i, N.d i with hDdef
    have hD : 0 < D := Finset.sum_pos (fun i _ => N.d_pos i) Finset.univ_nonempty
    set Δ := ∑ i, N.d i * (π p x i - π 0 x₀ i) with hΔdef
    have hΔ : Δ = T x - T x₀ + ∑ j, p j * B j := by
      have e : Δ = ∑ i, N.d i * π p x i - ∑ i, N.d i * π 0 x₀ i := by
        rw [hΔdef, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, Hx, H0]; ring
    refine ⟨fun i j => B j / D +
      if j = j₀ then (π p x i - π 0 x₀ i - Δ / D) / p j₀ else 0, fun j => ?_, fun i => ?_⟩
    · by_cases hj : j = j₀
      · subst hj
        simp only [eq_self_iff_true, if_true, ↓reduceIte]
        have e : ∀ i, N.d i * (B j / D + (π p x i - π 0 x₀ i - Δ / D) / p j) =
            B j / D * N.d i + N.d i * (π p x i - π 0 x₀ i) / p j - Δ / (D * p j) * N.d i := by
          intro i; field_simp; ring
        rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, ← hΔdef, ← hDdef]
        field_simp
        ring
      · simp only [if_neg hj, add_zero]
        rw [← Finset.sum_mul]
        show D * (B j / D) = B j
        field_simp
    · have e : ∑ j, p j * (B j / D +
          if j = j₀ then (π p x i - π 0 x₀ i - Δ / D) / p j₀ else 0) =
          (∑ j, p j * B j) / D + (π p x i - π 0 x₀ i - Δ / D) := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        congr 1
        · rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
        · field_simp
      rw [e, hΔ]
      field_simp
      ring
  refine ⟨part1, part2, fun hp => ⟨fun ⟨κ, hκ, hle⟩ => ?_, fun hT => ?_⟩⟩
  · have h := part1 κ hκ
    have : ∑ i, N.d i * (π p x i - ∑ j, p j * κ i j - π 0 x₀ i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (N.d_pos i).le
        (by linarith [hle i])
    linarith
  · rcases isEmpty_or_nonempty N.I with hI | hI
    · refine ⟨fun _ _ => 0, fun j => ?_, fun i => (IsEmpty.false i).elim⟩
      rw [← hB' j, Fintype.sum_sigma]
      simp
    · obtain ⟨κ, hκ, heq⟩ := part2 hp hI
      have hD : 0 < ∑ i, N.d i := Finset.sum_pos (fun i _ => N.d_pos i) Finset.univ_nonempty
      refine ⟨κ, hκ, fun i => ?_⟩
      have h1 := heq i
      have h2 : (T x - T x₀) / ∑ i, N.d i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
      linarith
