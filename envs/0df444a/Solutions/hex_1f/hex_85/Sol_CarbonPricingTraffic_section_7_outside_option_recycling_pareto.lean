-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_outside_option_recycling_pareto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:33:57.003085+00:00
-- url     : https://prove2.me/submissions/a99cb2a3-1a87-4b56-ae56-82c890b5261a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_af.hex_9a.Thm_CarbonPricingTraffic_section_7_revenue_recycling

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (g0 : N.Path → ℝ) (o : ∀ i, N.P i) (c : N.I → ℝ) (hτo : ∀ y i, τ y ⟨i, o i⟩ = c i)
    (hgo : ∀ i, g0 ⟨i, o i⟩ = 0) (lam : ℝ) (x x₀ : N.Flow) (hx : x ∈ N.WE1 τ g0 lam)
    (h₀ : x₀ ∈ N.WE1 τ g0 0) (hxo : ∀ i, 0 < x ⟨i, o i⟩) (h₀o : ∀ i, 0 < x₀ ⟨i, o i⟩) :
    let π : ℝ → N.Flow → N.I → ℝ := fun l y i =>
      Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => τ y ⟨i, q⟩ + l * g0 ⟨i, q⟩)
    let T : N.Flow → ℝ := fun y => ∑ ip, τ y ip * y ip
    let ebar : ℝ := N.G1 g0 x / ∑ i, N.d i
    (∀ i, π lam x i = c i ∧ π 0 x₀ i = c i) ∧
    T x = T x₀ - lam * N.G1 g0 x ∧
    (0 ≤ lam → (∀ ip, 0 ≤ g0 ip) → ∀ i, π lam x i - lam * ebar ≤ π 0 x₀ i) ∧
    (0 < lam → 0 < N.G1 g0 x → ∀ i, π lam x i - lam * ebar < π 0 x₀ i) := by
  intro π T ebar
  have hid : ∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l →
      ∑ i, N.d i * π l y i = T y + l * N.G1 g0 y := by
    intro l y hy
    obtain ⟨h1, -, -⟩ := section_7_revenue_recycling N τ g0 l y hy
    have hi : ∀ i, N.d i * π l y i =
        ∑ q : N.P i, τ y ⟨i, q⟩ * y ⟨i, q⟩ + l * ∑ q : N.P i, g0 ⟨i, q⟩ * y ⟨i, q⟩ := by
      intro i
      have e1 := h1 i
      simp only at e1
      simp only [π]
      rw [e1]
      have hd := (N.d_pos i).ne'
      field_simp
    simp only [T, Inst.G1]
    rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Fintype.sum_sigma (fun ip : N.Path => τ y ip * y ip),
      ← Fintype.sum_sigma (fun ip : N.Path => g0 ip * y ip)]
  have hc : ∀ (l : ℝ) (y : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => l) y ip = τ y ip + l * g0 ip := by
    intro l y ip
    simp [Inst.pricedCost, Inst.single]
  have hπ : ∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l → (∀ i, 0 < y ⟨i, o i⟩) →
      ∀ i, π l y i = c i := by
    intro l y hy hyo i
    have hco : τ y ⟨i, o i⟩ + l * g0 ⟨i, o i⟩ = c i := by rw [hτo, hgo]; ring
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (o i))).trans_eq hco
    · refine Finset.le_inf' _ _ fun q _ => ?_
      have := hy.2 i (o i) q (hyo i)
      rw [hc, hc] at this
      linarith
  have π1 := hπ lam x hx hxo
  have π0 := hπ 0 x₀ h₀ h₀o
  have Hx := hid lam x hx
  have H0 := hid 0 x₀ h₀
  rw [zero_mul, add_zero] at H0
  simp only [π1] at Hx
  simp only [π0] at H0
  have hT : T x = T x₀ - lam * N.G1 g0 x := by linarith
  have hD : 0 ≤ ∑ i, N.d i := Finset.sum_nonneg fun i _ => (N.d_pos i).le
  refine ⟨fun i => ⟨π1 i, π0 i⟩, hT, fun hl hg i => ?_, fun hl hG i => ?_⟩
  · rw [π1, π0]
    have : 0 ≤ ebar := div_nonneg (Finset.sum_nonneg fun ip _ => mul_nonneg (hg ip) (hx.1.1 ip)) hD
    nlinarith
  · rw [π1, π0]
    have hD' : 0 < ∑ i, N.d i := Finset.sum_pos (fun i _ => N.d_pos i) ⟨i, Finset.mem_univ i⟩
    have : 0 < ebar := div_pos hG hD'
    nlinarith
