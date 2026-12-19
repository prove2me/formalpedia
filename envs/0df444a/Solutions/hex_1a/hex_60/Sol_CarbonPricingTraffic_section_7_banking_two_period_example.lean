-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_banking_two_period_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:49:05.748965+00:00
-- url     : https://prove2.me/submissions/756dc4b1-35c5-437e-a424-2b60da4201fc

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : ℝ → N.Flow → N.Flow := fun k x ip =>
      if (ip.2 : Fin 2) = 0 then k * x ⟨(), 0⟩ else 1
    let g : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let Φ : ℝ → N.Flow → ℝ := fun k x => k * x ⟨(), 0⟩ ^ 2 / 2 + x ⟨(), 1⟩
    (∀ k t : ℝ, 1 ≤ k → 0 ≤ t → t ≤ 1 →
      (N.WE1 (τ k) g t).Nonempty ∧ ∀ x ∈ N.WE1 (τ k) g t, x ⟨(), 0⟩ = (1 - t) / k) ∧
    (∀ x₁ ∈ N.WE1 (τ 1) g (1 / 3), ∀ x₂ ∈ N.WE1 (τ 2) g (1 / 3),
      N.G1 g x₁ + N.G1 g x₂ = 1 ∧ Φ 1 x₁ + Φ 2 x₂ = 4 / 3) ∧
    (∀ y₁ ∈ N.WE1 (τ 1) g (1 / 2), ∀ y₂ ∈ N.WE1 (τ 2) g 0,
      N.G1 g y₁ = 1 / 2 ∧ N.G1 g y₂ = 1 / 2 ∧ Φ 1 y₁ + Φ 2 y₂ = 11 / 8) := by
  intro N τ g Φ
  have f10 : ¬((1 : Fin 2) = 0) := by decide
  have hτ0 : ∀ k (x : N.Flow), τ k x ⟨(), 0⟩ = k * x ⟨(), 0⟩ := fun k x => by
    show (if (0 : Fin 2) = 0 then k * x ⟨(), 0⟩ else 1) = _; rw [if_pos rfl]
  have hτ1 : ∀ k (x : N.Flow), τ k x ⟨(), 1⟩ = 1 := fun k x => by
    show (if (1 : Fin 2) = 0 then k * x ⟨(), 0⟩ else 1) = _; rw [if_neg f10]
  have hg0 : g ⟨(), 0⟩ = 1 := by show (if (0 : Fin 2) = 0 then (1:ℝ) else 0) = 1; rw [if_pos rfl]
  have hg1 : g ⟨(), 1⟩ = 0 := by show (if (1 : Fin 2) = 0 then (1:ℝ) else 0) = 0; rw [if_neg f10]
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_two (fun p => f ⟨default, p⟩)
  have hfeas : ∀ x : N.Flow, x ∈ N.feasible ↔ 0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧
      x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 := by
    intro x
    constructor
    · rintro ⟨h0, hd⟩
      refine ⟨h0 _, h0 _, ?_⟩
      have := hd ()
      rw [Fin.sum_univ_two] at this
      exact this
    · rintro ⟨h0, h1, hs⟩
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · obtain ⟨u, p⟩ := ip
        have hu : u = () := rfl
        subst hu
        fin_cases p
        · exact h0
        · exact h1
      · show ∑ p : Fin 2, x ⟨i, p⟩ = 1
        rw [Fin.sum_univ_two]; exact hs
  have hc : ∀ (k l : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost (τ k) (N.single g) (fun _ => l) x ip = τ k x ip + l * g ip := by
    intro k l x ip
    simp [Inst.pricedCost, Inst.single]
  have hG : ∀ x : N.Flow, N.G1 g x = x ⟨(), 0⟩ := by
    intro x
    simp only [Inst.G1]
    rw [hsum, hg0, hg1]; ring
  have load : ∀ k t : ℝ, 1 ≤ k → 0 ≤ t → t ≤ 1 → ∀ x ∈ N.WE1 (τ k) g t,
      x ⟨(), 0⟩ = (1 - t) / k := by
    intro k t hk ht0 ht1 x hx
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx.1
    have hkpos : 0 < k := by linarith
    have c0 : τ k x ⟨(), 0⟩ + t * g ⟨(), 0⟩ = k * x ⟨(), 0⟩ + t := by rw [hτ0, hg0]; ring
    have c1 : τ k x ⟨(), 1⟩ + t * g ⟨(), 1⟩ = 1 := by rw [hτ1, hg1]; ring
    have w : ∀ p q : Fin 2, 0 < x ⟨(), p⟩ →
        τ k x ⟨(), p⟩ + t * g ⟨(), p⟩ ≤ τ k x ⟨(), q⟩ + t * g ⟨(), q⟩ := by
      intro p q hp
      have := hx.2 () p q hp
      rwa [hc, hc] at this
    have hq : (1 - t) / k ≤ 1 := by
      rw [div_le_one hkpos]; linarith
    have hq0 : 0 ≤ (1 - t) / k := div_nonneg (by linarith) hkpos.le
    rw [eq_div_iff hkpos.ne']
    rcases lt_trichotomy (x ⟨(), 0⟩ * k) (1 - t) with hlt | heq | hgt
    · exfalso
      have hpos : 0 < x ⟨(), 1⟩ := by
        have : x ⟨(), 0⟩ < (1 - t) / k := by rw [lt_div_iff₀ hkpos]; exact hlt
        linarith
      have := w 1 0 hpos
      rw [c0, c1] at this
      linarith
    · exact heq
    · exfalso
      have hpos : 0 < x ⟨(), 0⟩ := by
        have : (1 - t) / k < x ⟨(), 0⟩ := by rw [div_lt_iff₀ hkpos]; exact hgt
        linarith
      have := w 0 1 hpos
      rw [c0, c1] at this
      linarith
  have exist : ∀ k t : ℝ, 1 ≤ k → 0 ≤ t → t ≤ 1 → (N.WE1 (τ k) g t).Nonempty := by
    intro k t hk ht0 ht1
    have hkpos : 0 < k := by linarith
    let x : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then (1 - t) / k else 1 - (1 - t) / k
    have e0 : x ⟨(), 0⟩ = (1 - t) / k := by
      show (if (0 : Fin 2) = 0 then (1 - t) / k else 1 - (1 - t) / k) = _; rw [if_pos rfl]
    have e1 : x ⟨(), 1⟩ = 1 - (1 - t) / k := by
      show (if (1 : Fin 2) = 0 then (1 - t) / k else 1 - (1 - t) / k) = _; rw [if_neg f10]
    have hq : (1 - t) / k ≤ 1 := by rw [div_le_one hkpos]; linarith
    have hq0 : 0 ≤ (1 - t) / k := div_nonneg (by linarith) hkpos.le
    refine ⟨x, (hfeas x).2 ⟨by rw [e0]; exact hq0, by rw [e1]; linarith, by rw [e0, e1]; ring⟩,
      fun i p q _ => ?_⟩
    have hi : i = () := rfl
    subst hi
    rw [hc, hc]
    have c0 : τ k x ⟨(), 0⟩ + t * g ⟨(), 0⟩ = 1 := by
      rw [hτ0, e0, hg0]; field_simp; ring
    have c1 : τ k x ⟨(), 1⟩ + t * g ⟨(), 1⟩ = 1 := by rw [hτ1, hg1]; ring
    have cc : ∀ r : Fin 2, τ k x ⟨(), r⟩ + t * g ⟨(), r⟩ = 1 := by
      intro r; fin_cases r
      · exact c0
      · exact c1
    show τ k x ⟨(), p⟩ + t * g ⟨(), p⟩ ≤ τ k x ⟨(), q⟩ + t * g ⟨(), q⟩
    rw [cc, cc]
  have hΦ : ∀ k (x : N.Flow), x ∈ N.feasible →
      Φ k x = k * x ⟨(), 0⟩ ^ 2 / 2 + (1 - x ⟨(), 0⟩) := by
    intro k x hx
    obtain ⟨-, -, hs⟩ := (hfeas x).1 hx
    show k * x ⟨(), 0⟩ ^ 2 / 2 + x ⟨(), 1⟩ = _
    linarith
  refine ⟨fun k t hk ht0 ht1 => ⟨exist k t hk ht0 ht1, load k t hk ht0 ht1⟩, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂
    have a := load 1 (1 / 3) le_rfl (by norm_num) (by norm_num) x₁ hx₁
    have b := load 2 (1 / 3) (by norm_num) (by norm_num) (by norm_num) x₂ hx₂
    rw [hG, hG, hΦ 1 x₁ hx₁.1, hΦ 2 x₂ hx₂.1, a, b]
    constructor <;> norm_num
  · intro y₁ hy₁ y₂ hy₂
    have a := load 1 (1 / 2) le_rfl (by norm_num) (by norm_num) y₁ hy₁
    have b := load 2 0 (by norm_num) le_rfl (by norm_num) y₂ hy₂
    rw [hG, hG, hΦ 1 y₁ hy₁.1, hΦ 2 y₂ hy₂.1, a, b]
    refine ⟨by norm_num, by norm_num, by norm_num⟩
