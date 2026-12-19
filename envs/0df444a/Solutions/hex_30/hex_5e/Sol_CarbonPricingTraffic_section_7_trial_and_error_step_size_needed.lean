-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_trial_and_error_step_size_needed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:21:41.69418+00:00
-- url     : https://prove2.me/submissions/05f5d7e3-f350-42ad-8086-cee6b25b5cdb

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g : N.Path → ℝ := fun ip => if ip.2 = 0 then 1 else 0
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      1 * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) ∧
    ∑ ip, g ip ^ 2 = 1 ∧
    IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ 1 / 4} (1 / 2) ∧
    ∀ α : ℝ, 2 < α → ∀ x0 ∈ N.WE1 τ g 0, 1 / 2 < max 0 (0 + α * (N.G1 g x0 - 1 / 4)) := by
  intro N τ g
  have hsum : ∀ f : N.Path → ℝ, ∑ p, f p = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique, Fin.sum_univ_two]
  have hsumP : ∀ f : Fin 2 → ℝ, ∑ p : N.P (), f p = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have hc0 : ∀ (t : ℝ) (x : N.Flow),
      Inst.pricedCost τ (N.single g) (fun _ => t) x ⟨(), 0⟩ = x ⟨(), 0⟩ + t := by
    intro t x
    simp [Inst.pricedCost, Inst.single, τ, g]
  have hc1 : ∀ (t : ℝ) (x : N.Flow),
      Inst.pricedCost τ (N.single g) (fun _ => t) x ⟨(), 1⟩ = x ⟨(), 1⟩ := by
    intro t x
    simp [Inst.pricedCost, Inst.single, τ, g]
  have hall : ∀ p : N.Path, p = ⟨(), 0⟩ ∨ p = ⟨(), 1⟩ := by
    rintro ⟨⟨⟩, q⟩; fin_cases q <;> simp
  have hG : ∀ x : N.Flow, N.G1 g x = x ⟨(), 0⟩ := by
    intro x; simp only [Inst.G1, hsum, g]; simp
  -- every equilibrium at a price t ∈ [0,1) puts (1 - t)/2 on the priced path
  have heq : ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ y ∈ N.WE1 τ g t, y ⟨(), 0⟩ = (1 - t) / 2 := by
    intro t ht0 ht1 y hy
    have hd := hy.1.2 ()
    rw [hsumP] at hd
    change y ⟨(), 0⟩ + y ⟨(), 1⟩ = 1 at hd
    have h0 := hy.1.1 ⟨(), 0⟩
    have h1 := hy.1.1 ⟨(), 1⟩
    have a0 : 0 < y ⟨(), 0⟩ := by
      by_contra hle; push Not at hle
      have hw := hy.2 () 1 0 (by linarith)
      change Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 1⟩ ≤
        Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 0⟩ at hw
      rw [hc0, hc1] at hw; linarith
    have a1 : 0 < y ⟨(), 1⟩ := by
      by_contra hle; push Not at hle
      have hw := hy.2 () 0 1 a0
      change Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 0⟩ ≤
        Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 1⟩ at hw
      rw [hc0, hc1] at hw; linarith
    have hw0 := hy.2 () 0 1 a0
    have hw1 := hy.2 () 1 0 a1
    change Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 0⟩ ≤
      Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 1⟩ at hw0
    change Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 1⟩ ≤
      Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 0⟩ at hw1
    rw [hc0, hc1] at hw0 hw1
    linarith
  -- the explicit equilibrium at t ∈ [0,1]
  have hexist : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (fun ip : N.Path => if ip.2 = 0 then (1 - t) / 2 else (1 + t) / 2) ∈ N.WE1 τ g t := by
    intro t ht0 ht1
    set x : N.Flow := fun ip => if ip.2 = 0 then (1 - t) / 2 else (1 + t) / 2
    have hx0 : x ⟨(), 0⟩ = (1 - t) / 2 := by simp [x]
    have hx1 : x ⟨(), 1⟩ = (1 + t) / 2 := by simp [x]
    refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun i p q hp => ?_⟩
    · rcases hall ip with rfl | rfl
      · rw [hx0]; linarith
      · rw [hx1]; linarith
    · cases i; rw [hsumP]; change x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1; rw [hx0, hx1]; ring
    · cases i
      fin_cases p <;> fin_cases q
      · exact le_refl _
      · change Inst.pricedCost τ (N.single g) (fun _ => t) x ⟨(), 0⟩ ≤
          Inst.pricedCost τ (N.single g) (fun _ => t) x ⟨(), 1⟩
        rw [hc0, hc1, hx0, hx1]; linarith
      · change Inst.pricedCost τ (N.single g) (fun _ => t) x ⟨(), 1⟩ ≤
          Inst.pricedCost τ (N.single g) (fun _ => t) x ⟨(), 0⟩
        rw [hc0, hc1, hx0, hx1]; linarith
      · exact le_refl _
  refine ⟨?_, ?_, ⟨⟨by norm_num, ?_⟩, ?_⟩, ?_⟩
  · intro x _ y _
    apply le_of_eq
    simp only [τ, one_mul]
    exact Finset.sum_congr rfl fun ip _ => by ring
  · rw [hsum]; simp [g]
  · intro y hy
    rw [hG, heq (1 / 2) (by norm_num) (by norm_num) y hy]; norm_num
  · rintro t ⟨ht0, ht⟩
    by_contra hlt; push Not at hlt
    have h := ht _ (hexist t ht0 (by linarith))
    rw [hG] at h
    simp at h
    linarith
  · intro α hα x0 hx0
    rw [hG, heq 0 le_rfl one_pos x0 hx0]
    apply lt_max_of_lt_right
    nlinarith
