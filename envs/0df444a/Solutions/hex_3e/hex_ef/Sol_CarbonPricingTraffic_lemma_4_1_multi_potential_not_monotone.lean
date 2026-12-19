-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_multi_potential_not_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:20:28.802011+00:00
-- url     : https://prove2.me/submissions/198e5e7d-1a26-4d8a-b844-1ff33a4677b3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g0 : Fin 2 → N.Path → ℝ := fun j ip => if ip.2 = j then 1 else 0
    let Φ : N.Flow → ℝ := fun x => (1 / 2) * ∑ ip, x ip ^ 2
    let x₁ : N.Flow := fun ip => if ip.2 = 0 then 1 else 0
    let x₂ : N.Flow := fun _ => 1 / 2
    N.WE τ (Inst.constExt g0) ![0, 1] = {x₁} ∧ N.WE τ (Inst.constExt g0) ![1, 1] = {x₂} ∧
      Φ x₁ = 1 / 2 ∧ Φ x₂ = 1 / 4 ∧
      ∑ ip, τ x₁ ip * x₁ ip = 1 ∧ ∑ ip, τ x₂ ip * x₂ ip = 1 / 2 := by
  intro N τ g0 Φ x₁ x₂
  have hsum : ∀ f : N.Path → ℝ, ∑ p, f p = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique, Fin.sum_univ_two]
  have hsumP : ∀ f : Fin 2 → ℝ, ∑ p : N.P (), f p = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have hc0 : ∀ (l : Fin 2 → ℝ) (x : N.Flow),
      Inst.pricedCost τ (Inst.constExt g0) l x ⟨(), 0⟩ = x ⟨(), 0⟩ + l 0 := by
    intro l x
    simp [Inst.pricedCost, Inst.constExt, τ, g0]
  have hc1 : ∀ (l : Fin 2 → ℝ) (x : N.Flow),
      Inst.pricedCost τ (Inst.constExt g0) l x ⟨(), 1⟩ = x ⟨(), 1⟩ + l 1 := by
    intro l x
    simp [Inst.pricedCost, Inst.constExt, τ, g0]
  have hall : ∀ p : N.Path, p = ⟨(), 0⟩ ∨ p = ⟨(), 1⟩ := by
    rintro ⟨⟨⟩, q⟩; fin_cases q <;> simp
  have hext : ∀ x y : N.Flow, x ⟨(), 0⟩ = y ⟨(), 0⟩ → x ⟨(), 1⟩ = y ⟨(), 1⟩ → x = y := by
    intro x y h0 h1; funext p; rcases hall p with rfl | rfl <;> assumption
  -- Wardrop check for a two-path flow given its costs
  have hWE : ∀ (l : Fin 2 → ℝ) (x : N.Flow), 0 ≤ x ⟨(), 0⟩ → 0 ≤ x ⟨(), 1⟩ →
      x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 →
      (0 < x ⟨(), 0⟩ → x ⟨(), 0⟩ + l 0 ≤ x ⟨(), 1⟩ + l 1) →
      (0 < x ⟨(), 1⟩ → x ⟨(), 1⟩ + l 1 ≤ x ⟨(), 0⟩ + l 0) →
      x ∈ N.WE τ (Inst.constExt g0) l := by
    intro l x h0 h1 hd hp0 hp1
    refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun i p q hp => ?_⟩
    · rcases hall ip with rfl | rfl <;> assumption
    · cases i; rw [hsumP]; exact hd
    · cases i
      fin_cases p <;> fin_cases q
      · exact le_refl _
      · change Inst.pricedCost τ (Inst.constExt g0) l x ⟨(), 0⟩ ≤
          Inst.pricedCost τ (Inst.constExt g0) l x ⟨(), 1⟩
        rw [hc0, hc1]; exact hp0 hp
      · change Inst.pricedCost τ (Inst.constExt g0) l x ⟨(), 1⟩ ≤
          Inst.pricedCost τ (Inst.constExt g0) l x ⟨(), 0⟩
        rw [hc0, hc1]; exact hp1 hp
      · exact le_refl _
  have hx₁0 : x₁ ⟨(), 0⟩ = 1 := by simp [x₁]
  have hx₁1 : x₁ ⟨(), 1⟩ = 0 := by simp [x₁]
  have hx₂0 : x₂ ⟨(), 0⟩ = 1 / 2 := rfl
  have hx₂1 : x₂ ⟨(), 1⟩ = 1 / 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      have hd := hx.1.2 ()
      rw [hsumP] at hd
      change x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 at hd
      have h1 := hx.1.1 ⟨(), 1⟩
      have hz : x ⟨(), 1⟩ = 0 := by
        by_contra hne
        have hpos : 0 < x ⟨(), 1⟩ := lt_of_le_of_ne h1 (Ne.symm hne)
        have hw := hx.2 () 1 0 hpos
        rw [hc0, hc1] at hw
        simp at hw
        linarith
      exact hext _ _ (by rw [hx₁0]; linarith) (by rw [hx₁1, hz])
    · rintro rfl
      apply hWE
      · rw [hx₁0]; norm_num
      · rw [hx₁1]
      · rw [hx₁0, hx₁1]; norm_num
      · intro _; rw [hx₁0, hx₁1]; simp
      · intro h; rw [hx₁1] at h; exact absurd h (lt_irrefl _)
  · ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      have hd := hx.1.2 ()
      rw [hsumP] at hd
      change x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 at hd
      have h0 := hx.1.1 ⟨(), 0⟩
      have h1 := hx.1.1 ⟨(), 1⟩
      have a0 : x ⟨(), 0⟩ ≤ 1 / 2 := by
        by_contra hgt; push Not at hgt
        have hw := hx.2 () 0 1 (by linarith)
        rw [hc0, hc1] at hw; simp at hw; linarith
      have a1 : x ⟨(), 1⟩ ≤ 1 / 2 := by
        by_contra hgt; push Not at hgt
        have hw := hx.2 () 1 0 (by linarith)
        rw [hc0, hc1] at hw; simp at hw; linarith
      exact hext _ _ (by rw [hx₂0]; linarith) (by rw [hx₂1]; linarith)
    · rintro rfl
      apply hWE
      · rw [hx₂0]; norm_num
      · rw [hx₂1]; norm_num
      · norm_num [x₂]
      · intro _; simp [x₂]
      · intro _; simp [x₂]
  · simp only [Φ, hsum, hx₁0, hx₁1]; norm_num
  · simp only [Φ, hsum, hx₂0, hx₂1]; norm_num
  · simp only [τ, hsum, hx₁0, hx₁1]; norm_num
  · simp only [τ, hsum, hx₂0, hx₂1]; norm_num
