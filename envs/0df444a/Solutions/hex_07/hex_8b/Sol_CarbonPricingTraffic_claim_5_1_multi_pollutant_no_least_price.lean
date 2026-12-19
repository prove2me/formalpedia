-- Prove2me | solution 1 for CarbonPricingTraffic.claim_5_1_multi_pollutant_no_least_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:55:01.632911+00:00
-- url     : https://prove2.me/submissions/f7e3e2ce-7648-4ff6-b33b-b93ad03caaea

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g0 : Fin 2 → N.Path → ℝ := fun _ ip => if ip.2 = 0 then 0 else 1
    let B : Fin 2 → ℝ := fun _ => 0
    let S : Set (Fin 2 → ℝ) := {l | (∀ j, 0 ≤ l j) ∧
      ∀ x ∈ N.WE τ (Inst.constExt g0) l, N.Respects (Inst.constExt g0) B x}
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) ∧
    S = {l | (∀ j, 0 ≤ l j) ∧ 1 ≤ l 0 + l 1} ∧
    (fun j => if j = 0 then 1 else 0) ∈ S ∧ (fun j => if j = 0 then 0 else 1) ∈ S ∧
    (¬ ∃ l ∈ S, ∀ l' ∈ S, ∀ j, l j ≤ l' j) ∧
    ∀ w : Fin 2 → ℝ, (∀ j, 0 < w j) → ∀ l ∈ S, min (w 0) (w 1) ≤ w 0 * l 0 + w 1 * l 1 := by
  intro N τ g0 B S
  have hsum : ∀ f : N.Path → ℝ, ∑ p, f p = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique, Fin.sum_univ_two]
  have hsumP : ∀ f : Fin 2 → ℝ, ∑ p : N.P (), f p = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have hc0 : ∀ (l : Fin 2 → ℝ) (x : N.Flow),
      Inst.pricedCost τ (Inst.constExt g0) l x ⟨(), 0⟩ = x ⟨(), 0⟩ := by
    intro l x
    simp [Inst.pricedCost, Inst.constExt, τ, g0]
  have hc1 : ∀ (l : Fin 2 → ℝ) (x : N.Flow),
      Inst.pricedCost τ (Inst.constExt g0) l x ⟨(), 1⟩ = x ⟨(), 1⟩ + (l 0 + l 1) := by
    intro l x
    simp [Inst.pricedCost, Inst.constExt, τ, g0, Fin.sum_univ_two]
  have hG : ∀ (j : Fin 2) (x : N.Flow), Inst.totalExt (Inst.constExt g0) j x = x ⟨(), 1⟩ := by
    intro j x
    simp only [Inst.totalExt, Inst.constExt, hsum]
    simp [g0]
  have hS : S = {l | (∀ j, 0 ≤ l j) ∧ 1 ≤ l 0 + l 1} := by
    ext l
    simp only [S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hl, hall⟩
      refine ⟨hl, ?_⟩
      by_contra hlt
      push Not at hlt
      set s := l 0 + l 1 with hs
      have hs0 : 0 ≤ s := add_nonneg (hl 0) (hl 1)
      let x : N.Flow := fun ip => if ip.2 = 0 then (1 + s) / 2 else (1 - s) / 2
      have hx0 : x ⟨(), 0⟩ = (1 + s) / 2 := by simp [x]
      have hx1 : x ⟨(), 1⟩ = (1 - s) / 2 := by simp [x]
      have hxWE : x ∈ N.WE τ (Inst.constExt g0) l := by
        refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun i p q _ => ?_⟩
        · rcases ip with ⟨⟨⟩, r⟩
          fin_cases r
          · show 0 ≤ x ⟨(), 0⟩; rw [hx0]; linarith
          · show 0 ≤ x ⟨(), 1⟩; rw [hx1]; linarith
        · cases i
          show ∑ p : N.P (), x ⟨(), p⟩ = 1
          rw [hsumP]
          show x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1
          rw [hx0, hx1]; ring
        · cases i
          have h01 : Inst.pricedCost τ (Inst.constExt g0) l x ⟨(), 0⟩ =
              Inst.pricedCost τ (Inst.constExt g0) l x ⟨(), 1⟩ := by
            rw [hc0, hc1, hx0, hx1]; ring
          fin_cases p <;> fin_cases q <;> simp [h01]
      have := hall x hxWE 0
      rw [hG, hx1] at this
      change (1 - s) / 2 ≤ 0 at this
      linarith
    · rintro ⟨hl, h1⟩
      refine ⟨hl, fun x hx j => ?_⟩
      rw [hG]
      change x ⟨(), 1⟩ ≤ 0
      by_contra hpos
      push Not at hpos
      have hw := hx.2 () 1 0 hpos
      rw [hc0, hc1] at hw
      have hd := hx.1.2 ()
      rw [hsumP] at hd
      change x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 at hd
      linarith
  refine ⟨fun x _ y _ hxy => ?_, hS, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ip, hip⟩ := Function.ne_iff.mp hxy
    apply Finset.sum_pos' (fun i _ => mul_self_nonneg (τ x i - τ y i))
    exact ⟨ip, Finset.mem_univ _, mul_self_pos.mpr (sub_ne_zero.mpr hip)⟩
  · rw [hS]; refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> simp
    · simp
  · rw [hS]; refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> simp
    · simp
  · rintro ⟨l, hlS, hmin⟩
    have ha := hmin (fun j => if j = 0 then 1 else 0) (by
      rw [hS]; refine ⟨fun j => ?_, ?_⟩
      · fin_cases j <;> simp
      · simp) 1
    have hb := hmin (fun j => if j = 0 then 0 else 1) (by
      rw [hS]; refine ⟨fun j => ?_, ?_⟩
      · fin_cases j <;> simp
      · simp) 0
    rw [hS] at hlS
    obtain ⟨hl, h1⟩ := hlS
    simp at ha hb
    linarith
  · intro w hw l hlS
    rw [hS] at hlS
    obtain ⟨hl, h1⟩ := hlS
    have hm0 := min_le_left (w 0) (w 1)
    have hm1 := min_le_right (w 0) (w 1)
    have hmpos : 0 < min (w 0) (w 1) := lt_min (hw 0) (hw 1)
    nlinarith [mul_le_mul_of_nonneg_right hm0 (hl 0), mul_le_mul_of_nonneg_right hm1 (hl 1)]
