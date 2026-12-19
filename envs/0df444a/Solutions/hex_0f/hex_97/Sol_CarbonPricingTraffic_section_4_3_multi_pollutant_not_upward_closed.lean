-- Prove2me | solution 1 for CarbonPricingTraffic.section_4_3_multi_pollutant_not_upward_closed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:01:26.310133+00:00
-- url     : https://prove2.me/submissions/a161264d-9e83-4fa9-8f20-982bacda6e13

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cb.hex_15.Thm_CarbonPricingTraffic_section_4_3_strictly_monotone_equilibrium_map

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g0 : Fin 2 → N.Path → ℝ := fun j ip => if ip.2 = j then 1 else 0
    let B : Fin 2 → ℝ := fun j => if j = 0 then 1 / 2 else 1
    let S : Set (Fin 2 → ℝ) := {l | (∀ j, 0 ≤ l j) ∧
      ∀ x ∈ N.WE τ (Inst.constExt g0) l, N.Respects (Inst.constExt g0) B x}
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) ∧
    S = {l | (∀ j, 0 ≤ l j) ∧ l 1 ≤ l 0} ∧
    (0 : Fin 2 → ℝ) ∈ S ∧ (fun j => if j = 0 then 0 else 1) ∉ S := by
  intro N τ g0 B S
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
  have hG0 : ∀ x : N.Flow, Inst.totalExt (Inst.constExt g0) 0 x = x ⟨(), 0⟩ := by
    intro x
    simp only [Inst.totalExt, Inst.constExt, hsum]
    simp [g0]
  have hG1 : ∀ x : N.Flow, Inst.totalExt (Inst.constExt g0) 1 x = x ⟨(), 1⟩ := by
    intro x
    simp only [Inst.totalExt, Inst.constExt, hsum]
    simp [g0]
  have hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x _ y _ hxy
    obtain ⟨ip, hip⟩ := Function.ne_iff.mp hxy
    apply Finset.sum_pos' (fun i _ => mul_self_nonneg (τ x i - τ y i))
    exact ⟨ip, Finset.mem_univ _, mul_self_pos.mpr (sub_ne_zero.mpr hip)⟩
  have hτc : ContinuousOn τ N.feasible :=
    (continuous_pi fun ip => continuous_apply ip).continuousOn
  obtain ⟨⟨xf, hWE, -⟩, -⟩ := section_4_3_strictly_monotone_equilibrium_map N τ hτc hsm g0
  have hS : S = {l | (∀ j, 0 ≤ l j) ∧ l 1 ≤ l 0} := by
    ext l
    simp only [S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hl, hall⟩
      refine ⟨hl, ?_⟩
      by_contra hlt
      push Not at hlt
      have hx : xf l ∈ N.WE τ (Inst.constExt g0) l := by rw [hWE]; rfl
      have hR := hall _ hx 0
      rw [hG0] at hR
      change xf l ⟨(), 0⟩ ≤ 1 / 2 at hR
      have hd := hx.1.2 ()
      rw [hsumP] at hd
      change xf l ⟨(), 0⟩ + xf l ⟨(), 1⟩ = 1 at hd
      have hpos : 0 < xf l ⟨(), 1⟩ := by linarith
      have hw := hx.2 () 1 0 hpos
      rw [hc0, hc1] at hw
      linarith
    · rintro ⟨hl, hle⟩
      refine ⟨hl, fun x hx j => ?_⟩
      have hd := hx.1.2 ()
      rw [hsumP] at hd
      change x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 at hd
      have h1 := hx.1.1 ⟨(), 1⟩
      fin_cases j
      · show Inst.totalExt (Inst.constExt g0) 0 x ≤ B 0
        rw [hG0]
        show x ⟨(), 0⟩ ≤ 1 / 2
        by_contra hgt
        push Not at hgt
        have hw := hx.2 () 0 1 (by linarith)
        rw [hc0, hc1] at hw
        linarith
      · show Inst.totalExt (Inst.constExt g0) 1 x ≤ B 1
        rw [hG1]
        show x ⟨(), 1⟩ ≤ 1
        have h0 := hx.1.1 ⟨(), 0⟩
        linarith
  refine ⟨hsm, hS, ?_, ?_⟩
  · rw [hS]; exact ⟨fun j => le_refl _, le_refl _⟩
  · rw [hS]
    rintro ⟨-, h⟩
    norm_num at h
