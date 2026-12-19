-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_speed_dependent_emission_increase
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:06:35.653542+00:00
-- url     : https://prove2.me/submissions/e5efb7af-b66d-4f5e-b7fb-8496cfc42dab

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then 2 * x ⟨(), 0⟩ else 1
    let ℓ : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let g : Unit → N.Flow → N.Flow := fun _ x ip => ℓ ip + 2 * τ x ip
    (∀ x y : N.Flow, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : N.Flow, x ∈ N.WE τ g (fun _ => t) ↔
        x ⟨(), 0⟩ = (1 + 3 * t) / (2 + 4 * t) ∧ x ⟨(), 1⟩ = (1 + t) / (2 + 4 * t)) ∧
    (∀ x ∈ N.WE τ g (fun _ => 0), N.totalExt g () x = 5 / 2 ∧ N.G1 ℓ x = 1 / 2) ∧
    (∀ x ∈ N.WE τ g (fun _ => 1 / 2), N.totalExt g () x = 43 / 16 ∧ N.G1 ℓ x = 3 / 8) := by
  intro N τ ℓ g
  have hall : ∀ ip : N.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; rfl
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
      · rcases hall ip with rfl | rfl
        · exact h0
        · exact h1
      · show ∑ p : Fin 2, x ⟨i, p⟩ = 1
        rw [Fin.sum_univ_two]; exact hs
  have hτ0 : ∀ x : N.Flow, τ x ⟨(), 0⟩ = 2 * x ⟨(), 0⟩ := fun x => by
    show (if (0 : Fin 2) = 0 then 2 * x ⟨(), 0⟩ else 1) = _
    simp
  have hτ1 : ∀ x : N.Flow, τ x ⟨(), 1⟩ = 1 := fun x => by
    show (if (1 : Fin 2) = 0 then 2 * x ⟨(), 0⟩ else (1 : ℝ)) = 1
    simp
  have hl0 : ℓ ⟨(), 0⟩ = 0 := by show (if (0 : Fin 2) = 0 then (0 : ℝ) else 1) = 0; simp
  have hl1 : ℓ ⟨(), 1⟩ = 1 := by show (if (1 : Fin 2) = 0 then (0 : ℝ) else 1) = 1; simp
  have hc : ∀ (t : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ g (fun _ => t) x ip = τ x ip + t * (ℓ ip + 2 * τ x ip) := by
    intro t x ip
    simp [Inst.pricedCost, g]
  have hcA : ∀ (t : ℝ) (x : N.Flow),
      Inst.pricedCost τ g (fun _ => t) x ⟨(), 0⟩ = (2 + 4 * t) * x ⟨(), 0⟩ := by
    intro t x; rw [hc, hτ0, hl0]; ring
  have hcB : ∀ (t : ℝ) (x : N.Flow),
      Inst.pricedCost τ g (fun _ => t) x ⟨(), 1⟩ = 1 + 3 * t := by
    intro t x; rw [hc, hτ1, hl1]; ring
  have hE : ∀ x : N.Flow, N.totalExt g () x = 4 * x ⟨(), 0⟩ ^ 2 + 3 * x ⟨(), 1⟩ := by
    intro x
    show ∑ ip, (ℓ ip + 2 * τ x ip) * x ip = _
    rw [hsum, hτ0, hτ1, hl0, hl1]; ring
  have hL : ∀ x : N.Flow, N.G1 ℓ x = x ⟨(), 1⟩ := by
    intro x
    show ∑ ip, ℓ ip * x ip = _
    rw [hsum, hl0, hl1]; ring
  have hchar : ∀ t : ℝ, 0 ≤ t → ∀ x : N.Flow, x ∈ N.WE τ g (fun _ => t) ↔
      x ⟨(), 0⟩ = (1 + 3 * t) / (2 + 4 * t) ∧ x ⟨(), 1⟩ = (1 + t) / (2 + 4 * t) := by
    intro t ht x
    have hk : 0 < 2 + 4 * t := by linarith
    constructor
    · rintro ⟨hf, hw⟩
      obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hf
      have hAB : 0 < x ⟨(), 0⟩ → (2 + 4 * t) * x ⟨(), 0⟩ ≤ 1 + 3 * t := fun hp => by
        have := hw () 0 1 hp
        rwa [hcA, hcB] at this
      have hBA : 0 < x ⟨(), 1⟩ → 1 + 3 * t ≤ (2 + 4 * t) * x ⟨(), 0⟩ := fun hp => by
        have := hw () 1 0 hp
        rwa [hcA, hcB] at this
      have hpos0 : 0 < x ⟨(), 0⟩ := by
        rcases h0.lt_or_eq with h | h
        · exact h
        · have := hBA (by linarith)
          rw [← h] at this; nlinarith
      have hpos1 : 0 < x ⟨(), 1⟩ := by
        rcases h1.lt_or_eq with h | h
        · exact h
        · have := hAB hpos0
          have hx0 : x ⟨(), 0⟩ = 1 := by linarith
          rw [hx0] at this; linarith
      have heq : (2 + 4 * t) * x ⟨(), 0⟩ = 1 + 3 * t := le_antisymm (hAB hpos0) (hBA hpos1)
      refine ⟨?_, ?_⟩
      · rw [eq_div_iff hk.ne']; linarith
      · rw [eq_div_iff hk.ne']; nlinarith
    · rintro ⟨e0, e1⟩
      have hx0 : (2 + 4 * t) * x ⟨(), 0⟩ = 1 + 3 * t := by rw [e0]; field_simp
      have hx1 : (2 + 4 * t) * x ⟨(), 1⟩ = 1 + t := by rw [e1]; field_simp
      have h0 : 0 ≤ x ⟨(), 0⟩ := by rw [e0]; positivity
      have h1 : 0 ≤ x ⟨(), 1⟩ := by rw [e1]; positivity
      have hs : x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 := by
        have : (2 + 4 * t) * (x ⟨(), 0⟩ + x ⟨(), 1⟩) = (2 + 4 * t) * 1 := by linarith
        exact mul_left_cancel₀ hk.ne' this
      refine ⟨(hfeas x).2 ⟨h0, h1, hs⟩, fun i p q _ => ?_⟩
      have hi : i = () := rfl
      subst hi
      have key : ∀ r : Fin 2, Inst.pricedCost τ g (fun _ => t) x ⟨(), r⟩ = 1 + 3 * t := by
        intro r
        fin_cases r
        · exact (hcA t x).trans hx0
        · exact hcB t x
      exact (key p).trans (key q).symm |>.le
  refine ⟨?_, hchar, ?_, ?_⟩
  · intro x y
    rw [hsum, hτ0, hτ0, hτ1, hτ1]
    nlinarith [sq_nonneg (x ⟨(), 0⟩ - y ⟨(), 0⟩)]
  · intro x hx
    obtain ⟨e0, e1⟩ := (hchar 0 le_rfl x).1 hx
    rw [hE, hL, e0, e1]; norm_num
  · intro x hx
    obtain ⟨e0, e1⟩ := (hchar (1 / 2) (by norm_num) x).1 hx
    rw [hE, hL, e0, e1]; norm_num
