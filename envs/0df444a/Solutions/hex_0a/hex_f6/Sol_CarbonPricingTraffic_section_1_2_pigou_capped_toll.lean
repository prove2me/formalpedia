-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_pigou_capped_toll
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:23:16.923315+00:00
-- url     : https://prove2.me/submissions/2c0fea38-136b-423e-9d7c-f6f735dfae02

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then 1 else x ⟨(), 1⟩
    let toll : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∀ θ, 0 ≤ θ → θ ≤ 1 → ∀ x ∈ N.WE1 τ toll θ, x ⟨(), 1⟩ = 1 - θ ∧ T x = θ + (1 - θ) ^ 2) ∧
    ∀ κ, 0 ≤ κ →
      (∀ θ, 0 ≤ θ → θ ≤ κ → ∀ x ∈ N.WE1 τ toll θ, 3 / 4 + (max 0 (1 / 2 - κ)) ^ 2 ≤ T x) ∧
      ∃ x ∈ N.WE1 τ toll (min κ (1 / 2)), T x = 3 / 4 + (max 0 (1 / 2 - κ)) ^ 2 := by
  intro N τ toll T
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
  have v0 : ∀ (a b : ℝ), (if (0 : Fin 2) = 0 then a else b) = a := fun a b => by simp
  have v1 : ∀ (a b : ℝ), (if (1 : Fin 2) = 0 then a else b) = b := fun a b => by simp +decide
  have hpc : ∀ (θ : ℝ) (x : N.Flow),
      Inst.pricedCost τ (N.single toll) (fun _ => θ) x ⟨(), 0⟩ = 1 ∧
      Inst.pricedCost τ (N.single toll) (fun _ => θ) x ⟨(), 1⟩ = x ⟨(), 1⟩ + θ := by
    intro θ x
    constructor
    · show τ x ⟨(), 0⟩ + ∑ _j : Unit, θ * toll ⟨(), 0⟩ = 1
      rw [Fintype.sum_unique]
      show (if (0 : Fin 2) = 0 then (1:ℝ) else x ⟨(), 1⟩) + θ * (if (0 : Fin 2) = 0 then 0 else 1) = 1
      rw [v0, v0]; ring
    · show τ x ⟨(), 1⟩ + ∑ _j : Unit, θ * toll ⟨(), 1⟩ = x ⟨(), 1⟩ + θ
      rw [Fintype.sum_unique]
      show (if (1 : Fin 2) = 0 then (1:ℝ) else x ⟨(), 1⟩) + θ * (if (1 : Fin 2) = 0 then 0 else 1) =
        x ⟨(), 1⟩ + θ
      rw [v1, v1]; ring
  have hT : ∀ x : N.Flow, T x = x ⟨(), 0⟩ + x ⟨(), 1⟩ ^ 2 := by
    intro x
    show ∑ ip, τ x ip * x ip = _
    rw [hsum]
    show (if (0 : Fin 2) = 0 then (1:ℝ) else x ⟨(), 1⟩) * x ⟨(), 0⟩ +
      (if (1 : Fin 2) = 0 then (1:ℝ) else x ⟨(), 1⟩) * x ⟨(), 1⟩ = _
    rw [v0, v1]; ring
  -- the equilibrium for θ ∈ [0, 1]
  have heq : ∀ θ, 0 ≤ θ → θ ≤ 1 → ∀ x ∈ N.WE1 τ toll θ, x ⟨(), 1⟩ = 1 - θ := by
    intro θ h0 h1 x hx
    obtain ⟨f0, f1, fs⟩ := (hfeas x).1 hx.1
    obtain ⟨c0, c1⟩ := hpc θ x
    rcases lt_trichotomy (x ⟨(), 1⟩) (1 - θ) with h | h | h
    · have hp : 0 < x ⟨(), 0⟩ := by linarith
      have := hx.2 () 0 1 hp
      change Inst.pricedCost τ (N.single toll) (fun _ => θ) x ⟨(), 0⟩ ≤
        Inst.pricedCost τ (N.single toll) (fun _ => θ) x ⟨(), 1⟩ at this
      rw [c0, c1] at this; linarith
    · exact h
    · have hp : 0 < x ⟨(), 1⟩ := by linarith
      have := hx.2 () 1 0 hp
      change Inst.pricedCost τ (N.single toll) (fun _ => θ) x ⟨(), 1⟩ ≤
        Inst.pricedCost τ (N.single toll) (fun _ => θ) x ⟨(), 0⟩ at this
      rw [c0, c1] at this; linarith
  have hTeq : ∀ θ, 0 ≤ θ → θ ≤ 1 → ∀ x ∈ N.WE1 τ toll θ, T x = θ + (1 - θ) ^ 2 := by
    intro θ h0 h1 x hx
    obtain ⟨f0, f1, fs⟩ := (hfeas x).1 hx.1
    have e := heq θ h0 h1 x hx
    rw [hT, e]; linarith
  refine ⟨fun θ h0 h1 x hx => ⟨heq θ h0 h1 x hx, hTeq θ h0 h1 x hx⟩, fun κ hκ => ⟨?_, ?_⟩⟩
  · intro θ h0 hθκ x hx
    by_cases h1 : θ ≤ 1
    · rw [hTeq θ h0 h1 x hx]
      rcases le_total κ (1 / 2) with hk | hk
      · rw [max_eq_right (by linarith)]
        nlinarith
      · rw [max_eq_left (by linarith)]
        nlinarith [sq_nonneg (θ - 1 / 2)]
    · push Not at h1
      obtain ⟨f0, f1, fs⟩ := (hfeas x).1 hx.1
      obtain ⟨c0, c1⟩ := hpc θ x
      have hx1 : x ⟨(), 1⟩ = 0 := by
        by_contra hne
        have := hx.2 () 1 0 (lt_of_le_of_ne f1 (Ne.symm hne))
        change Inst.pricedCost τ (N.single toll) (fun _ => θ) x ⟨(), 1⟩ ≤
          Inst.pricedCost τ (N.single toll) (fun _ => θ) x ⟨(), 0⟩ at this
        rw [c0, c1] at this; linarith
      rw [hT, hx1]
      have hm : max 0 (1 / 2 - κ) ≤ 1 / 2 := max_le (by norm_num) (by linarith)
      have hm0 : 0 ≤ max 0 (1 / 2 - κ) := le_max_left _ _
      nlinarith
  · set θs := min κ (1 / 2) with hθs
    have hθ0 : 0 ≤ θs := le_min hκ (by norm_num)
    have hθ1 : θs ≤ 1 / 2 := min_le_right _ _
    let xs : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then θs else 1 - θs
    have x0 : xs ⟨(), 0⟩ = θs := v0 _ _
    have x1 : xs ⟨(), 1⟩ = 1 - θs := v1 _ _
    have hxs : xs ∈ N.feasible := (hfeas xs).2 ⟨by rw [x0]; exact hθ0, by rw [x1]; linarith,
      by rw [x0, x1]; ring⟩
    refine ⟨xs, ⟨hxs, fun i p q _ => ?_⟩, ?_⟩
    · obtain ⟨c0, c1⟩ := hpc θs xs
      change Inst.pricedCost τ (N.single toll) (fun _ => θs) xs ⟨i, p⟩ ≤
        Inst.pricedCost τ (N.single toll) (fun _ => θs) xs ⟨i, q⟩
      rcases hall ⟨i, p⟩ with h | h <;> rcases hall ⟨i, q⟩ with h' | h' <;> rw [h, h'] <;>
        simp only [c0, c1, x1] <;> linarith
    · rw [hT, x0, x1]
      rcases le_total κ (1 / 2) with hk | hk
      · rw [max_eq_right (by linarith), hθs, min_eq_left hk]; ring
      · rw [max_eq_left (by linarith), hθs, min_eq_right hk]; norm_num
