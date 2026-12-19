-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_multi_pollutant_cross_effect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:37:32.712772+00:00
-- url     : https://prove2.me/submissions/08ebb3bd-7c16-41a1-9066-c61d76ce4eba

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g : Fin 2 → N.Flow → N.Flow := fun j _ ip => if ip.2 = j then 1 else 0
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : N.Flow,
      x ∈ N.WE τ g (fun j => if j = 0 then 0 else t) ↔
        x ⟨(), 0⟩ = (1 + t) / 2 ∧ x ⟨(), 1⟩ = (1 - t) / 2) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x ∈ N.WE τ g (fun j => if j = 0 then 0 else t),
      Inst.totalExt g 0 x = (1 + t) / 2 ∧ Inst.totalExt g 1 x = (1 - t) / 2) := by
  intro N τ g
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
  have c0 : ∀ (t : ℝ) (x : N.Flow),
      Inst.pricedCost τ g (fun j => if j = 0 then 0 else t) x ⟨(), 0⟩ = x ⟨(), 0⟩ := by
    intro t x
    simp only [Inst.pricedCost, Fin.sum_univ_two]
    show x ⟨(), 0⟩ + ((if (0 : Fin 2) = 0 then (0 : ℝ) else t) *
      (if (0 : Fin 2) = 0 then 1 else 0) + (if (1 : Fin 2) = 0 then (0 : ℝ) else t) *
      (if (0 : Fin 2) = 1 then 1 else 0)) = _
    simp
  have c1 : ∀ (t : ℝ) (x : N.Flow),
      Inst.pricedCost τ g (fun j => if j = 0 then 0 else t) x ⟨(), 1⟩ = x ⟨(), 1⟩ + t := by
    intro t x
    simp only [Inst.pricedCost, Fin.sum_univ_two]
    show x ⟨(), 1⟩ + ((if (0 : Fin 2) = 0 then (0 : ℝ) else t) *
      (if (1 : Fin 2) = 0 then 1 else 0) + (if (1 : Fin 2) = 0 then (0 : ℝ) else t) *
      (if (1 : Fin 2) = 1 then 1 else 0)) = _
    simp
  have hG : ∀ (j : Fin 2) (x : N.Flow), Inst.totalExt g j x = x ⟨(), j⟩ := by
    intro j x
    show ∑ ip, (if ip.2 = j then (1 : ℝ) else 0) * x ip = _
    rw [hsum]
    fin_cases j <;> simp
  have hchar : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : N.Flow,
      x ∈ N.WE τ g (fun j => if j = 0 then 0 else t) ↔
        x ⟨(), 0⟩ = (1 + t) / 2 ∧ x ⟨(), 1⟩ = (1 - t) / 2 := by
    intro t ht0 ht1 x
    constructor
    · rintro ⟨⟨h0, hd⟩, hw⟩
      have hs : x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 := by
        have := hd (); rw [Fin.sum_univ_two] at this; exact this
      have hx0 := h0 ⟨(), 0⟩
      have hx1 := h0 ⟨(), 1⟩
      have w01 : 0 < x ⟨(), 0⟩ → x ⟨(), 0⟩ ≤ x ⟨(), 1⟩ + t := fun h => by
        have := hw () 0 1 h; rwa [c0, c1] at this
      have w10 : 0 < x ⟨(), 1⟩ → x ⟨(), 1⟩ + t ≤ x ⟨(), 0⟩ := fun h => by
        have := hw () 1 0 h; rwa [c1, c0] at this
      rcases hx1.lt_or_eq with h1 | h1
      · have a := w10 h1
        rcases hx0.lt_or_eq with h0' | h0'
        · have b := w01 h0'
          constructor <;> linarith
        · rw [← h0'] at a; linarith
      · -- x₁ = 0, so x₀ = 1 and x₀ ≤ t forces t = 1
        have b := w01 (by linarith)
        constructor <;> linarith
    · rintro ⟨e0, e1⟩
      refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun i p q hp => ?_⟩
      · rcases hall ip with rfl | rfl
        · rw [e0]; linarith
        · rw [e1]; linarith
      · show ∑ p : Fin 2, x ⟨i, p⟩ = 1
        rw [Fin.sum_univ_two]
        show x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1
        rw [e0, e1]; ring
      · change Inst.pricedCost τ g _ x ⟨i, p⟩ ≤ Inst.pricedCost τ g _ x ⟨i, q⟩
        rcases hall ⟨i, p⟩ with h | h <;> rcases hall ⟨i, q⟩ with h' | h' <;> rw [h, h'] <;>
          simp only [c0, c1, e0, e1] <;> linarith
  refine ⟨hchar, fun t ht0 ht1 x hx => ?_⟩
  obtain ⟨e0, e1⟩ := (hchar t ht0 ht1 x).1 hx
  rw [hG, hG]
  exact ⟨e0, e1⟩
