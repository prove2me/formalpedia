-- Prove2me | solution 1 for CarbonPricingTraffic.example_4_2_market_prices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:37:37.740966+00:00
-- url     : https://prove2.me/submissions/81a70e35-54b6-44d8-a571-903761512100

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

open CarbonPricingTraffic in
theorem solution (D : ℝ) (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => D, d_pos := fun _ => hD }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    (B = 0 → {t : ℝ | N.IsMarketEqPrice τ g0 B t} = Set.Ici 1) ∧
    (0 < B → B < D → {t : ℝ | N.IsMarketEqPrice τ g0 B t} = {1}) ∧
    (B = D → {t : ℝ | N.IsMarketEqPrice τ g0 B t} = Set.Icc 0 1) ∧
    (D < B → {t : ℝ | N.IsMarketEqPrice τ g0 B t} = {0}) := by
  intro N τ g0
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_two (fun p => f ⟨default, p⟩)
  have hall : ∀ ip : N.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; rfl
  have hfeas : ∀ x : N.Flow, x ∈ N.feasible ↔
      0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧ x ⟨(), 0⟩ + x ⟨(), 1⟩ = D := by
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
      · show ∑ p : Fin 2, x ⟨i, p⟩ = D
        rw [Fin.sum_univ_two]; exact hs
  have hc0 : ∀ (t : ℝ) (x : N.Flow), Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 0⟩ = 1 := by
    intro t x; simp [Inst.pricedCost, Inst.single, τ, g0]
  have hc1 : ∀ (t : ℝ) (x : N.Flow), Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 1⟩ = t := by
    intro t x; simp [Inst.pricedCost, Inst.single, τ, g0]
  have hG : ∀ x : N.Flow, N.G1 g0 x = x ⟨(), 1⟩ := by
    intro x; simp only [Inst.G1]; rw [hsum]; simp [g0]
  have hWE : ∀ (t : ℝ) (x : N.Flow), x ∈ N.WE1 τ g0 t ↔ x ∈ N.feasible ∧
      (0 < x ⟨(), 0⟩ → 1 ≤ t) ∧ (0 < x ⟨(), 1⟩ → t ≤ 1) := by
    intro t x
    constructor
    · rintro ⟨hx, hw⟩
      refine ⟨hx, fun h => ?_, fun h => ?_⟩
      · have := hw () 0 1 h; rw [hc0, hc1] at this; exact this
      · have := hw () 1 0 h; rw [hc0, hc1] at this; exact this
    · rintro ⟨hx, h0, h1⟩
      refine ⟨hx, fun i p q hp => ?_⟩
      have hi : i = () := rfl
      subst hi
      fin_cases p <;> fin_cases q
      · exact le_rfl
      · have := h0 hp; change Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 0⟩ ≤
          Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 1⟩
        rw [hc0, hc1]; exact this
      · have := h1 hp; change Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 1⟩ ≤
          Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 0⟩
        rw [hc0, hc1]; exact this
      · exact le_rfl
  have hME : ∀ t : ℝ, N.IsMarketEqPrice τ g0 B t ↔ 0 ≤ t ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a + b = D ∧ (0 < a → 1 ≤ t) ∧ (0 < b → t ≤ 1) ∧ b ≤ B ∧ t * (b - B) = 0 := by
    intro t
    constructor
    · rintro ⟨x, ht, hx, hxB, hs⟩
      obtain ⟨hxF, h0, h1⟩ := (hWE t x).1 hx
      obtain ⟨ha, hb, hab⟩ := (hfeas x).1 hxF
      rw [hG] at hxB hs
      exact ⟨ht, x ⟨(), 0⟩, x ⟨(), 1⟩, ha, hb, hab, h0, h1, hxB, hs⟩
    · rintro ⟨ht, a, b, ha, hb, hab, h0, h1, hbB, hs⟩
      let x : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then a else b
      have hx0 : x ⟨(), 0⟩ = a := rfl
      have hx1 : x ⟨(), 1⟩ = b := rfl
      have hxF : x ∈ N.feasible := (hfeas x).2 ⟨ha, hb, hab⟩
      refine ⟨x, ht, (hWE t x).2 ⟨hxF, by rw [hx0]; exact h0, by rw [hx1]; exact h1⟩, ?_, ?_⟩
      · rw [hG, hx1]; exact hbB
      · rw [hG, hx1]; exact hs
  refine ⟨fun hB0 => ?_, fun hB0 hBD => ?_, fun hBD => ?_, fun hBD => ?_⟩
  · ext t
    simp only [Set.mem_setOf_eq, Set.mem_Ici, hME]
    constructor
    · rintro ⟨ht, a, b, ha, hb, hab, h0, h1, hbB, hs⟩
      exact h0 (by linarith)
    · intro ht
      exact ⟨by linarith, D, 0, hD.le, le_rfl, by ring, fun _ => ht, fun h => absurd h (lt_irrefl 0),
        by linarith, by rw [hB0]; ring⟩
  · ext t
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hME]
    constructor
    · rintro ⟨ht, a, b, ha, hb, hab, h0, h1, hbB, hs⟩
      have ht1 : 1 ≤ t := h0 (by linarith)
      have hbe : b = B := by
        rcases mul_eq_zero.1 hs with h | h
        · linarith
        · linarith
      exact le_antisymm (h1 (by linarith)) ht1
    · rintro rfl
      exact ⟨zero_le_one, D - B, B, by linarith, hB, by ring, fun _ => le_rfl, fun _ => le_rfl,
        le_rfl, by ring⟩
  · ext t
    simp only [Set.mem_setOf_eq, Set.mem_Icc, hME]
    constructor
    · rintro ⟨ht, a, b, ha, hb, hab, h0, h1, hbB, hs⟩
      refine ⟨ht, ?_⟩
      by_contra hgt
      push Not at hgt
      have hb0 : b = 0 := by
        by_contra hne
        exact absurd (h1 (lt_of_le_of_ne hb (Ne.symm hne))) (not_le.2 hgt)
      rw [hb0, hBD] at hs
      have : t * D = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    · rintro ⟨ht0, ht1⟩
      exact ⟨ht0, 0, D, le_rfl, hD.le, by ring, fun h => absurd h (lt_irrefl 0), fun _ => ht1,
        by rw [hBD], by rw [hBD]; ring⟩
  · ext t
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hME]
    constructor
    · rintro ⟨ht, a, b, ha, hb, hab, h0, h1, hbB, hs⟩
      rcases mul_eq_zero.1 hs with h | h
      · exact h
      · linarith
    · rintro rfl
      exact ⟨le_rfl, 0, D, le_rfl, hD.le, by ring, fun h => absurd h (lt_irrefl 0),
        fun _ => zero_le_one, hBD.le, by ring⟩
