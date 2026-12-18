-- Prove2me | solution 1 for CarbonPricingTraffic.example_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:35:05.660134+00:00
-- url     : https://prove2.me/submissions/9c87c014-9ed1-4713-866a-6bdef1e944ee

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let g : Unit → N.Flow → N.Flow := fun _ x => x
    N.BudgetFeasible g (fun _ => 1 / 2) ∧
      (∀ x ∈ N.feasible, N.Respects g (fun _ => 1 / 2) x → ∀ ip, x ip = 1 / 2) ∧
      ¬ N.BudgetImplementable τ g (fun _ => 1 / 2) ∧
      ∀ B : Unit → ℝ, N.StrictlyFeasible g B → N.BudgetImplementable τ g B := by
  intro N τ g
  -- sums over the two paths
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
      0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧ x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 := by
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
  have hG : ∀ x : N.Flow, Inst.totalExt g () x = x ⟨(), 0⟩ ^ 2 + x ⟨(), 1⟩ ^ 2 := by
    intro x
    simp only [Inst.totalExt]
    rw [hsum]; simp only [g]; ring
  have hGmin : ∀ x ∈ N.feasible, 1 / 2 ≤ Inst.totalExt g () x := by
    intro x hx
    obtain ⟨-, -, hs⟩ := (hfeas x).1 hx
    rw [hG]; nlinarith [sq_nonneg (x ⟨(), 0⟩ - x ⟨(), 1⟩)]
  have hc : ∀ (t : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ g (fun _ => t) x ip = τ x ip + t * x ip := by
    intro t x ip
    simp only [Inst.pricedCost, Fintype.univ_unit, Finset.sum_singleton, g]
  refine ⟨⟨fun _ => by norm_num, fun _ => 1 / 2, (hfeas _).2 ⟨by norm_num, by norm_num, by norm_num⟩,
    fun j => ?_⟩, ?_, ?_, ?_⟩
  · rw [hG]; norm_num
  · intro x hx hR ip
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx
    have := hR ()
    rw [hG] at this
    have hx0 : x ⟨(), 0⟩ = 1 / 2 := by nlinarith [sq_nonneg (x ⟨(), 0⟩ - x ⟨(), 1⟩)]
    rcases hall ip with rfl | rfl
    · exact hx0
    · linarith
  · rintro ⟨-, x, ⟨price, hp0, hW⟩, hR⟩
    have hxF : x ∈ N.feasible := hW.1
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hxF
    have := hR ()
    rw [hG] at this
    have hx1 : x ⟨(), 1⟩ = 1 / 2 := by nlinarith [sq_nonneg (x ⟨(), 0⟩ - x ⟨(), 1⟩)]
    have hx0 : x ⟨(), 0⟩ = 1 / 2 := by linarith
    have hw := hW.2 () 1 0 (by rw [hx1]; norm_num)
    have hp : price = fun _ => price () := funext fun u => rfl
    rw [hp, hc, hc] at hw
    simp only [τ] at hw
    rw [hx0, hx1] at hw
    norm_num at hw
  · rintro B ⟨hB0, x, hx, hSR⟩
    have hBgt : 1 / 2 < B () := lt_of_le_of_lt (hGmin x hx) (hSR ())
    set δ := B () - 1 / 2 with hδ
    have hδ0 : 0 < δ := by linarith
    set t := 1 + 1 / δ with ht
    have ht1 : 1 < t := by have : 0 < 1 / δ := by positivity
                           linarith
    have htpos : 0 < t := by linarith
    let y : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then (1 + t) / (2 * t) else (t - 1) / (2 * t)
    have hy0 : y ⟨(), 0⟩ = (1 + t) / (2 * t) := rfl
    have hy1 : y ⟨(), 1⟩ = (t - 1) / (2 * t) := rfl
    have hyF : y ∈ N.feasible := by
      rw [hfeas, hy0, hy1]
      refine ⟨by positivity, div_nonneg (by linarith) (by positivity), ?_⟩
      field_simp; ring
    refine ⟨hB0, y, ⟨fun _ => t, fun _ => htpos.le, hyF, fun i p q _ => ?_⟩, fun j => ?_⟩
    · have hcost : ∀ r : Fin 2, Inst.pricedCost τ g (fun _ => t) y ⟨i, r⟩ = (1 + t) / 2 := by
        intro r
        rw [hc]
        have hi : i = () := rfl
        subst hi
        fin_cases r
        · show τ y ⟨(), 0⟩ + t * y ⟨(), 0⟩ = (1 + t) / 2
          rw [hy0]; simp only [τ]; norm_num; field_simp
        · show τ y ⟨(), 1⟩ + t * y ⟨(), 1⟩ = (1 + t) / 2
          rw [hy1]; simp only [τ]; norm_num; field_simp; ring
      rw [hcost p, hcost q]
    · have hj : j = () := rfl
      subst hj
      rw [hG, hy0, hy1]
      have hkey : ((1 + t) / (2 * t)) ^ 2 + ((t - 1) / (2 * t)) ^ 2 = 1 / 2 + 1 / (2 * t ^ 2) := by
        field_simp; ring
      rw [hkey]
      have h1 : 1 / (2 * t ^ 2) ≤ 1 / (2 * t) := by
        apply one_div_le_one_div_of_le (by positivity); nlinarith
      have h2 : 1 / (2 * t) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have : t * δ = δ + 1 := by rw [ht]; field_simp
        nlinarith
      linarith
