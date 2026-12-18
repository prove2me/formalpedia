-- Prove2me | solution 1 for CarbonPricingTraffic.example_3_1_equilibrium_curve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:12.727467+00:00
-- url     : https://prove2.me/submissions/f8a7d16b-017b-4dec-b0ef-377dbaaa1a73

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let g : Unit → N.Flow → N.Flow := fun _ x => x
    let xl : ℝ → N.Flow := fun t ip =>
      if (ip.2 : Fin 2) = 0 then (1 + t) / (2 * t) else (t - 1) / (2 * t)
    (∀ t : ℝ, 1 ≤ t → xl t ∈ N.WE τ g (fun _ => t) ∧ ∀ x ∈ N.WE τ g (fun _ => t), x = xl t) ∧
    (∀ t : ℝ, 1 ≤ t → Inst.totalExt g () (xl t) = 1 / 2 + 1 / (2 * t ^ 2)) ∧
    Filter.Tendsto (fun t => Inst.totalExt g () (xl t)) Filter.atTop (nhds (1 / 2)) := by
  intro N τ g xl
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
  have hc : ∀ (t : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ g (fun _ => t) x ip = τ x ip + t * x ip := by
    intro t x ip
    simp only [Inst.pricedCost, Fintype.univ_unit, Finset.sum_singleton, g]
  have hx0 : ∀ t, xl t ⟨(), 0⟩ = (1 + t) / (2 * t) := fun t => by simp [xl]
  have hx1 : ∀ t, xl t ⟨(), 1⟩ = (t - 1) / (2 * t) := fun t => by simp [xl]
  have hτ0 : ∀ x : N.Flow, τ x ⟨(), 0⟩ = 0 := fun x => by simp [τ]
  have hτ1 : ∀ x : N.Flow, τ x ⟨(), 1⟩ = 1 := fun x => by simp [τ]
  have hGl : ∀ t, 1 ≤ t → Inst.totalExt g () (xl t) = 1 / 2 + 1 / (2 * t ^ 2) := by
    intro t ht
    have : t ≠ 0 := by positivity
    rw [hG, hx0, hx1]; field_simp; ring
  refine ⟨fun t ht => ⟨?_, fun x hx => ?_⟩, hGl, ?_⟩
  · have htp : 0 < t := by linarith
    refine ⟨(hfeas _).2 ⟨?_, ?_, ?_⟩, fun i p q _ => ?_⟩
    · rw [hx0]; positivity
    · rw [hx1]; exact div_nonneg (by linarith) (by positivity)
    · rw [hx0, hx1]; field_simp; ring
    · have hi : i = () := rfl
      subst hi
      have e : ∀ ip : N.Path, Inst.pricedCost τ g (fun _ => t) (xl t) ip = (1 + t) / 2 := by
        intro ip
        rw [hc]
        rcases hall ip with rfl | rfl
        · rw [hτ0 (xl t), hx0]; field_simp; ring
        · rw [hτ1 (xl t), hx1]; field_simp; ring
      rw [e ⟨(), p⟩, e ⟨(), q⟩]
  · obtain ⟨hxF, hW⟩ := hx
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hxF
    have htp : 0 < t := by linarith
    have hcost : ∀ (p q : Fin 2), 0 < x ⟨(), p⟩ →
        τ x ⟨(), p⟩ + t * x ⟨(), p⟩ ≤ τ x ⟨(), q⟩ + t * x ⟨(), q⟩ := by
      intro p q hp
      have := hW () p q hp
      rwa [hc, hc] at this
    have key : x ⟨(), 0⟩ = (1 + t) / (2 * t) := by
      rcases h1.lt_or_eq with h1p | h1z
      · have c1 := hcost 1 0 h1p
        rw [hτ0 x, hτ1 x] at c1
        rcases h0.lt_or_eq with h0p | h0z
        · have c0 := hcost 0 1 h0p
          rw [hτ0 x, hτ1 x] at c0
          rw [eq_div_iff (by positivity)]
          nlinarith
        · rw [← h0z] at c1; nlinarith
      · have hx0' : x ⟨(), 0⟩ = 1 := by linarith
        have c0 := hcost 0 1 (by linarith)
        rw [hτ0 x, hτ1 x, hx0', ← h1z] at c0
        have ht1 : t = 1 := by linarith
        rw [hx0', ht1]; norm_num
    funext ip
    rcases hall ip with rfl | rfl
    · rw [key, hx0]
    · rw [hx1]
      have : t ≠ 0 := htp.ne'
      have e : x ⟨(), 1⟩ = 1 - (1 + t) / (2 * t) := by linarith
      rw [e]; field_simp; ring
  · have hlim : Filter.Tendsto (fun t : ℝ => 1 / 2 + 1 / (2 * t ^ 2)) Filter.atTop (nhds (1 / 2)) := by
      have h := ((Filter.tendsto_pow_atTop (two_ne_zero)).const_mul_atTop (by norm_num : (0:ℝ) < 2)).inv_tendsto_atTop
      have := h.const_add (1 / 2 : ℝ)
      simpa [one_div] using this
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    exact (hGl t ht).symm
