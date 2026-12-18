-- Prove2me | solution 1 for CarbonPricingTraffic.proposition_4_1_costs_unique_needs_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:48:30.154694+00:00
-- url     : https://prove2.me/submissions/eed21b5f-590c-4f62-8c69-389bf7a299ef

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then x ⟨(), 1⟩ else 1 - x ⟨(), 0⟩
    let x : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let y : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    Continuous τ ∧ (∀ u v : N.Flow, ∑ ip, (τ u ip - τ v ip) * (u ip - v ip) = 0) ∧
      (∀ u ∈ N.feasible, ∀ ip, 0 ≤ τ u ip) ∧ (∀ u ∈ N.feasible, N.IsWardrop τ u) ∧
      N.IsWardrop τ x ∧ N.IsWardrop τ y ∧
      ∑ ip, τ x ip * x ip = 0 ∧ ∑ ip, τ y ip * y ip = 1 := by
  intro N τ x y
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
  have hfeas : ∀ u : N.Flow, u ∈ N.feasible ↔ 0 ≤ u ⟨(), 0⟩ ∧ 0 ≤ u ⟨(), 1⟩ ∧
      u ⟨(), 0⟩ + u ⟨(), 1⟩ = 1 := by
    intro u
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
      · show ∑ p : Fin 2, u ⟨i, p⟩ = 1
        rw [Fin.sum_univ_two]; exact hs
  have hτ0 : ∀ u : N.Flow, τ u ⟨(), 0⟩ = u ⟨(), 1⟩ := fun u => by
    show (if (0 : Fin 2) = 0 then u ⟨(), 1⟩ else 1 - u ⟨(), 0⟩) = _
    simp
  have hτ1 : ∀ u : N.Flow, τ u ⟨(), 1⟩ = 1 - u ⟨(), 0⟩ := fun u => by
    show (if (1 : Fin 2) = 0 then u ⟨(), 1⟩ else 1 - u ⟨(), 0⟩) = _
    simp
  have hx0 : x ⟨(), 0⟩ = 1 := by show (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) = 1; simp
  have hx1 : x ⟨(), 1⟩ = 0 := by show (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0; simp
  have hy0 : y ⟨(), 0⟩ = 0 := by show (if (0 : Fin 2) = 0 then (0 : ℝ) else 1) = 0; simp
  have hy1 : y ⟨(), 1⟩ = 1 := by show (if (1 : Fin 2) = 0 then (0 : ℝ) else 1) = 1; simp
  have hW : ∀ u ∈ N.feasible, N.IsWardrop τ u := by
    intro u hu
    obtain ⟨-, -, hs⟩ := (hfeas u).1 hu
    have heq : τ u ⟨(), 0⟩ = τ u ⟨(), 1⟩ := by rw [hτ0, hτ1]; linarith
    refine ⟨hu, fun i p q _ => ?_⟩
    rcases hall ⟨i, p⟩ with hp | hp <;> rcases hall ⟨i, q⟩ with hq | hq <;> rw [hp, hq] <;>
      linarith
  have hxF : x ∈ N.feasible := (hfeas x).2 ⟨by rw [hx0]; norm_num, by rw [hx1], by
    rw [hx0, hx1]; norm_num⟩
  have hyF : y ∈ N.feasible := (hfeas y).2 ⟨by rw [hy0], by rw [hy1]; norm_num, by
    rw [hy0, hy1]; norm_num⟩
  refine ⟨?_, fun u v => ?_, fun u hu ip => ?_, hW, hW x hxF, hW y hyF, ?_, ?_⟩
  · refine continuous_pi fun ip => ?_
    rcases hall ip with rfl | rfl
    · have : (fun u : N.Flow => τ u ⟨(), 0⟩) = fun u => u ⟨(), 1⟩ := funext hτ0
      rw [this]; fun_prop
    · have : (fun u : N.Flow => τ u ⟨(), 1⟩) = fun u => 1 - u ⟨(), 0⟩ := funext hτ1
      rw [this]; fun_prop
  · rw [hsum, hτ0, hτ0, hτ1, hτ1]; ring
  · obtain ⟨h0, h1, hs⟩ := (hfeas u).1 hu
    rcases hall ip with rfl | rfl
    · rw [hτ0]; exact h1
    · rw [hτ1]; linarith
  · rw [hsum, hτ0, hτ1, hx0, hx1]; norm_num
  · rw [hsum, hτ0, hτ1, hy0, hy1]; norm_num
