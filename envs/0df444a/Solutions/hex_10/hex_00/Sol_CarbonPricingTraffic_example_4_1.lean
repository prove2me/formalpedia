-- Prove2me | solution 1 for CarbonPricingTraffic.example_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:44:33.325051+00:00
-- url     : https://prove2.me/submissions/43ed0418-230d-4703-b4de-29d3d828955c

import Mathlib
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let y : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    N.BudgetFeasible (N.single g0) (fun _ => 0) ∧
      ∀ B : ℝ, 0 < B →
        N.FlowImplementable τ (N.single g0) y ∧ N.Respects (N.single g0) (fun _ => B) y ∧
          ¬ N.IsOptimalP (fun x => ∑ ip, τ x ip * x ip) (fun (_ : Unit) x => ∑ ip, g0 ip * x ip)
            (fun (_ : Unit) => B) y := by
  intro N τ g0 y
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
  have hG : ∀ x : N.Flow, Inst.totalExt (N.single g0) () x = x ⟨(), 0⟩ := by
    intro x
    simp only [Inst.totalExt, Inst.single]
    rw [hsum]; simp [g0]
  have hyF : y ∈ N.feasible := (hfeas y).2 ⟨by simp [y], by simp [y], by simp [y]⟩
  have hy0 : y ⟨(), 0⟩ = 0 := rfl
  refine ⟨⟨fun _ => le_rfl, y, hyF, fun j => by rw [hG]; exact le_of_eq hy0⟩, fun B hB => ⟨?_, fun j => ?_, ?_⟩⟩
  · refine ⟨fun _ => 1, fun _ => zero_le_one, hyF, fun i p q _ => ?_⟩
    have hi : i = () := rfl
    subst hi
    have hc : ∀ r : Fin 2, Inst.pricedCost τ (N.single g0) (fun _ => 1) y ⟨(), r⟩ = 1 := by
      intro r
      simp only [Inst.pricedCost, Inst.single, Fintype.univ_unit, Finset.sum_singleton, τ, g0]
      fin_cases r <;> norm_num
    rw [hc p, hc q]
  · rw [hG, hy0]; exact hB.le
  · rintro ⟨-, hopt⟩
    set m := min B 1 with hm
    have hm0 : 0 < m := lt_min hB one_pos
    have hm1 : m ≤ 1 := min_le_right _ _
    let z : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then m else 1 - m
    have hzF : z ∈ N.feasible := (hfeas z).2 ⟨by simp [z]; exact hm0.le, by simp [z]; linarith,
      by simp [z]⟩
    have hzP : z ∈ N.feasibleP (fun (_ : Unit) x => ∑ ip, g0 ip * x ip) (fun (_ : Unit) => B) := by
      refine ⟨hzF, fun j => ?_⟩
      beta_reduce
      rw [hsum]; simp [g0, z]; exact min_le_left _ _
    have := hopt z hzP
    beta_reduce at this
    rw [hsum, hsum] at this
    simp [τ, y, z] at this
    linarith
