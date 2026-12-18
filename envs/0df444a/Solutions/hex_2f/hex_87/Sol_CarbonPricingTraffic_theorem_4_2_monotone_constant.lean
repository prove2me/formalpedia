-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_4_2_monotone_constant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:45:25.165019+00:00
-- url     : https://prove2.me/submissions/676fffcc-d58d-4b85-817e-9ad95b7b81a5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_1f.hex_99.Thm_CarbonPricingTraffic_theorem_4_2_monotone

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip)
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects (Inst.constExt g0) B y)
    (hU : ∑ j, Inst.totalExt (Inst.constExt g0) j y / B j < 1) :
    (∀ j, 0 ≤ (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((1 - ∑ k, Inst.totalExt (Inst.constExt g0) k y / B k) * B j)) ∧
    (N.WE τ (Inst.constExt g0) (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((1 - ∑ k, Inst.totalExt (Inst.constExt g0) k y / B k) * B j))).Nonempty ∧
    (∀ x ∈ N.WE τ (Inst.constExt g0) (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((1 - ∑ k, Inst.totalExt (Inst.constExt g0) k y / B k) * B j)),
      N.Respects (Inst.constExt g0) B x) ∧
    N.StrictlyImplementable τ (Inst.constExt g0) B := by
  have hsm : ∀ j, IsSmooth N (Inst.constExt g0 j) 1 0 := by
    intro j
    refine ⟨one_pos, le_refl 0, zero_lt_one, fun x _ ip => hg0 j ip, fun x _ z _ => ?_⟩
    simp only [Inst.constExt, one_mul, zero_mul, add_zero]
    exact le_refl _
  have hg : ∀ j, ContinuousOn (Inst.constExt g0 j) N.feasible := fun j =>
    continuousOn_const (c := fun ip => g0 j ip)
  have h := theorem_4_2_monotone N τ hmon hτ (Inst.constExt g0) hg (fun _ => 1) (fun _ => 0) hsm
    B hB y hy hyB 1 hU
  have e1 : ∀ j, (1 - ∑ k, Inst.totalExt (Inst.constExt g0) k y / B k) * (fun _ => (1:ℝ)) j * B j =
      (1 - ∑ k, Inst.totalExt (Inst.constExt g0) k y / B k) * B j := fun j => by simp
  have e2 : (fun j => (1:ℝ) * ((fun _ => (1:ℝ)) j / (1 - (fun _ => (0:ℝ)) j)) * B j) = B := by
    funext j; simp
  simp only [e1] at h
  rw [e2] at h
  exact h
