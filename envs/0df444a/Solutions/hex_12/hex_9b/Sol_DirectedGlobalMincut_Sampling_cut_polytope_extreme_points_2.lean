-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.cut_polytope_extreme_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:10:50.574002+00:00
-- url     : https://prove2.me/submissions/28ad8b9f-9bdc-4c3d-a678-f3854d3ea296

import Mathlib
import Theorems.hex_bc.hex_3e.Thm_DirectedGlobalMincut_Sampling_cut_polytope_integral
import Theorems.hex_0b.hex_fd.Thm_DirectedGlobalMincut_Sampling_cut_polytope_indegree

open Classical
open DirectedGlobalMincut.Sampling

namespace CPE

variable {m : ℕ}

lemma zero_one_extreme (R : Finset (Fin m)) (y z : Fin m → ℝ)
    (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hyz : a • y + b • z = incidence R) : y = incidence R ∧ z = incidence R := by
  have key : ∀ e, y e = incidence R e ∧ z e = incidence R e := by
    intro e
    have he := congrFun hyz e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
    obtain ⟨y0, y1⟩ := hy e
    obtain ⟨z0, z1⟩ := hz e
    by_cases hR : e ∈ R
    · simp only [incidence, hR, if_true] at he ⊢
      have h1 : a * (1 - y e) + b * (1 - z e) = 0 := by linear_combination hab - he
      have h2 : 0 ≤ a * (1 - y e) := mul_nonneg ha.le (by linarith)
      have h3 : 0 ≤ b * (1 - z e) := mul_nonneg hb.le (by linarith)
      have h4 : a * (1 - y e) = 0 := by linarith
      have h5 : b * (1 - z e) = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h | h
      · linarith
      rcases mul_eq_zero.1 h5 with h' | h'
      · linarith
      constructor <;> linarith
    · simp only [incidence, hR, if_false] at he ⊢
      have h2 : 0 ≤ a * y e := mul_nonneg ha.le y0
      have h3 : 0 ≤ b * z e := mul_nonneg hb.le z0
      have h4 : a * y e = 0 := by linarith
      have h5 : b * z e = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h | h
      · linarith
      rcases mul_eq_zero.1 h5 with h' | h'
      · linarith
      exact ⟨h, h'⟩
  exact ⟨funext fun e => (key e).1, funext fun e => (key e).2⟩

end CPE

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) :
    let P : Set (Fin m → ℝ) := {h | (∀ e, 0 ≤ h e) ∧ ∑ e, h e = (n : ℝ) - 1 ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S}
    P.extremePoints ℝ = {x | x ∈ P ∧ ∃ R : Finset (Fin m), x = incidence R} := by
  intro P
  have hint := cut_polytope_integral G r T hT
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, hint.2 x hx⟩
  · rintro ⟨hxP, R, rfl⟩
    rw [mem_extremePoints]
    refine ⟨hxP, fun y hy z hz hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, hyz⟩ := hseg
    have bnd : ∀ w ∈ P, ∀ e, 0 ≤ w e ∧ w e ≤ 1 := by
      intro w hw e
      exact ⟨hw.1 e, (cut_polytope_indegree G r T hT w hw.1 hw.2.1 hw.2.2).2.2.2 e⟩
    exact CPE.zero_one_extreme R y z (bnd y hy) (bnd z hz) a b ha hb hab hyz
