-- Prove2me | solution 1 for FiniteEnergyPlane.lipschitzOnWith_mul_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T17:28:03.99579+00:00
-- url     : https://prove2.me/submissions/919bc72d-e719-401f-a856-4a27809c9cd9

import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz



namespace FiniteEnergyPlane

open scoped NNReal

/-- On a set `s`, the product of two bounded Lipschitz maps into a normed ring is Lipschitz:
if `u`, `v` are `Kᵤ`-, `Kᵥ`-Lipschitz on `s` with `‖u‖ ≤ Mᵤ`, `‖v‖ ≤ Mᵥ` there, then `u * v` is
`(Mᵤ Kᵥ + Mᵥ Kᵤ)`-Lipschitz on `s`. -/
theorem lipschitzOnWith_mul_of_bounded_aux {X R : Type*} [PseudoMetricSpace X]
    [NonUnitalSeminormedRing R] {u v : X → R} {s : Set X} {Ku Kv Mu Mv : ℝ≥0}
    (hu : LipschitzOnWith Ku u s) (hv : LipschitzOnWith Kv v s) (hMu : ∀ x ∈ s, ‖u x‖ ≤ Mu)
    (hMv : ∀ x ∈ s, ‖v x‖ ≤ Mv) :
    LipschitzOnWith (Mu * Kv + Mv * Ku) (fun x => u x * v x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm]
  have h : u x * v x - u y * v y = u x * (v x - v y) + (u x - u y) * v y := by
    rw [mul_sub, sub_mul]; abel
  rw [h]
  calc ‖u x * (v x - v y) + (u x - u y) * v y‖
      ≤ ‖u x‖ * ‖v x - v y‖ + ‖u x - u y‖ * ‖v y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ Mu * (Kv * dist x y) + (Ku * dist x y) * Mv := by
        gcongr
        · exact hMu x hx
        · rw [← dist_eq_norm]; exact hv.dist_le_mul x hx y hy
        · rw [← dist_eq_norm]; exact hu.dist_le_mul x hx y hy
        · exact hMv y hy
    _ = ((Mu * Kv + Mv * Ku : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped NNReal

theorem solution {X R : Type*} [PseudoMetricSpace X]
    [NonUnitalSeminormedRing R] {u v : X → R} {s : Set X} {Ku Kv Mu Mv : ℝ≥0}
    (hu : LipschitzOnWith Ku u s) (hv : LipschitzOnWith Kv v s) (hMu : ∀ x ∈ s, ‖u x‖ ≤ Mu)
    (hMv : ∀ x ∈ s, ‖v x‖ ≤ Mv) :
    LipschitzOnWith (Mu * Kv + Mv * Ku) (fun x => u x * v x) s :=
  lipschitzOnWith_mul_of_bounded_aux hu hv hMu hMv
