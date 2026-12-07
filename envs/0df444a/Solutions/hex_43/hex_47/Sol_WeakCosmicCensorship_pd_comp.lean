-- Prove2me | solution 1 for WeakCosmicCensorship.pd_comp
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-07T00:19:00.120991+00:00
-- url     : https://prove2.me/submissions/a530ad87-c51a-42b0-bce7-399b59ef0609

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework

open Set StrongCosmicCensorship

/-- The four-dimensional chain rule for the chart derivative: differentiating `φ ∘ F` composes the
ambient gradient of `φ` with the Jacobian of `F`. -/
theorem solution (a : Fin 4) (φ : Coords → ℝ) (F : Coords → Coords) (x : Coords)
    (hφ : DifferentiableAt ℝ φ (F x)) (hF : DifferentiableAt ℝ F x) :
    pd a (fun y => φ (F y)) x = ∑ A : Fin 4, pd A φ (F x) * jac F x A a := by
  have hsingle : ∀ A : Fin 4, (fun j : Fin 4 => if A = j then 1 else 0) = dir A := by
    intro A
    funext j
    by_cases hj : j = A
    · subst hj; simp [dir]
    · simp [dir, Ne.symm hj]
  have hfun : (fun y => φ (F y)) = φ ∘ F := rfl
  have hderiv : HasFDerivAt (φ ∘ F) ((fderiv ℝ φ (F x)).comp (fderiv ℝ F x)) x :=
    hφ.hasFDerivAt.comp x hF.hasFDerivAt
  have h1 : pd a (fun y => φ (F y)) x
      = fderiv ℝ φ (F x) (fderiv ℝ F x (dir a)) := by
    rw [hfun]
    simp only [pd, hderiv.fderiv, ContinuousLinearMap.comp_apply]
  have hlin : ∀ v : Coords, fderiv ℝ φ (F x) v = ∑ A : Fin 4, v A * pd A φ (F x) := by
    intro v
    show (fderiv ℝ φ (F x)).toLinearMap v
      = ∑ A : Fin 4, v A * (fderiv ℝ φ (F x)).toLinearMap (dir A)
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [smul_eq_mul]
    rw [hsingle A]
  rw [h1, hlin]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [show (fderiv ℝ F x (dir a)) A = jac F x A a from by
    simp [jac, pd, fderiv_apply hF A]]
  ring
