-- Prove2me | solution 1 for WeakCosmicCensorship.secondFundForm_linear_zero
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:55:13.315864+00:00
-- url     : https://prove2.me/submissions/c36a2798-9024-4bf3-9c28-b6d82466fab4

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- Along a linear embedding of a constant metric the second fundamental form vanishes. -/
theorem solution (G : Matrix (Fin 4) (Fin 4) ℝ) (M : Coords3 →L[ℝ] Coords)
    (n : Coords3 → Coords) (x : Coords3) (a b : Fin 3) :
    secondFundForm (fun _ => G) (⇑M) n x a b = 0 := by
  have hjac : ∀ (A : Fin 4) (c : Fin 3),
      (fun y : Coords3 => jac34 (⇑M) y A c) = fun _ => M (dir3 c) A := by
    intro A c
    funext y
    have hM : fderiv ℝ (⇑M) y = M := (ContinuousLinearMap.hasFDerivAt M).fderiv
    simp only [jac34, pd3, Matrix.of_apply]
    rw [fderiv_apply (M.differentiableAt) A, hM]
    rfl
  have hchr : ∀ A C D : Fin 4, christoffel (fun _ : Coords => G) A C D = fun _ => 0 := by
    intro A C D
    funext z
    simp [christoffel, pd]
  simp [secondFundForm, Matrix.of_apply, hjac, pd3, hchr]
