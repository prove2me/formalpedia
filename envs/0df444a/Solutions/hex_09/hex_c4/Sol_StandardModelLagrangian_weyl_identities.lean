-- Prove2me | solution 1 for StandardModelLagrangian.weyl_identities
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:05:18.616829+00:00
-- url     : https://prove2.me/submissions/6f42cf1a-751a-45d1-9d7e-71b5b43e4fef

import Definitions.hex_50.hex_9f.Def_StandardModelLagrangian_Weyl
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace StandardModelLagrangian

open scoped Matrix

/-- Eq. (9): the Pauli matrices are traceless, `tr(σ^i) = 0` for `i = 1, 2, 3`;
`σ^μ† = σ^μ` for all four; and `tr(σ^μ σ^ν) = 2 δ^{μν}`. -/
theorem _root_.solution :
    (∀ i : Fin 4, 2 ≤ (i : ℕ) → (sigmaMu i).trace = 0)
      ∧ (∀ μ : Fin 4, Matrix.IsHermitian (sigmaMu μ))
      ∧ (∀ μ ν : Fin 4, (sigmaMu μ * sigmaMu ν).trace = 2 * delta4 μ ν)  := by
  refine ⟨fun i hi => ?_, fun μ => ?_, fun μ ν => ?_⟩
  · fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · simp [sigmaMu, Matrix.trace_fin_two]
    · simp [sigmaMu, Matrix.trace_fin_two]
  · unfold Matrix.IsHermitian
    ext a b
    fin_cases μ <;> fin_cases a <;> fin_cases b <;> simp [sigmaMu, Matrix.conjTranspose_apply]
  · fin_cases μ <;> fin_cases ν <;>
      simp [sigmaMu, delta4, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num


end StandardModelLagrangian

