-- Prove2me | solution 1 for QuantumEquilibria.quantum_state_stable_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:24:28.142484+00:00
-- url     : https://prove2.me/submissions/cd147608-88e9-4462-9a88-819bbfc4c0f6

import Mathlib
import Definitions.hex_ca.hex_89.Def_QuantumEquilibria_Defs
namespace QuantumEquilibria
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : H →L[ℝ] H) (hP : IsStarProjection P) (v v' : H)
    (hv : P v = v) (hv1 : ‖v‖ = 1) (hv'1 : ‖v'‖ = 1)
    (hker : P (v' - inner ℝ v v' • v) = 0)
    (hclose : 0 < inner ℝ v v') :
    ∃ c : ℝ, 0 < c ∧ P v' = c • v := by
  refine ⟨inner ℝ v v', hclose, ?_⟩
  have h : P v' = P (v' - inner ℝ v v' • v) + inner ℝ v v' • P v := by
    rw [map_sub, map_smul]; abel
  rw [h, hker, hv, zero_add]
end QuantumEquilibria
