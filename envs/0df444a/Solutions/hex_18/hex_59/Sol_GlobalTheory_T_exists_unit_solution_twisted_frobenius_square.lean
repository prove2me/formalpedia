-- Prove2me | solution 1 for GlobalTheory.T.exists_unit_solution_twisted_frobenius_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:46:16.917499+00:00
-- url     : https://prove2.me/submissions/1beba4bb-1bd8-4429-a232-185c4c75c86a

import Mathlib
import Definitions.hex_51.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitSolutionTwistedFrobeniusSquare
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_a0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitSolutionTwistedFrobeniusSquareStatement
import Theorems.hex_c4.hex_66.Thm_GlobalTheory_Honda_unit_solution_twisted_frobenius


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K] (l : ℕ) (σ : K →+* K), Unr K l σ → ResAlg K → ∀ c : K, ‖c‖ = 1 → ∃ ε : K, ‖ε‖ = 1 ∧ ε = c * (σ ^ 2) ε := by
  first | exact @GlobalTheory.Honda.unit_solution_twisted_frobenius | exact GlobalTheory.Honda.unit_solution_twisted_frobenius | (intros; apply GlobalTheory.Honda.unit_solution_twisted_frobenius <;> assumption)
end _root_.GlobalTheory.T
