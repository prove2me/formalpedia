-- Prove2me | solution 1 for GlobalTheory.BlockDiagEmb.blk_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:52:28.385077+00:00
-- url     : https://prove2.me/submissions/1ecab770-a3dd-4fef-9276-66cee6a09533

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_e2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBlockDiagUnitaryProductHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.BlockDiagEmb
variable {n : ℕ} {σ ι : Type} [Fintype σ] {π : σ → ι} {m : ι → ℕ}
variable {T : ∀ s, Matrix (Fin n) (Fin (m (π s))) ℂ}
namespace GlobalTheory.BlockDiagEmb
theorem _root_.solution (h1 : ∀ s, (T s)ᴴ * T s = 1) (k : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ) :
    (blk T k).trace = ∑ s, (k (π s)).trace := by
  unfold blk
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
end GlobalTheory.BlockDiagEmb
