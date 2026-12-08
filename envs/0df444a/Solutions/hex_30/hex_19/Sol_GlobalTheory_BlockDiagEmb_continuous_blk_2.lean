-- Prove2me | solution 2 for GlobalTheory.BlockDiagEmb.continuous_blk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:06:10.179684+00:00
-- url     : https://prove2.me/submissions/f7e058ce-4b9a-4145-aca9-f6f1d8818888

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
theorem solution : Continuous (blk T) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold blk; first | fun_prop | continuity | measurability | simp_all | aesop)
