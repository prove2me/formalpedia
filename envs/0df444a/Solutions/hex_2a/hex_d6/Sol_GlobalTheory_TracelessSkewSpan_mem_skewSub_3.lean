-- Prove2me | solution 3 for GlobalTheory.TracelessSkewSpan.mem_skewSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:12.57931+00:00
-- url     : https://prove2.me/submissions/1ba99eb7-4b6a-4888-bc43-5076e411a0b7

import Mathlib
import Definitions.hex_80.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpanned
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.TracelessSkewSpan
variable {r : ℕ}
theorem solution {A Y : Matrix (Fin r) (Fin r) ℂ} :
    Y ∈ skewSub A ↔ Yᵀ * A + A * Y.map (starRingEnd ℂ) = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold skewSub; try unfold Y.map; try unfold starRingEnd; first | tauto | simp_all | grind | aesop)
