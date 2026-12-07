-- Prove2me | solution 2 for GlobalTheory.TracelessSkewSpan.mem_skewSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:49.060248+00:00
-- url     : https://prove2.me/submissions/bca5f77b-4ea5-4289-962f-14951dfafdc3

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
  exact Iff.rfl
