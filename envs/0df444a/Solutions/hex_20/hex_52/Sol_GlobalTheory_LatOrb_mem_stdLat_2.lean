-- Prove2me | solution 2 for GlobalTheory.LatOrb.mem_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:39:34.023048+00:00
-- url     : https://prove2.me/submissions/6559c0f0-f540-44e6-9903-7d1e2013a488

import Mathlib
import Definitions.hex_ea.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMatLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatOrb
open Polynomial Matrix
variable (O : Type) {K : Type} [CommRing O] [Field K] [Algebra O K]
variable {O}
theorem solution {n : ℕ} (v : Fin n → K) : v ∈ stdLat O n ↔ ∀ i, v i ∈ (algebraMap O K).range := by 
  exact Iff.rfl
