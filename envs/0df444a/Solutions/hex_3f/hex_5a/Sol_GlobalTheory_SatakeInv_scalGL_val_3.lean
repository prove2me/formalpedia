-- Prove2me | solution 3 for GlobalTheory.SatakeInv.scalGL_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:52:58.323748+00:00
-- url     : https://prove2.me/submissions/46be46e2-f5e0-43b3-8eec-8deb5c2990ee

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open Matrix
variable {K : Type} [Field K] {r : ℕ}
theorem solution (c : Kˣ) :
    ((scalGL c : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) = Matrix.scalar (Fin r) (c : K) := by 
  rfl
