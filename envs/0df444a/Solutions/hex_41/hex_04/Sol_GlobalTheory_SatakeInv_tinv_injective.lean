-- Prove2me | solution 1 for GlobalTheory.SatakeInv.tinv_injective
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:08:10.786059+00:00
-- url     : https://prove2.me/submissions/9d4f67c6-2360-453e-a566-5a1e36894a74

import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GlobalTheory.SatakeInv Matrix
end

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
theorem _root_.solution : Function.Injective (tinv : GL (Fin r) K → GL (Fin r) K)  := by
  intro a b h
  have h2 := congrArg (fun u : GL (Fin r) K => (u : Matrix (Fin r) (Fin r) K)) h
  have h3 : ((a⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) = ((b⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) :=
    Matrix.transpose_injective h2
  exact inv_injective (Units.ext h3)

