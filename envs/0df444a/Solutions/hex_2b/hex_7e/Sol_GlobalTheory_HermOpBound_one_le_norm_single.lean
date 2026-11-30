-- Prove2me | solution 1 for GlobalTheory.HermOpBound.one_le_norm_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:04:21.810192+00:00
-- url     : https://prove2.me/submissions/79a226c3-683b-4ba2-a6c0-606c6a18b66b

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.HermOpBound
namespace GlobalTheory.HermOpBound
theorem _root_.solution {n : ℕ} (a : Fin n) : 1 ≤ ‖(Pi.single a (1:ℂ) : Fin n → ℂ)‖ := by
  have := norm_le_pi_norm (Pi.single a (1:ℂ) : Fin n → ℂ) a
  simpa using this
end GlobalTheory.HermOpBound
