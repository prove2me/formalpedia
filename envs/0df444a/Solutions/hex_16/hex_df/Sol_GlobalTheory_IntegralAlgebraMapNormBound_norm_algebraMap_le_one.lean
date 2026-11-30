-- Prove2me | solution 1 for GlobalTheory.IntegralAlgebraMapNormBound.norm_algebraMap_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:36:50.823953+00:00
-- url     : https://prove2.me/submissions/57c39b52-05fd-4b73-85a7-6b9fa607b044

import Mathlib
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapLeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralAlgebraMapNormBound
open Polynomial
namespace GlobalTheory.IntegralAlgebraMapNormBound
theorem _root_.solution {l : ℕ} [Fact (Nat.Prime l)] (c : ℤ_[l]) :
    ‖algebraMap ℤ_[l] (PadicAlgCl l) c‖ ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (PadicAlgCl l)]
  have h1 : ‖algebraMap ℚ_[l] (PadicAlgCl l) (algebraMap ℤ_[l] ℚ_[l] c)‖
      = ‖algebraMap ℤ_[l] ℚ_[l] c‖ := PadicAlgCl.norm_extends l _
  rw [h1]
  exact PadicInt.norm_le_one c
end GlobalTheory.IntegralAlgebraMapNormBound
