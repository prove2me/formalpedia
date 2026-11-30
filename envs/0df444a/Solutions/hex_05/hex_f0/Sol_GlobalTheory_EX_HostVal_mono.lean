-- Prove2me | solution 1 for GlobalTheory.EX.HostVal.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:06:55.995052+00:00
-- url     : https://prove2.me/submissions/ce952398-7b12-4160-895e-c6a5c1d2e2d5

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab NumberField
open GlobalTheory.EX.HostVal
variable {s : Scale} {C8 : ℝ} {R : Ranks} {H : Host R}
namespace GlobalTheory.EX.HostVal
theorem _root_.solution (h : HostVal s C8 H) {C8' : ℝ} (hC : C8 ≤ C8') : HostVal s C8' H := by
  have hN : (1 : ℝ) ≤ (H.QS : ℝ) * H.q * H.d := by
    have : 0 < H.QS * H.q * H.d := Nat.mul_pos (Nat.mul_pos H.QS_pos H.hyp.1.pos) H.hyp.2.1.pos
    exact_mod_cast this
  have m := Real.rpow_le_rpow_of_exponent_le hN hC
  obtain ⟨a, b, c, ⟨d1, d2⟩, e, f, g, i, j1, j2, j3⟩ := h
  exact ⟨a, b, c, ⟨d1.trans m, d2.trans m⟩, e, f, g, i, j1.trans hC, j2.trans hC,
    j3.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))⟩
end GlobalTheory.EX.HostVal
