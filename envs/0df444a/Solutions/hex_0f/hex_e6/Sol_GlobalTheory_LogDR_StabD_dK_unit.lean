-- Prove2me | solution 1 for GlobalTheory.LogDR.StabD.dK_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:33:19.532989+00:00
-- url     : https://prove2.me/submissions/3104ae5b-ad3d-4f6f-986e-9411a4803dfb

import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_be.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFormsDifferentialClosed
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.StabD
variable {K : Type} [Field K]
namespace GlobalTheory.LogDR.StabD
theorem _root_.solution (u : Kˣ) : dK (u : K) = (u : K) • dlog u := by
  rw [dlog, smul_smul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ u.ne_zero, one_smul]
end GlobalTheory.LogDR.StabD
