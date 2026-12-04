-- Prove2me | solution 1 for GlobalTheory.InvRatFun.dvd_shift_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:05.005659+00:00
-- url     : https://prove2.me/submissions/45ad3ed0-8668-4a79-83d4-7390422e8134

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_9e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedShiftFixedRatioConstDomain
import Theorems.hex_bf.hex_71.Thm_GlobalTheory_InvRatFun_shift_eq_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
open GlobalTheory GlobalTheory.InvRatFun
variable {F : Type} [Field F] [CharZero F]
namespace GlobalTheory.InvRatFun
theorem _root_.solution {s : F ≃+* F} {t : F} {P Q r : F[X]} (hQ : Q ≠ 0)
    (hPQ : Q * shift s t P = shift s t Q * P) (hr : Q ∣ r * P) : Q ∣ shift s t r * P := by
  obtain ⟨w, hw⟩ := map_dvd (shift s t) hr
  rw [map_mul] at hw
  have hAQ : shift s t Q ≠ 0 := (shift_eq_zero_iff s t Q).not.mpr hQ
  refine ⟨w, ?_⟩
  apply mul_left_cancel₀ hAQ
  linear_combination (-(shift s t r)) * hPQ + Q * hw
end GlobalTheory.InvRatFun
