-- Prove2me | solution 1 for Formalism.L2.Th1.B.Iso.second_derivative_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:40:55.376607+00:00
-- url     : https://prove2.me/submissions/01277610-aba9-4977-91cf-c62138c24d95

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_19.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LinearCoeffLogShiftedWeierstrass
import Theorems.hex_67.hex_02.Thm_Formalism_L2_Th1_B_Iso_dz_nsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Iso
open PowerSeries
open Formalism.L2.Th1.C (wpShift HasSecondLogDeriv)
variable {K : Type} [Field K] [CharZero K]
namespace Formalism.L2.Th1.B.Iso
theorem _root_.solution (n : ℕ) (f : PowerSeries K) : dz (dz (n • f)) = n • dz (dz f) := by
  rw [dz_nsmul, dz_nsmul]
end Formalism.L2.Th1.B.Iso
