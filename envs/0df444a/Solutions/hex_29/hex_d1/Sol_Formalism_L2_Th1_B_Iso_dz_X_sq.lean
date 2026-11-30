-- Prove2me | solution 1 for Formalism.L2.Th1.B.Iso.dz_X_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:34:14.150129+00:00
-- url     : https://prove2.me/submissions/81332120-1e28-4de1-9434-e35689b9395c

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_19.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LinearCoeffLogShiftedWeierstrass
import Theorems.hex_2a.hex_75.Thm_Formalism_L2_Th1_B_dz_X_pow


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
theorem _root_.solution : dz ((X : PowerSeries K) ^ 2) = 2 * X := by
  have := dz_X_pow (K := K) 1; push_cast at this; linear_combination this
end Formalism.L2.Th1.B.Iso
