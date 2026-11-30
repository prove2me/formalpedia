-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Mom.twD_eI_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:45:52.223531+00:00
-- url     : https://prove2.me/submissions/c3fb0deb-2fe1-4b30-81af-a2e090189c70

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
import Theorems.hex_c6.hex_c9.Thm_Formalism_MainNotions_S_Pv_Mom_negI_pow_mul_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution (a : ℕ) (ha : a + 1 < r) (hi : a < 2 * r + k + 1) (hi' : a + 1 < 2 * r + k + 1) :
    twD k r ⟨a, hi⟩ * star (twD k r ⟨a + 1, hi'⟩) = -Complex.I := by
  unfold twD
  rw [if_pos (show a < r by omega), if_pos (show a + 1 < r by omega)]
  have e : r - a = (r - (a + 1)) + 1 := by omega
  rw [e, pow_succ, mul_comm ((-Complex.I) ^ (r - (a + 1))) (-Complex.I), mul_assoc, negI_pow_mul_star, mul_one]
end Formalism.MainNotions.S.Pv.Mom
