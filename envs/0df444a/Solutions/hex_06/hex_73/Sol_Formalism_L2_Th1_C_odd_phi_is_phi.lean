-- Prove2me | solution 1 for Formalism.L2.Th1.C.odd_phi_is_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T21:35:13.364478+00:00
-- url     : https://prove2.me/submissions/a5c7e7fc-ec6b-4421-bae1-9d2907ccca21

import Definitions.hex_4a.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversal
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_b3.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LogSigmaOnePullbackSpec
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_ConstantCoeffVecConsPairEqZero
import Theorems.hex_da.hex_39.Thm_Formalism_L2_Th1_C_Dict_sgStar_eq
import Theorems.hex_18.hex_9a.Thm_Formalism_L2_Th1_B_Ph_logSigmaPullbackSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.C
namespace Formalism.L2.Th1.C
theorem _root_.solution : PhOIsPh := by
  intro K _ _ e l s2 hl hl1
  obtain ⟨h0, h1⟩ := Formalism.L2.Th1.B.Ph.logSigmaPullbackSpec K s2 e l hl hl1
  refine ⟨Dict.sgStar_eq e s2, h0, ?_⟩
  rw [← Dict.sgStar_eq, h1]
  rfl
end Formalism.L2.Th1.C
