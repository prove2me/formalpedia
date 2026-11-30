-- Prove2me | solution 1 for Formalism.L2.Th1.D.nrcmOfCM4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:49:10.426128+00:00
-- url     : https://prove2.me/submissions/2c0aad77-960b-4698-a4a4-74b155f09f90

import Definitions.hex_35.hex_e6.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_FinalOfNRDense
import Definitions.hex_86.hex_1f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_OneLetterGaussEveryOf
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Theorems.hex_f1.hex_6c.Thm_Formalism_L2_Th1_D_nrDense
import Theorems.hex_3e.hex_55.Thm_Formalism_L2_Th1_D_NRCM_of
import Theorems.hex_a5.hex_04.Thm_Formalism_L2_Th1_D_denseOK
import Theorems.hex_6d.hex_fe.Thm_Formalism_L2_Th1_D_homothetic_lattice_integral_s2
import Theorems.hex_07.hex_96.Thm_Formalism_L2_Th1_D_sqrtKur


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
namespace Formalism.L2.Th1.D
theorem _root_.solution : Formalism.L2.Th1.CM.CM4 → NRCM := NRCM_of sqrtKur denseOK homothetic_lattice_integral_s2 nrDense
end Formalism.L2.Th1.D
