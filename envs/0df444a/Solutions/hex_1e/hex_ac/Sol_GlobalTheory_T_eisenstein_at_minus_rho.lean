-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_at_minus_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T14:49:27.283944+00:00
-- url     : https://prove2.me/submissions/c46171e0-0bf3-4c88-9ead-d85d39205e4d

import Mathlib
import Definitions.hex_55.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinAtMinusRho
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_50.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinAtMinusRhoStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_7c.hex_3e.Thm_GlobalTheory_ConeSmall_eisAtMinusRho
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → GlobalTheory.ConeSmall.EisAtMinusRho := by
  first | exact @GlobalTheory.ConeSmall.eisAtMinusRho | exact GlobalTheory.ConeSmall.eisAtMinusRho | (intros; apply GlobalTheory.ConeSmall.eisAtMinusRho <;> assumption)
end _root_.GlobalTheory.T
