-- Prove2me | solution 1 for GlobalTheory.T.fourierJacobi_period_gives_bessel_period_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:12:05.947305+00:00
-- url     : https://prove2.me/submissions/c714e212-c331-4dbd-92fe-fe4ebe2389ee

import Mathlib
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPeriodGivesBesselPeriodOfLift
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_36.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPeriodGivesBesselPeriodOfLiftStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_06.hex_48.Thm_GlobalTheory_UpBessel_upBF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, UpBF D := by
  first | exact @GlobalTheory.UpBessel.upBF | exact GlobalTheory.UpBessel.upBF | (intros; apply GlobalTheory.UpBessel.upBF <;> assumption)
end _root_.GlobalTheory.T
