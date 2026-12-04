-- Prove2me | solution 1 for PI.AprimeInfW.sdTestI_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:04:39.157571+00:00
-- url     : https://prove2.me/submissions/a64d997e-50ec-492b-ad76-5c94493f0164

import Mathlib
import Definitions.hex_ca.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SdCoord
import Definitions.hex_e7.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SdTestC
import Theorems.hex_4e.hex_97.Thm_PI_AprimeInfW_tupCoord_add
import Theorems.hex_9e.hex_37.Thm_PI_AprimeInfW_psiInf_addP
import Theorems.hex_6e.hex_0e.Thm_PI_AprimeInfW_continuous_psiInfP
import Theorems.hex_f0.hex_43.Thm_PI_AprimeInfW_norm_psiInfP
import Theorems.hex_0b.hex_a2.Thm_PI_AprimeInfW_BR_add_leftP
import Theorems.hex_b2.hex_fa.Thm_PI_AprimeInfW_BR_add_rightP
import Theorems.hex_5c.hex_a5.Thm_PI_AprimeInfW_continuous_BR_leftP
import Theorems.hex_b2.hex_65.Thm_PI_AprimeInfW_continuous_BR_rightP
import Theorems.hex_2b.hex_85.Thm_PI_AprimeInfW_ST_testEx_of_homeo
import Theorems.hex_b0.hex_7b.Thm_PI_AprimeInfW_fd_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open scoped TensorProduct
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix
namespace PI.AprimeInfW
theorem _root_.solution : SdTestI := by
  intro D X u' ψ hT μinf νinf fibInf hP
  haveI : FiniteDimensional X.B.I.F X.B.I.E := fd_of X
  haveI := hP.2.2.2.2.1.1
  have hS := hP.2.2.1
  have hpc := continuous_psiInfP ψ hS
  exact ST.testEx_of_homeo μinf _ (tupCoord X) (tupCoord_add X)
    (fun x x' y => by rw [BR_add_leftP, psiInf_addP])
    (fun x y y' => by rw [BR_add_rightP, psiInf_addP])
    (fun x y => norm_psiInfP ψ hS _)
    (fun y => hpc.comp (continuous_BR_leftP X y))
    (fun x => hpc.comp (continuous_BR_rightP X x))
end PI.AprimeInfW
