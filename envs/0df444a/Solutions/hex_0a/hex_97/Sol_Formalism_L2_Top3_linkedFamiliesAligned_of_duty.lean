-- Prove2me | solution 1 for Formalism.L2.Top3.linkedFamiliesAligned_of_duty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:37.66847+00:00
-- url     : https://prove2.me/submissions/551767a8-b4d5-4dea-99d4-b5ba724c8f1c

import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_b2.hex_33.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TSelF
import Definitions.hex_87.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LayerTwoFamilyClass
import Definitions.hex_28.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesFixedValues
import Definitions.hex_f5.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesKernelFrame
import Definitions.hex_2d.hex_a1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ClassOfRecordOfChoice
import Theorems.hex_ab.hex_b0.Thm_Formalism_L2_Top3_tied_families_of_choice_alt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT
open Formalism Formalism.L2 Formalism.L2.Top3
namespace Formalism.L2.Top3
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (s : _root_.Formalism.L2.TwistSelectionFunctions Fm) (h : Duty Fm) : _root_.Formalism.L2.LinkedFamiliesAligned' Fm :=
  ⟨⟨_root_.Formalism.L2.Top3.tied_families_of_choice_alt s, h.1⟩, h.2.2.1, h.2.2.2.1⟩
end Formalism.L2.Top3
