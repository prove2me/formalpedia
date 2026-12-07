-- Prove2me | solution 1 for P2M_Formalism_L2_LinkedFamiliesKernelFrame__c2s_9df31ea3a5b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:29:26.90597+00:00
-- url     : https://prove2.me/submissions/dd9b9e5f-0542-4e9e-addd-97f293fa03aa

import Definitions.hex_61.hex_14.Def_Formalism_LocalToGlobal_ClassSK
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_28.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesFixedValues
import Definitions.hex_d7.hex_ae.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RingSpecNormalisedCharacterEqAlt
import Definitions.hex_f5.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesKernelFrame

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
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism Formalism.L2
namespace Formalism.L2
namespace LinkedFamiliesKernelFrame'
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : _root_.Formalism.L2.LinkedFamiliesKernelFrame' Fm) : _root_.Formalism.L2.SecondChernLinkedClass Fm := by
  obtain ⟨x0, h⟩ := h
  exact ⟨x0, fun x hx hx0 i => let ⟨T⟩ := h x hx hx0 i; ⟨T.toTiedDataS⟩⟩
end LinkedFamiliesKernelFrame'
end Formalism.L2
