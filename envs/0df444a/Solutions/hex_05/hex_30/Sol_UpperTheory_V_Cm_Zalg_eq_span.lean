-- Prove2me | solution 1 for UpperTheory.V.Cm.Zalg_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:09:26.555015+00:00
-- url     : https://prove2.me/submissions/12c58470-c966-4979-99ff-09243acc7cc6

import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_9f.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_SLApply
import Definitions.hex_af.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_LieDecomp
import Definitions.hex_5b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_OneTmulMemCenter
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_Cm_uTC_mem_Zalg
import Theorems.hex_1e.hex_ca.Thm_UpperTheory_V_Cm_mem_Zalg_iff
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Cm
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Cm
theorem _root_.solution : Subalgebra.toSubmodule (Zalg E a) =
    Submodule.span ℂ (uTC E a '' ((isExpLieAlgebra E a).centerU : Set (UEnv E a))) := by
  refine le_antisymm (fun z hz => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨p, hp, q, hq, rfl⟩ := mem_Zalg_iff.1 hz
    exact add_mem (Submodule.subset_span ⟨p, hp, rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, hq, rfl⟩))
  · rintro _ ⟨z, hz, rfl⟩
    exact uTC_mem_Zalg hz
end UpperTheory.V.Cm
