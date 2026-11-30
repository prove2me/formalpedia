-- Prove2me | solution 1 for PI.IwaMeasEx.MFI.map_aI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:16:32.628696+00:00
-- url     : https://prove2.me/submissions/c62465b0-7907-4538-8762-c0a836549b38

import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
import Definitions.hex_60.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RelIndexUH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.MFI
open NumberField
open scoped TensorProduct nonZeroDivisors Pointwise
open Formalism.MainNotions.S Formalism.L2.S.S7.GLOne PI.IwaMeasEx.Nrm
variable (I : AutInst)
namespace PI.IwaMeasEx.MFI
theorem _root_.solution (u : (AEf I)ˣ) (hu : (u : AEf I) ∈ IntAf I.F I.E) :
    Submodule.map (Algebra.linearMap (𝓞 I.E) I.E) (aI I u) = cid I u := by
  apply le_antisymm
  · exact Submodule.map_comap_le _ _
  · intro e he
    have h : iE I e ∈ IntAf I.F I.E := by
      have e1 : iE I e = (u : AEf I) * (((u⁻¹ : (AEf I)ˣ) : AEf I) * iE I e) := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
      rw [e1]
      exact mul_mem hu he
    obtain ⟨o, rfl⟩ := mem_intOE _ h
    exact ⟨o, he, rfl⟩
end PI.IwaMeasEx.MFI
