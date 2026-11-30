-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.isIntegral_iff_mem_integer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:27:03.018924+00:00
-- url     : https://prove2.me/submissions/8a581279-94dc-4054-93ec-cab1c386e9e1

import Mathlib
import Definitions.hex_72.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGS
import Definitions.hex_34.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S
open Classical ValuativeRel
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (F : Type) [Field F] [ValuativeRel F] (a : F) :
    IsIntegral 𝒪[F] a ↔ a ∈ 𝒪[F] := by
  constructor
  · intro h
    exact (Valuation.integer.integers _).mem_of_integral h
  · intro h
    have e : a = algebraMap 𝒪[F] F ⟨a, h⟩ := rfl
    rw [e]
    exact isIntegral_algebraMap
end PI.UnitaryGroupMassFormula.CntFormula
