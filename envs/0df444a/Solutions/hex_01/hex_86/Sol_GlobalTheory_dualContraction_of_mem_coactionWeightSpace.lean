-- Prove2me | solution 1 for GlobalTheory.dualContraction_of_mem_coactionWeightSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:41:27.38745+00:00
-- url     : https://prove2.me/submissions/8a06596e-69a1-40a2-bc4c-665db2c79e91

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.mem_coactionWeightSpace



set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
open CartierDual
variable {R C M M' : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
namespace GlobalTheory
theorem _root_.solution {ρ : M →ₗ[R] M ⊗[R] C} {g : C} {m : M}
    (hm : m ∈ coactionWeightSpace ρ g) (w : CartierDual R C) :
    dualContraction ρ w m = w g • m := by
  rw [dualContraction_apply, mem_coactionWeightSpace.1 hm, tensorToHom_tmul]
end GlobalTheory
