-- Prove2me | solution 1 for GlobalTheory.exists_mem_annihilator_ker_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:22:02.280132+00:00
-- url     : https://prove2.me/submissions/7b619b65-7bfb-4251-b877-0709c9ba1fbb

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_53.hex_7c.Thm_GlobalTheory_existsUnique_mem_annihilator_ker
import Theorems.hex_55.hex_54.Thm_GlobalTheory_one_tmul_mem_annihilator_ker_iff
import Theorems.hex_7a.hex_23.Thm_GlobalTheory_one_tmul_injective_of_isTorsionFree
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]
  (K : Type*) [Field K] [IsDomain R] [Algebra R K] [IsFractionRing R K]
  [Module.IsTorsionFree R D] [Algebra.FormallyUnramified K (K ⊗[R] D)]
  [Algebra.EssFiniteType K (K ⊗[R] D)]
open nonZeroDivisors
include K
namespace GlobalTheory
theorem _root_.solution (ε : D →ₐ[R] R) :
    ∃ Λ ∈ (RingHom.ker ε).annihilator, ε Λ ≠ 0 := by
  obtain ⟨e, ⟨he, he1⟩, -⟩ := existsUnique_mem_annihilator_ker (augmentationBaseChange K ε)
  obtain ⟨⟨Λ, s⟩, hs⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K D 1) e
  have hs' : algebraMap R K s • e = (1 : K) ⊗ₜ[R] Λ := by
    rw [algebraMap_smul]; exact hs
  refine ⟨Λ, (one_tmul_mem_annihilator_ker_iff (one_tmul_injective_of_isTorsionFree K D)).1 ?_,
    fun h => ?_⟩
  · rw [← hs']
    exact Submodule.smul_of_tower_mem _ _ he
  · have := congrArg (augmentationBaseChange K ε) hs'
    rw [map_smul, he1] at this
    simp [h, nonZeroDivisors.ne_zero s.2] at this
end GlobalTheory
