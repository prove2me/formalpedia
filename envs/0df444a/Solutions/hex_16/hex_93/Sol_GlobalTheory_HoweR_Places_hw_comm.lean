-- Prove2me | solution 1 for GlobalTheory.HoweR.Places.hw_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:56:22.353032+00:00
-- url     : https://prove2.me/submissions/27ae81b4-eb7b-43c6-8e06-09f23b5caeba

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_d0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedHighestWeightVectorQuadraticSubquotStatement
import Definitions.hex_04.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiPlaceStep
import Theorems.hex_ec.hex_38.Thm_GlobalTheory_HoweR_Places_mem_hwSub_iff
import Theorems.hex_bb.hex_16.Thm_GlobalTheory_CompactHarm_mem_hwSub_iff
import Theorems.hex_b4.hex_b5.Thm_GlobalTheory_CoverDS_mem_hwSub_iff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.Places
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.HoweR.Places
theorem _root_.solution {a : Mat p q →ₗ[ℂ] Module.End ℂ V} {L : Module.End ℂ V} (h : ∀ Z v, L (a Z v) = a Z (L v))
    {μ : Ix p q → ℚ} {v : V} (hv : v ∈ hwSub a μ) : L v ∈ hwSub a μ := by
  rw [mem_hwSub_iff] at hv ⊢
  refine ⟨fun c => ?_, fun c d hcd => ?_⟩
  · rw [← h, hv.1 c, map_smul]
  · rw [← h, hv.2 c d hcd, map_zero]
end GlobalTheory.HoweR.Places
