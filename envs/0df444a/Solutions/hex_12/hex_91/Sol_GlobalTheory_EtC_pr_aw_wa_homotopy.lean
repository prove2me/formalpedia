-- Prove2me | solution 1 for GlobalTheory.EtC.pr_aw_wa_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T02:25:54.072887+00:00
-- url     : https://prove2.me/submissions/61fb9f5b-f413-4c16-9477-22f6391e9be9

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_41.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismChainComplexBoundaryIdentitiesStatement
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyDiagonalAndSwapChainMapsStatement
import Definitions.hex_a1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardSimplexFacePairsAcyclicPositiveDegreeStatement
import Definitions.hex_b1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopy
import Theorems.hex_1a.hex_1c.Thm_GlobalTheory_EtC_PrHomotopy_aw_zero_eq_wa_zero
import Theorems.hex_5e.hex_88.Thm_GlobalTheory_EtC_PrHomotopy_step_spec
import Theorems.hex_02.hex_54.Thm_GlobalTheory_EtC_PrHomotopy_hom_spec
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution :
    ∃ h : ∀ N, Pr N →₀ ℤ, (∀ N, Pr.Deg (N + 1) (h N)) ∧ Pr.d 0 (h 0) = Pr.aw 0 - Pr.wa 0 ∧
      ∀ N, Pr.d (N + 1) (h (N + 1)) + Pr.bd (h N) = Pr.aw (N + 1) - Pr.wa (N + 1) := by
  refine ⟨PrHomotopy.hom, fun N => (PrHomotopy.hom_spec N).1, ?_, fun N => ?_⟩
  · simp [PrHomotopy.hom, PrHomotopy.aw_zero_eq_wa_zero]
  · have := (PrHomotopy.step_spec N (PrHomotopy.hom N) (PrHomotopy.hom_spec N).1 (PrHomotopy.hom_spec N).2).2
    show Pr.d (N + 1) (PrHomotopy.step N (PrHomotopy.hom N)) + _ = _
    rw [this, sub_add_cancel]
end GlobalTheory.EtC
