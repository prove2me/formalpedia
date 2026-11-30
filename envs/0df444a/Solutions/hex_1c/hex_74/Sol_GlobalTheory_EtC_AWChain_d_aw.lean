-- Prove2me | solution 1 for GlobalTheory.EtC.AWChain.d_aw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:12:05.871145+00:00
-- url     : https://prove2.me/submissions/56778d3c-e09e-4805-a3cc-0ea063288609

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Definitions.hex_f7.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyDiagonalAndSwapChainMaps
import Theorems.hex_36.hex_5b.Thm_GlobalTheory_EtC_AWChain_telescope
import Theorems.hex_ad.hex_f2.Thm_GlobalTheory_EtC_AWChain_aw_eq
import Theorems.hex_a9.hex_e7.Thm_P2M_GlobalTheory_EtC_AWChain_d__zero_ed8d4e49a44e
import Theorems.hex_4b.hex_bc.Thm_P2M_GlobalTheory_EtC_AWChain_d__zero_b67c8a2ef893
import Theorems.hex_0f.hex_8f.Thm_P2M_GlobalTheory_EtC_AWChain_d__succ_0ce681c6cf4d
import Theorems.hex_e3.hex_0f.Thm_P2M_GlobalTheory_EtC_AWChain_d__succ_7c66e22ac7bc
import Theorems.hex_21.hex_1f.Thm_GlobalTheory_EtC_CupSpec_hom_ext_val
import Theorems.hex_d0.hex_4e.Thm_GlobalTheory_EtC_CupSpec_sub_val
import Theorems.hex_5d.hex_25.Thm_GlobalTheory_EtC_CupSpec_telescope
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_45.hex_e5.Thm_P2M_GlobalTheory_EtC_CupSpec___sub_val_f5b62b5d9d11
import Theorems.hex_7c.hex_7b.Thm_P2M_GlobalTheory_EtC_CupSpec_sub___val_e555091f7cc0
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.AWChain
open GlobalTheory.EtC.CupSpec (sub_δ_val δ_sub_val sub_val hom_ext_val)
namespace GlobalTheory.EtC.AWChain
theorem _root_.solution (N : ℕ) : Pr.d (N + 1) (Pr.aw (N + 1)) = Pr.bd (Pr.aw N) := by
  rw [aw_eq, aw_eq, map_sum]
  simp only [Pr.d, Finsupp.linearCombination_single, one_smul, Finset.sum_add_distrib]
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [d₁_zero, d₂_zero, smul_zero, zero_add, d₁_succ, d₂_succ]
  simp only [Pr.bd, map_sum, Pr.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hN : q.1 + q.2 = N := by simpa using hq
  symm
  refine (telescope hN (fun a b => Finsupp.single (⟨q.1, q.2, a, b⟩ : Pr (N + 1)) (1 : ℤ))).trans ?_
  rw [Finset.smul_sum]
end GlobalTheory.EtC.AWChain
