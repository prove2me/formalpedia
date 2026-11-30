-- Prove2me | Definitions.hex_8f.hex_4f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsUniqueIdempotentLiftTensorFieldStrictHense
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsUniqueIdempotentLiftTensorFieldStrictHense
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:12:35.583155+00:00
-- url     : https://prove2.me/theorems/8f4f80ce-bcb0-52ed-aa71-39043eb534cd
-- title:
--   Exists Unique Idempotent Lift Tensor Field Strict Hense
-- statement:
--   Definitions and structural lemmas for Exists Unique Idempotent Lift Tensor Field Strict Hense, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsUniqueIdempotentLiftTensorFieldStrictHense.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
lemma algebraMap_eq_zero_of_mem (O K : Type) [CommRing O] [IsLocalRing O] [Field K]
    [Algebra O K] [Algebra.IsIntegral O K] {a : O} (ha : a ∈ IsLocalRing.maximalIdeal O) :
    algebraMap O K a = 0 := by
  have hm : Ideal.comap (algebraMap O K) ⊥ = IsLocalRing.maximalIdeal O :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal ⊥)
  have h : a ∈ Ideal.comap (algebraMap O K) ⊥ := hm ▸ ha
  simpa using h
noncomputable def resMap (O K : Type) [CommRing O] [IsLocalRing O] [Field K]
    [Algebra O K] [Algebra.IsIntegral O K] : IsLocalRing.ResidueField O →+* K :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal O) (algebraMap O K)
    (fun _ ha ↦ algebraMap_eq_zero_of_mem O K ha)


