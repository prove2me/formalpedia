-- Prove2me | Definitions.hex_a7.hex_37.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsCoveringPairOfIsOpenImmersionOfJointlySurjecti
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_IsCoveringPairOfIsOpenImmersionOfJointlySurjecti
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T10:38:22.770097+00:00
-- url     : https://prove2.me/theorems/a73795b4-10b5-58f6-bbd0-28375253ef76
-- title:
--   Is Covering Pair Of Is Open Immersion Of Jointly Surjecti
-- statement:
--   Definitions and structural lemmas for Is Covering Pair Of Is Open Immersion Of Jointly Surjecti, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsCoveringPairOfIsOpenImmersionOfJointlySurjecti.lean

import Mathlib
import Definitions.hex_5a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExactStatement
import Definitions.hex_1d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCechNerveAugmentationIso
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.CupSpec
namespace UpperTheory.CoverSieveFree
def coverSieve {Y A B T : Scheme.{0}} (a : A ⟶ Y) (b : B ⟶ Y) (x : T ⟶ Y) : Sieve T where
  arrows V g := (∃ u : V ⟶ A, u ≫ a = g ≫ x) ∨ ∃ v : V ⟶ B, v ≫ b = g ≫ x
  downward_closed := by
    rintro V W g (⟨u, hu⟩ | ⟨v, hv⟩) h
    · exact Or.inl ⟨h ≫ u, by simp [hu]⟩
    · exact Or.inr ⟨h ≫ v, by simp [hv]⟩
end UpperTheory.CoverSieveFree


