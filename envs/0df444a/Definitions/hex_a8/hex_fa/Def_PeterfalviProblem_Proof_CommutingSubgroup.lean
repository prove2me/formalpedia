-- Prove2me | Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
-- name    : PeterfalviProblem_Proof_CommutingSubgroup
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:33:34.311696+00:00
-- url     : https://prove2.me/theorems/a8fa7bc1-330c-5b0d-b703-a5ffc57df5dc
-- title:
--   Commuting Subgroup
-- statement:
--   Definitions and structural lemmas for Commuting Subgroup, from Yawara Ishida (yawara/peterfalvi-problem; see pinned Apache-2.0 LICENSE and source headers)'s pinned Resolution of Péterfalvi problem for p = 3 and SL(2, 2^q) witness for p = 2 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CommutingSubgroup.lean

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.layerFieldHom_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_pow


set_option autoImplicit false
namespace PeterfalviProblem
section FixedPoint
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
def commSubgroup (data : Witness p q G) (e : ℕ) : AddSubgroup (GaloisField p q) where
  carrier := {s | ∀ t : GaloisField p q,
    Commute (layerFieldHom data 0 (Multiplicative.ofAdd t))
      (layerFieldHom data 1 (Multiplicative.ofAdd (s * t ^ e)))}
  zero_mem' := by
    intro t
    simp only [zero_mul, ofAdd_zero, map_one]
    exact Commute.one_right _
  add_mem' := by
    intro s s' hs hs' t
    have hsplit : (s + s') * t ^ e = s * t ^ e + s' * t ^ e := by ring
    rw [hsplit, ofAdd_add, map_mul]
    exact (hs t).mul_right (hs' t)
  neg_mem' := by
    intro s hs t
    have hneg : -s * t ^ e = -(s * t ^ e) := by ring
    rw [hneg, ofAdd_neg, map_inv]
    exact (hs t).inv_right
end FixedPoint
end PeterfalviProblem


