-- Prove2me | solution 1 for PeterfalviProblem.normOneVal_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:32:40.208569+00:00
-- url     : https://prove2.me/submissions/1dcaf746-ecac-4449-9b0d-dd3d7e215d7e

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.normOneMulAction_apply


attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_inv

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (u : normOneUnits p q) (k : ℕ) :
    normOneVal (u ^ k) = normOneVal u ^ k := by
  simp only [normOneVal, SubgroupClass.coe_pow, Units.val_pow_eq_pow_val]
end PeterfalviProblem
