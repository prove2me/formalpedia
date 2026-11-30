-- Prove2me | solution 1 for PeterfalviProblem.CollisionPair.frobenius_iterate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:49:29.560673+00:00
-- url     : https://prove2.me/submissions/46c342da-99c6-40f6-ba56-644861de1e69

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Theorems.hex_95.hex_47.Thm_PeterfalviProblem_CollisionPair_frobenius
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
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
namespace CollisionPair
theorem _root_.solution {e : ℕ} {S S' : GaloisField p q}
    (h : CollisionPair p q e S S') (j : ℕ) :
    CollisionPair p q e (S ^ p ^ j) (S' ^ p ^ j) := by
  induction j with
  | zero => simpa using h
  | succ k ih =>
      have hstep := ih.frobenius
      rwa [← pow_mul, ← pow_mul, ← pow_succ] at hstep
end CollisionPair
end PeterfalviProblem
