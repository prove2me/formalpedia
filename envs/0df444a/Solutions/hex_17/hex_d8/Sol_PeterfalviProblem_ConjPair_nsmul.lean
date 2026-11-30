-- Prove2me | solution 1 for PeterfalviProblem.ConjPair.nsmul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:41.525862+00:00
-- url     : https://prove2.me/submissions/e60ae94a-bbea-4839-b706-949b20256e65

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Theorems.hex_33.hex_71.Thm_PeterfalviProblem_ConjPair_add
import Theorems.hex_8e.hex_71.Thm_PeterfalviProblem_ConjPair_zero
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
open PeterfalviProblem.ConjPair
variable {data : Witness p q G} {e : ℕ}
namespace PeterfalviProblem.ConjPair
theorem _root_.solution {s s' : GaloisField p q} (h : ConjPair data e s s') (k : ℕ) :
    ConjPair data e (k • s) (k • s') := by
  induction k with
  | zero => simpa using ConjPair.zero data e
  | succ n ih =>
      rw [succ_nsmul, succ_nsmul]
      exact ih.add h
end PeterfalviProblem.ConjPair
