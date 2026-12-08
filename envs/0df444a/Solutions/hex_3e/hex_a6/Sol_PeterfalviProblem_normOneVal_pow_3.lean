-- Prove2me | solution 3 for PeterfalviProblem.normOneVal_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:45:37.107034+00:00
-- url     : https://prove2.me/submissions/4227608a-8bac-497c-ba24-61258ed27968

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
theorem solution (u : normOneUnits p q) (k : ℕ) :
    normOneVal (u ^ k) = normOneVal u ^ k := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold normOneVal; first | rfl | omega | ring | norm_num | simp_all | grind)
