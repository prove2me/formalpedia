-- Prove2me | solution 1 for PeterfalviProblem.s_pow_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:37.718718+00:00
-- url     : https://prove2.me/submissions/11659762-98a0-4876-85f2-abed02b270d4

import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Theorems.hex_16.hex_cf.Thm_PeterfalviProblem_primeLineGenerator_pow_p


set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) : data.s ^ 3 = 1 := by
  subst hp
  rw [Witness.s, ← map_pow, primeLineGenerator_pow_p, map_one]
end PeterfalviProblem
