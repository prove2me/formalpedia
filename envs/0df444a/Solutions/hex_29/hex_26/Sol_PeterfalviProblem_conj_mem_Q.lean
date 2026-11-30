-- Prove2me | solution 1 for PeterfalviProblem.conj_mem_Q
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:59.180476+00:00
-- url     : https://prove2.me/submissions/99f39dd9-5781-42fe-8956-29a9f305f0a8

import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Theorems.hex_5a.hex_9b.Thm_PeterfalviProblem_Witness_s_mem_P0


set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (z : G) (hz : z ∈ data.Q) :
    data.s⁻¹ * z * data.s ∈ data.Q :=
  (Subgroup.mem_normalizer_iff''.mp (data.P0_normalizes_Q data.s_mem_P0) z).mp hz
end PeterfalviProblem
