-- Prove2me | solution 1 for PeterfalviProblem.conj_mul_pow_three_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:49:33.022775+00:00
-- url     : https://prove2.me/submissions/be06e6aa-c752-477a-8875-e9987cabc05a

import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Theorems.hex_29.hex_26.Thm_PeterfalviProblem_conj_mem_Q
import Theorems.hex_96.hex_40.Thm_PeterfalviProblem_inv_mul_conj_mem_Q
import Theorems.hex_15.hex_ba.Thm_PeterfalviProblem_s_pow_three
import Theorems.hex_e0.hex_9d.Thm_PeterfalviProblem_Witness_Q_mul_comm
import Theorems.hex_a5.hex_60.Thm_PeterfalviProblem_pow_three_mul_pow_three_eq_one


set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) :
    (MulAut.conj data.y data.s * data.s) ^ 3 = 1 := by
  subst hp
  have hx3 : data.s ^ 3 = 1 := s_pow_three data rfl
  have hcQ := inv_mul_conj_mem_Q data
  have hcxQ : data.s⁻¹ * (data.s⁻¹ * MulAut.conj data.y data.s) * data.s ∈ data.Q :=
    conj_mem_Q data _ hcQ
  have hcomm : Commute (data.s⁻¹ * MulAut.conj data.y data.s)
      (data.s⁻¹ * (data.s⁻¹ * MulAut.conj data.y data.s) * data.s) :=
    data.Q_mul_comm hcQ hcxQ
  have hxc : data.s * (data.s⁻¹ * MulAut.conj data.y data.s) = MulAut.conj data.y data.s := by
    group
  have hg3 : (data.s * (data.s⁻¹ * MulAut.conj data.y data.s)) ^ 3 = 1 := by
    rw [hxc, ← map_pow, hx3, map_one]
  have key := pow_three_mul_pow_three_eq_one hx3 hcomm hg3
  rwa [hxc] at key
end PeterfalviProblem
