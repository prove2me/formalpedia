-- Prove2me | solution 1 for PeterfalviProblem.not_commute_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:50:21.892866+00:00
-- url     : https://prove2.me/submissions/9112d709-1ed6-406c-95c2-09b95f005be2

import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Theorems.hex_96.hex_40.Thm_PeterfalviProblem_inv_mul_conj_mem_Q
import Theorems.hex_15.hex_ba.Thm_PeterfalviProblem_s_pow_three
import Theorems.hex_01.hex_36.Thm_PeterfalviProblem_conj_mul_pow_three_eq_one
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_39.hex_f1.Thm_PeterfalviProblem_Witness_eq_one_of_mem_Q_of_pow_p_eq_one
import Theorems.hex_5a.hex_9b.Thm_PeterfalviProblem_Witness_s_mem_P0
import Theorems.hex_9a.hex_3c.Thm_PeterfalviProblem_Witness_s_not_normalizes_U
import Theorems.hex_b5.hex_fc.Thm_PeterfalviProblem_inv_mul_pow_three_eq_one_of_commute_conj
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply


attribute [local simp] PeterfalviProblem.conjGen_def

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) :
    ¬ Commute data.s ((MulAut.conj data.y data.s)⁻¹ * data.s * MulAut.conj data.y data.s) := by
  intro hcomm
  subst hp
  have hx3 : data.s ^ 3 = 1 := s_pow_three data rfl
  have hg3 : (MulAut.conj data.y data.s) ^ 3 = 1 := by
    rw [← map_pow, hx3, map_one]
  have hgx : (MulAut.conj data.y data.s * data.s) ^ 3 = 1 :=
    conj_mul_pow_three_eq_one data rfl
  -- `c = x⁻¹g` has order dividing three and lies in the `3′`-group `Q`, so it is trivial.
  have hc3 : (data.s⁻¹ * MulAut.conj data.y data.s) ^ 3 = 1 :=
    inv_mul_pow_three_eq_one_of_commute_conj hg3 hgx hcomm.eq
  have hc1 : data.s⁻¹ * MulAut.conj data.y data.s = 1 :=
    data.eq_one_of_mem_Q_of_pow_p_eq_one (inv_mul_conj_mem_Q data) hc3
  -- Hence `g = x`, but `⟨g⟩` normalizes `σ(U)` and `x` does not.
  have hgx' : MulAut.conj data.y data.s = data.s := by
    have := congrArg (fun z => data.s * z) hc1
    simpa using this
  refine data.s_not_normalizes_U ?_
  have hmem : MulAut.conj data.y data.s ∈ Subgroup.normalizer (data.U : Set G) := by
    refine data.P0_conj_y_normalizes_U ?_
    exact ⟨data.s, data.s_mem_P0, rfl⟩
  rwa [hgx'] at hmem
end PeterfalviProblem
