-- Prove2me | solution 1 for PeterfalviProblem.false_of_conjPair_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:00:43.175728+00:00
-- url     : https://prove2.me/submissions/47e6cb6d-c703-4a68-924e-c42027d6c85f

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_f2.hex_e4.Thm_PeterfalviProblem_false_of_mem_commSubgroup_ne_zero
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_3d.hex_ff.Thm_PeterfalviProblem_mem_commSubgroup_of_square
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
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {m : GaloisField p q} (h : ConjPair data e m m) (hm0 : m ≠ 0) : False := by
  have hq0 : q ≠ 0 := hqprime.ne_zero
  have hmem : m ∈ commSubgroup data e := by
    refine mem_commSubgroup_of_square data hp hq0 hqodd he one_ne_zero ?_
    intro v hv hv0
    have h1 := h v hv hv0
    simp only [one_mul]
    exact (commute_iff_eq _ _).mpr (mul_inv_eq_iff_eq_mul.mp h1)
  exact false_of_mem_commSubgroup_ne_zero data hp hqprime hqodd he hcube hexp hmem hm0
end PeterfalviProblem
