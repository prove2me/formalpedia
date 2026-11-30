-- Prove2me | solution 1 for PeterfalviProblem.elemW_mem_normalizer_complement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:53:27.35608+00:00
-- url     : https://prove2.me/submissions/351fad73-ec94-4395-becb-d889f08a81c1

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_5d.hex_cb.Thm_PeterfalviProblem_mem_normalizer_of_inv_self
import Theorems.hex_5d.hex_06.Thm_PeterfalviProblem_SL2_elemW_inv
import Theorems.hex_cf.hex_85.Thm_PeterfalviProblem_SL2_elemW_conj_torus
import Theorems.hex_09.hex_2e.Thm_PeterfalviProblem_sigmaSL2_inr
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply


attribute [local simp] PeterfalviProblem.sigmaSL2_inr

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
namespace PeterfalviProblem
theorem _root_.solution (q : ℕ) (hq : q ≠ 0) :
    SL2.elemW ∈ Subgroup.normalizer
      (((normOneFrobeniusComplement 2 q).map (sigmaSL2 q hq) :
          Subgroup (SpecialLinearGroup (Fin 2) (GaloisField 2 q))) :
        Set (SpecialLinearGroup (Fin 2) (GaloisField 2 q))) := by
  refine mem_normalizer_of_inv_self SL2.elemW_inv ?_
  rintro n ⟨g, hg, rfl⟩
  rw [normOneFrobeniusComplement] at hg
  obtain ⟨u, rfl⟩ := hg
  refine ⟨SemidirectProduct.inr u⁻¹, ⟨u⁻¹, rfl⟩, ?_⟩
  rw [sigmaSL2_inr, sigmaSL2_inr, SL2.elemW_conj_torus, Subgroup.coe_inv, map_inv]
end PeterfalviProblem
