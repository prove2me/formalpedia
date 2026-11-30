-- Prove2me | solution 1 for PeterfalviProblem.inr_inv_mul_inl_mul_inr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:23.794903+00:00
-- url     : https://prove2.me/submissions/74cf8813-b49b-44e0-b71a-6ed8b0583c4f

import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply

set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ) [Fact p.Prime]
set_option backward.isDefEq.respectTransparency false
namespace PeterfalviProblem
theorem _root_.solution (u : normOneUnits p q) (a : GaloisField p q) :
    (SemidirectProduct.inr u : normOneFrobeniusGroup p q)⁻¹ *
        SemidirectProduct.inl (Multiplicative.ofAdd a) * SemidirectProduct.inr u
      = SemidirectProduct.inl (Multiplicative.ofAdd
          (((u⁻¹ : (GaloisField p q)ˣ) : GaloisField p q) * a)) := by
  rw [← map_inv, ← SemidirectProduct.inl_aut_inv]
  simp [normOneMulAction, Units.smul_def]
end PeterfalviProblem
