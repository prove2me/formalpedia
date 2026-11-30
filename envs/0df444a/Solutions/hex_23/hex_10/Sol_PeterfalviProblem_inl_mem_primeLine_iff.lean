-- Prove2me | solution 1 for PeterfalviProblem.inl_mem_primeLine_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:45:48.22515+00:00
-- url     : https://prove2.me/submissions/2a3dc9f3-73f6-4e51-aaad-edefd7556b08

import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply

set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ) [Fact p.Prime]
namespace PeterfalviProblem
theorem _root_.solution (s : GaloisField p q) :
    (SemidirectProduct.inl (Multiplicative.ofAdd s) : normOneFrobeniusGroup p q) ∈
        primeLine p q ↔
      ∃ c : ZMod p, algebraMap (ZMod p) (GaloisField p q) c = s := by
  constructor
  · rintro ⟨z, hz, hzs⟩
    rw [SemidirectProduct.inl_injective hzs] at hz
    simpa using hz
  · rintro ⟨c, rfl⟩
    exact ⟨Multiplicative.ofAdd (algebraMap (ZMod p) (GaloisField p q) c), by simp, rfl⟩
end PeterfalviProblem
