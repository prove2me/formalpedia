-- Prove2me | solution 1 for PeterfalviProblem.inr_inv_mul_primeLineGenerator_mul_inr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:04.76738+00:00
-- url     : https://prove2.me/submissions/11ff9830-31b5-4c34-9d6b-d90b10295c72

import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Theorems.hex_04.hex_72.Thm_PeterfalviProblem_inr_inv_mul_inl_mul_inr

set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ) [Fact p.Prime]
namespace PeterfalviProblem
theorem _root_.solution (u : normOneUnits p q) :
    (SemidirectProduct.inr u : normOneFrobeniusGroup p q)⁻¹ *
        primeLineGenerator p q * SemidirectProduct.inr u
      = SemidirectProduct.inl (Multiplicative.ofAdd
          (((u⁻¹ : (GaloisField p q)ˣ) : GaloisField p q))) := by
  rw [primeLineGenerator, inr_inv_mul_inl_mul_inr, mul_one]
end PeterfalviProblem
