-- Prove2me | solution 1 for Nikodym.LowerBound.eq_idealOfVars_of_quotDim_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:27:01.00725+00:00
-- url     : https://prove2.me/submissions/5b0abe5f-941b-4f78-b47f-efc799c60885

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_8b.hex_05.Thm_Nikodym_LowerBound_idealOfVars_isPrime
import Theorems.hex_1a.hex_7e.Thm_Nikodym_LowerBound_quotDim_idealOfVars
import Theorems.hex_6d.hex_dd.Thm_Nikodym_LowerBound_quotDim_lt_of_lt


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {p : Ideal (MvPolynomial (Fin n) K)} [p.IsPrime]
    (hp : p ≤ idealOfVars (Fin n) K) (h0 : quotDim p = 0) : p = idealOfVars (Fin n) K := by
  by_contra hne
  haveI := idealOfVars_isPrime (K := K) (n := n)
  have h := quotDim_lt_of_lt (lt_of_le_of_ne hp hne)
  rw [h0, quotDim_idealOfVars] at h
  exact lt_irrefl _ h
end Nikodym.LowerBound
