-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_idealOfVars
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:52:27.20198+00:00
-- url     : https://prove2.me/submissions/e0a50eb0-2d2a-43d5-8ae0-44e3743e9bea

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_02.hex_5a.Thm_Nikodym_LowerBound_idealOfVars_isMaximal
import Theorems.hex_5a.hex_fc.Thm_Nikodym_LowerBound_quotDim_of_ringKrullDim_eq


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution : quotDim (idealOfVars (Fin n) K) = 0 :=
  quotDim_of_ringKrullDim_eq <| by
    rw [ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp idealOfVars_isMaximal),
      Nat.cast_zero]
end Nikodym.LowerBound
