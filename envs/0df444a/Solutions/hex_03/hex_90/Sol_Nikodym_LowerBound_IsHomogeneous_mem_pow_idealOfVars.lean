-- Prove2me | solution 1 for Nikodym.LowerBound.IsHomogeneous.mem_pow_idealOfVars
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:11:26.31106+00:00
-- url     : https://prove2.me/submissions/5f8a00f8-1fb6-4628-935d-1dcb5e87c828

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ R : Type*} [CommSemiring R]
namespace Nikodym.LowerBound
namespace IsHomogeneous
theorem _root_.solution {F : MvPolynomial σ R} {t : ℕ} (hF : F.IsHomogeneous t) :
    F ∈ idealOfVars σ R ^ t := by
  rw [mem_pow_idealOfVars_iff]
  intro x hx
  rw [mem_support_iff] at hx
  rw [Finsupp.degree_eq_weight_one]
  exact (hF hx).ge
end IsHomogeneous
end Nikodym.LowerBound
