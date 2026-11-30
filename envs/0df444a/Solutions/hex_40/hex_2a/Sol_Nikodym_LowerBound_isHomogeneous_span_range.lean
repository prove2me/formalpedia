-- Prove2me | solution 1 for Nikodym.LowerBound.isHomogeneous_span_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:52:56.241149+00:00
-- url     : https://prove2.me/submissions/650c1904-75fb-452d-b203-5054cc1f8610

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {s : ℕ} {y : Fin s → MvPolynomial (Fin n) K}
    (hy : ∀ i, (y i).IsHomogeneous 1) :
    (Ideal.span (Set.range y)).IsHomogeneous (homogeneousSubmodule (Fin n) K) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨1, hy i⟩
end Nikodym.LowerBound
