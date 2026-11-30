-- Prove2me | solution 1 for Nikodym.LowerBound.sup_span_range_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:30:09.887309+00:00
-- url     : https://prove2.me/submissions/0450f40a-c38b-4cb7-9a13-cd6f139ebd43

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_48.hex_03.Thm_Nikodym_LowerBound_sup_span_range_le_idealOfVars
import Theorems.hex_02.hex_5a.Thm_Nikodym_LowerBound_idealOfVars_isMaximal


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)} (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s : ℕ}
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1) :
    J ⊔ Ideal.span (Set.range y) ≠ ⊤ :=
  ne_top_of_le_ne_top idealOfVars_isMaximal.ne_top (sup_span_range_le_idealOfVars hJ hJh hy)
end Nikodym.LowerBound
