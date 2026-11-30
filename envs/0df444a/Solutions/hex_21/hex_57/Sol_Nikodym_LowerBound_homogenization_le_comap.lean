-- Prove2me | solution 1 for Nikodym.LowerBound.homogenization_le_comap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:33:47.963599+00:00
-- url     : https://prove2.me/submissions/f3c2872e-19ed-4f73-948a-12f723820a9d

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
namespace Nikodym.LowerBound
theorem _root_.solution : homogenization I ≤ I.comap dehom :=
  Ideal.toIdeal_homogeneousCore_le _ _
end Nikodym.LowerBound
