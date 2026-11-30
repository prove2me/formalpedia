-- Prove2me | solution 1 for Nikodym.LowerBound.homogenization_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:05:08.39265+00:00
-- url     : https://prove2.me/submissions/4da5ddab-94d6-4bce-8a9b-b23864ddee0c

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Theorems.hex_ed.hex_54.Thm_Nikodym_LowerBound_mem_homogenization_iff

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
variable (I)
namespace Nikodym.LowerBound
theorem _root_.solution : homogenization (⊤ : Ideal (MvPolynomial (Fin d) K)) = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr
    ((mem_homogenization_iff (isHomogeneous_one _ _) ⊤).mpr Submodule.mem_top)
end Nikodym.LowerBound
