-- Prove2me | solution 1 for Nikodym.LowerBound.tangentIdeal_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:54:14.853668+00:00
-- url     : https://prove2.me/submissions/60cc9ad1-715e-4aed-830e-b97a114c2413

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
namespace Nikodym.LowerBound
theorem _root_.solution :
    (tangentIdeal I).IsHomogeneous (homogeneousSubmodule (Fin d) K) :=
  Ideal.homogeneous_span _ _ fun _ ⟨n, hFn, _⟩ ↦ ⟨n, hFn⟩
end Nikodym.LowerBound
