-- Prove2me | solution 1 for Nikodym.LowerBound.mem_pow_idealOfVars_of_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:38:35.900127+00:00
-- url     : https://prove2.me/submissions/4e555acc-c44c-4b33-a462-cc652d22b414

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
namespace Nikodym.LowerBound
theorem _root_.solution {n : ℕ} {F : MvPolynomial (Fin d) K}
    (hF : F.IsHomogeneous n) : F ∈ idealOfVars (Fin d) K ^ n := by
  rw [mem_pow_idealOfVars_iff]
  intro x hx
  rw [Finsupp.degree_eq_weight_one]
  exact (hF (mem_support_iff.mp hx)).ge
end Nikodym.LowerBound
