-- Prove2me | solution 1 for Nikodym.LowerBound.mem_pointIdeal_pow_of_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:18:30.502254+00:00
-- url     : https://prove2.me/submissions/c2cb2fad-1951-4525-a8de-c49c336787a2

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Theorems.hex_41.hex_41.Thm_Nikodym_LowerBound_pointIdeal_isMaximal
import Theorems.hex_3b.hex_f4.Thm_Nikodym_LowerBound_pointIdeal_isPrime


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {k : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {a : Fin k → K} {m : ℕ} (hm : m ≠ 0)
    {x y : MvPolynomial (Fin k) K} (hxy : x * y ∈ pointIdeal a ^ m) (hy : y ∉ pointIdeal a) :
    x ∈ pointIdeal a ^ m := by
  have hrad : (pointIdeal a ^ m).radical = pointIdeal a := by
    rw [Ideal.radical_pow _ hm, (pointIdeal_isPrime a).radical]
  have hprim : (pointIdeal a ^ m).IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (by rw [hrad]; exact pointIdeal_isMaximal a)
  rcases (Ideal.isPrimary_iff.mp hprim).2 hxy with h | h
  · exact h
  · exact absurd (hrad ▸ h) hy
end Nikodym.LowerBound
