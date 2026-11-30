-- Prove2me | solution 1 for Nikodym.LowerBound.coeffProj_mul_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:54:11.236382+00:00
-- url     : https://prove2.me/submissions/b1eeadd3-bd4c-4191-b19c-6ce56416aea1

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_25.hex_f3.Thm_Nikodym_LowerBound_coeffProj_map_mul

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (π : K' →ₗ[K] K) (g' : MvPolynomial (Fin d) K')
    (f : MvPolynomial (Fin d) K) :
    coeffProj π (g' * ι f) = coeffProj π g' * f := by
  rw [mul_comm, coeffProj_map_mul, mul_comm]
end Nikodym.LowerBound
