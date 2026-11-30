-- Prove2me | solution 1 for Nikodym.LowerBound.pointIdeal_pow_pairwise_isCoprime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:33:45.929303+00:00
-- url     : https://prove2.me/submissions/aa09e2ae-9716-4581-a1dd-c6b53bf9d83e

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Theorems.hex_10.hex_0c.Thm_Nikodym_LowerBound_pointIdeal_pow_isCoprime

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} [Finite ι] {x : ι → Fin d → K}
omit [Finite ι]
namespace Nikodym.LowerBound
theorem _root_.solution (hx : Function.Injective x) (r : ℕ) :
    Pairwise fun i j ↦ IsCoprime (pointIdeal (x i) ^ r) (pointIdeal (x j) ^ r) := fun _ _ hij ↦
  pointIdeal_pow_isCoprime (hx.ne hij) r r
end Nikodym.LowerBound
