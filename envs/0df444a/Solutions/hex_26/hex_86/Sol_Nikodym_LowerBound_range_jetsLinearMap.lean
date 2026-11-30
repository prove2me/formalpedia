-- Prove2me | solution 1 for Nikodym.LowerBound.range_jetsLinearMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:21:35.532187+00:00
-- url     : https://prove2.me/submissions/bc2adbad-02d0-402d-b163-8534327249a0

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Theorems.hex_38.hex_b2.Thm_Nikodym_LowerBound_jetsLinearMap_surjective

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} (I : Ideal (MvPolynomial (Fin d) K)) (x : ι → Fin d → K) (r : ℕ)
variable {x}
namespace Nikodym.LowerBound
theorem _root_.solution [Finite ι] (hx : Function.Injective x) :
    LinearMap.range (jetsLinearMap I x r) = ⊤ :=
  LinearMap.range_eq_top.mpr (jetsLinearMap_surjective I r hx)
end Nikodym.LowerBound
