-- Prove2me | solution 1 for Nikodym.LowerBound.pointIdeal_pow_isCoprime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:26:34.651136+00:00
-- url     : https://prove2.me/submissions/e87b245d-3b97-459b-a526-b721a4e2c383

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Theorems.hex_dc.hex_6a.Thm_Nikodym_LowerBound_pointIdeal_pow_sup_pow_eq_top

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x y : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution (hxy : x ≠ y) (r s : ℕ) :
    IsCoprime (pointIdeal x ^ r) (pointIdeal y ^ s) :=
  Ideal.isCoprime_iff_sup_eq.mpr (pointIdeal_pow_sup_pow_eq_top hxy r s)
end Nikodym.LowerBound
