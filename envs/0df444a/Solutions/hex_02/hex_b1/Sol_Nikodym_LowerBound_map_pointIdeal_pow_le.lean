-- Prove2me | solution 1 for Nikodym.LowerBound.map_pointIdeal_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:50:40.598521+00:00
-- url     : https://prove2.me/submissions/c8d9ae7e-b215-44c2-97f1-80a303e6bcc9

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Theorems.hex_26.hex_5f.Thm_Nikodym_LowerBound_map_pointIdeal_le

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (b v : Fin d → K) (a : K) (r : ℕ) :
    (pointIdeal (b + a • v) ^ r).map (lineRes b v : MvPolynomial (Fin d) K →+* Polynomial K) ≤
      Ideal.span {Polynomial.X - Polynomial.C a} ^ r := by
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono (map_pointIdeal_le b v a) r
end Nikodym.LowerBound
