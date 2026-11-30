-- Prove2me | solution 1 for SphereOddDegree.even_of_intCast_zmodTwo_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:35.11625+00:00
-- url     : https://prove2.me/submissions/f8806c67-d271-4556-9311-c0cdd5c870cf

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_fb.hex_1d.Thm_SphereOddDegree_intCast_zmodTwo_eq_zero_iff_even

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {z : ℤ} (h : (z : ZMod 2) = 0) : Even z :=
  (intCast_zmodTwo_eq_zero_iff_even z).mp h
end SphereOddDegree
