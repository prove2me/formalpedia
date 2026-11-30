-- Prove2me | solution 1 for SphereOddDegree.odd_of_intCast_zmodTwo_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:32.284353+00:00
-- url     : https://prove2.me/submissions/fbc6313c-8694-4e9f-b168-d1716f809f50

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_7b.hex_1c.Thm_SphereOddDegree_intCast_zmodTwo_eq_one_iff_odd

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {z : ℤ} (h : (z : ZMod 2) = 1) : Odd z :=
  (intCast_zmodTwo_eq_one_iff_odd z).mp h
end SphereOddDegree
