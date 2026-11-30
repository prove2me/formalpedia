-- Prove2me | solution 1 for SphereOddDegree.intCast_zmodTwo_eq_one_of_eq_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:30:17.926938+00:00
-- url     : https://prove2.me/submissions/b93ead4f-9f1e-4d72-b29d-aec4eff4e278

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {z : ℤ}
    (h : z = 1 ∨ z = -1) : (z : ZMod 2) = 1 := by
  rcases h with h | h <;> rw [h] <;> decide
end SphereOddDegree
