-- Prove2me | solution 1 for SphereOddDegree.intCast_zmodTwo_eq_zero_or_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:25:19.414219+00:00
-- url     : https://prove2.me/submissions/d0a9f901-de41-4102-8203-4e696fe8040d

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_d4.hex_4b.Thm_SphereOddDegree_Odd_intCast_zmodTwo
import Theorems.hex_79.hex_0e.Thm_SphereOddDegree_Even_intCast_zmodTwo

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (z : ℤ) :
    (z : ZMod 2) = 0 ∨ (z : ZMod 2) = 1 := by
  rcases Int.even_or_odd z with h | h
  · exact Or.inl (Even.intCast_zmodTwo h)
  · exact Or.inr (Odd.intCast_zmodTwo h)
end SphereOddDegree
