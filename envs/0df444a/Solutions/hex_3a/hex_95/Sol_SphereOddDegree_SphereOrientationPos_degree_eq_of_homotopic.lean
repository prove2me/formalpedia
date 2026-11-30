-- Prove2me | solution 1 for SphereOddDegree.SphereOrientationPos.degree_eq_of_homotopic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:44:30.983058+00:00
-- url     : https://prove2.me/submissions/e8b051b6-a8e4-49e6-abca-13c4c78cc49f

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Theorems.hex_f4.hex_e3.Thm_SphereOddDegree_degreeOfIso_eq_of_homotopic


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientationPos
variable (o : SphereOrientationPos)
namespace SphereOddDegree.SphereOrientationPos
theorem _root_.solution (prism : SingularPrismOperator) {n : ℕ} (hn : 1 ≤ n)
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    o.degree hn f = o.degree hn g :=
  degreeOfIso_eq_of_homotopic prism (o.iso n hn) h
end SphereOddDegree.SphereOrientationPos
