-- Prove2me | solution 1 for SphereOddDegree.inducedOnTopHomology_eq_of_homotopic_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:17:28.747129+00:00
-- url     : https://prove2.me/submissions/435739d6-6934-4e43-8596-b3349b494b68

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Theorems.hex_88.hex_63.Thm_SphereOddDegree_inducedOnTopHomology_eq_of_homotopic
import Theorems.hex_c4.hex_e0.Thm_SphereOddDegree_singularPrismOperator


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    {n : ℕ} {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    inducedOnTopHomology f = inducedOnTopHomology g :=
  inducedOnTopHomology_eq_of_homotopic singularPrismOperator h
end SphereOddDegree
