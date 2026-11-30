-- Prove2me | solution 1 for SphereOddDegree.singularCohomologyZMod2_map_eq_of_homotopic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:55.725194+00:00
-- url     : https://prove2.me/submissions/ac3aafb0-ad1d-4e48-af1b-cb4f4279e1ed

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Theorems.hex_83.hex_24.Thm_SphereOddDegree_singularCohomologyMap_eq_of_homotopic

set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w
namespace SphereOddDegree
theorem _root_.solution (n : ℕ)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) :
    (singularCohomologyZMod2 n).map f.op = (singularCohomologyZMod2 n).map g.op :=
  singularCohomologyMap_eq_of_homotopic (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n h
end SphereOddDegree
