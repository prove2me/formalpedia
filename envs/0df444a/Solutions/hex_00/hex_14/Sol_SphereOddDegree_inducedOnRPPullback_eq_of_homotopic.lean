-- Prove2me | solution 1 for SphereOddDegree.inducedOnRPPullback_eq_of_homotopic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:50:49.95959+00:00
-- url     : https://prove2.me/submissions/585d9097-bf33-4efa-9366-0293f7668743

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Theorems.hex_5e.hex_ec.Thm_SphereOddDegree_singularCohomologyZMod2_map_eq_of_homotopic_continuousMap


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    {f g : C(Sphere n, Sphere n)} (hf : IsOddMap f) (hg : IsOddMap g)
    (h : ContinuousMap.Homotopic (inducedOnRP f hf) (inducedOnRP g hg)) (k : ℕ) :
    inducedOnRPPullback f hf k = inducedOnRPPullback g hg k := by
  unfold inducedOnRPPullback
  exact singularCohomologyZMod2_map_eq_of_homotopic_continuousMap
    (X := TopCat.of (RP n)) (Y := TopCat.of (RP n))
    (f := inducedOnRP f hf) (g := inducedOnRP g hg) k h
end SphereOddDegree
