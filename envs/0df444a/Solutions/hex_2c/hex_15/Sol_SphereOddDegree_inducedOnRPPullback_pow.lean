-- Prove2me | solution 1 for SphereOddDegree.inducedOnRPPullback_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:57:14.848869+00:00
-- url     : https://prove2.me/submissions/6409c8fc-9eab-45ad-9e6f-9168c942b941

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Theorems.hex_f7.hex_f6.Thm_SphereOddDegree_cohPullback_cupPowZMod2


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (a : rpCohomology n 1) (k : ℕ) :
    (inducedOnRPPullback f hf k).hom (cupPowZMod2 a k)
      = cupPowZMod2 ((inducedOnRPPullback f hf 1).hom a) k :=
  cohPullback_cupPowZMod2 (TopCat.ofHom (inducedOnRP f hf)) a k
end SphereOddDegree
