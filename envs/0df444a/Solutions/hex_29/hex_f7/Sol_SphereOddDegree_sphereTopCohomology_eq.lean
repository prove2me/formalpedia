-- Prove2me | solution 1 for SphereOddDegree.sphereTopCohomology_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:36:48.827373+00:00
-- url     : https://prove2.me/submissions/d32af670-1f81-42ca-9f8e-c352fea5d5e0

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) : sphereTopCohomology n = sphereCohomology n n := rfl
end SphereOddDegree
