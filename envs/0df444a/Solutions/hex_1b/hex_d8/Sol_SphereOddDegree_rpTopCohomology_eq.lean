-- Prove2me | solution 1 for SphereOddDegree.rpTopCohomology_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:04:22.889801+00:00
-- url     : https://prove2.me/submissions/064886d2-d1e5-41ce-8eda-eb083f70bb97

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) : rpTopCohomology n = rpCohomology n n := rfl
end SphereOddDegree
