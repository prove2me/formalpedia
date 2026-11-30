-- Prove2me | solution 1 for SphereOddDegree.projMonodromyEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:55:00.373992+00:00
-- url     : https://prove2.me/submissions/d789367b-c3c9-4fe0-9090-ef08148d7e0e

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy

set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) {x y : RP n}
    (γ : Path.Homotopic.Quotient x y) (e : proj n ⁻¹' {x}) :
    projMonodromyEquiv n γ e = projMonodromy n γ e := rfl
end SphereOddDegree
