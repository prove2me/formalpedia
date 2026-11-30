-- Prove2me | solution 1 for SphereOddDegree.modelTopClass_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:21:28.4882+00:00
-- url     : https://prove2.me/submissions/c3d44ec3-ea40-43d1-8c3e-fbaa5c624e25

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Theorems.hex_a1.hex_de.Thm_SphereOddDegree_modelAlpha_pow_top_ne_zero


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) : modelTopClass n ≠ 0 :=
  modelAlpha_pow_top_ne_zero n
end SphereOddDegree
