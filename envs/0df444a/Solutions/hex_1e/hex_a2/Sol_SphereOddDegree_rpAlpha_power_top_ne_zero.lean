-- Prove2me | solution 1 for SphereOddDegree.rpAlpha_power_top_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:27:08.979506+00:00
-- url     : https://prove2.me/submissions/1fbb08c5-6c1e-476c-b96c-c574b06b799c

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Theorems.hex_b2.hex_f6.Thm_SphereOddDegree_rpAlpha_power_ne_zero

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (Φ : RPnCohomologyToModelHom n) :
    cupPowZMod2 Φ.alpha n ≠ 0 :=
  rpAlpha_power_ne_zero Φ le_rfl
end SphereOddDegree
