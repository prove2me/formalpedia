-- Prove2me | solution 1 for SphereOddDegree.rpAlpha_power_top_fixed_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:01:48.44682+00:00
-- url     : https://prove2.me/submissions/0460d287-a52c-40e6-890c-bb296164a032

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Theorems.hex_1e.hex_a2.Thm_SphereOddDegree_rpAlpha_power_top_ne_zero
import Theorems.hex_54.hex_9a.Thm_SphereOddDegree_inducedOnRP_cohPullback_cupPow_fixed


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (Φ : RPnCohomologyToModelHom n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (ha : (inducedOnRPPullback f hf 1).hom Φ.alpha = Φ.alpha) :
    (inducedOnRPPullback f hf n).hom (cupPowZMod2 Φ.alpha n) = cupPowZMod2 Φ.alpha n
      ∧ cupPowZMod2 Φ.alpha n ≠ 0 :=
  ⟨inducedOnRP_cohPullback_cupPow_fixed f hf Φ.alpha ha n, rpAlpha_power_top_ne_zero Φ⟩
end SphereOddDegree
