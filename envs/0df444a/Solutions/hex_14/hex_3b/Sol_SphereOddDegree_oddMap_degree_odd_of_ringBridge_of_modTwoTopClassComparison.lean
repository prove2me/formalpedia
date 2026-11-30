-- Prove2me | solution 1 for SphereOddDegree.oddMap_degree_odd_of_ringBridge_of_modTwoTopClassComparison
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:04:07.304273+00:00
-- url     : https://prove2.me/submissions/1b9dfc73-ef98-4834-92e3-6ecc0d4a108f

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Theorems.hex_15.hex_f3.Thm_SphereOddDegree_oddMap_degree_odd_of_modTwoTopClassComparison
import Theorems.hex_1a.hex_38.Thm_SphereOddDegree_rpAlpha_power_top_fixed_ne_zero


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (hcmp : ModTwoTopClassComparison e)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (Φ : RPnCohomologyToModelHom n)
    (hα_fixed : (inducedOnRPPullback f hf 1).hom Φ.alpha = Φ.alpha)
    (hne : projPullback n n (cupPowZMod2 Φ.alpha n) ≠ 0) :
    Odd (degreeOfIso e f) := by
  obtain ⟨hfix, _hnz⟩ := rpAlpha_power_top_fixed_ne_zero Φ f hf hα_fixed
  exact oddMap_degree_odd_of_modTwoTopClassComparison e hcmp f hf
    (cupPowZMod2 Φ.alpha n) hfix hne
end SphereOddDegree
