-- Prove2me | solution 1 for SphereOddDegree.oddMap_degree_odd_of_modTwoTopClassComparison
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:31:55.482421+00:00
-- url     : https://prove2.me/submissions/bb5c62ee-8634-4d6e-bdad-b5167527d544

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Theorems.hex_2f.hex_87.Thm_SphereOddDegree_spherePullback_fixes_projPullback
import Theorems.hex_b5.hex_71.Thm_SphereOddDegree_degreeOfIso_intCast_zmodTwo_eq_one_iff_odd


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (hcmp : ModTwoTopClassComparison e)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f) (a : rpCohomology n n)
    (hfix : inducedOnRPPullback f hf n a = a)
    (hne : projPullback n n a ≠ 0) :
    Odd (degreeOfIso e f) :=
  (degreeOfIso_intCast_zmodTwo_eq_one_iff_odd e f).mp
    (hcmp f (projPullback n n a)
      (spherePullback_fixes_projPullback f hf a hfix) hne)
end SphereOddDegree
