-- Prove2me | solution 1 for SphereOddDegree.spherePullback_fixes_projPullback
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:24:13.063621+00:00
-- url     : https://prove2.me/submissions/7f02dd38-9cde-4bd4-b6ce-5cfce59786a0

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Theorems.hex_2b.hex_16.Thm_SphereOddDegree_inducedOnRP_pullback_naturality_apply

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (f : C(Sphere n, Sphere n))
    (hf : IsOddMap f) (a : rpCohomology n n)
    (ha : inducedOnRPPullback f hf n a = a) :
    spherePullback f n (projPullback n n a) = projPullback n n a := by
  have h := inducedOnRP_pullback_naturality_apply f hf n a
  rw [ha] at h
  exact h.symm
end SphereOddDegree
