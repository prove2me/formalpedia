-- Prove2me | Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
-- name    : NRR_OddSphereDegree_FinalOddMapComparison
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T13:02:51.725136+00:00
-- url     : https://prove2.me/theorems/31865176-a5f6-5e2e-a005-e4d6b86216dc
-- title:
--   Final Odd Map Comparison
-- statement:
--   Definitions and structural lemmas for Final Odd Map Comparison, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
set_option autoImplicit true
noncomputable section
open CategoryTheory
namespace SphereOddDegree
def ModTwoTopClassComparison {n : ℕ} (e : SphereTopHomologyIso n) : Prop :=
  ∀ (f : C(Sphere n, Sphere n)) (c : sphereCohomology n n),
    spherePullback f n c = c → c ≠ 0 → (degreeOfIso e f : ZMod 2) = 1
def ModTwoTopHomologyScalar {n : ℕ} (e : SphereTopHomologyIso n) : Prop :=
  ∀ (f : C(Sphere n, Sphere n)) (z : homologyZMod2 (TopCat.of (Sphere n)) n),
    (homologyPushZMod2 (TopCat.ofHom f) n).hom z = (degreeOfIso e f : ZMod 2) • z
def OddMapFixesTopClass (n : ℕ) : Prop :=
  ∀ f : C(Sphere n, Sphere n), IsOddMap f →
    ∃ c : sphereCohomology n n, c ≠ 0 ∧ spherePullback f n c = c
end SphereOddDegree


