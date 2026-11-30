-- Prove2me | Definitions.hex_6c.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDegreeFibre
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDegreeFibre
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:44:17.137359+00:00
-- url     : https://prove2.me/theorems/6cbbd342-a847-4cfc-be83-13a57c972864
-- title:
--   Statements Degree Fibre
-- statement:
--   Definitions and structural lemmas for Statements Degree Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsDegreeFibre.lean

import Mathlib
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
def FibreDegreeSum.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (P : Ideal (MRing ι)) (e : ℕ) (a : Fin e → K → ℤ) (p : ℕ),
    IsArithVar P (e + 1) → p.Prime →
      NumbersDVR.intNum ℚ (P.map (MvPolynomial.map (Int.castRingHom ℚ))) a =
        ∑ᶠ V ∈ divSupp P (C (p : ℤ)), (multAt (P ⊔ Ideal.span {C (p : ℤ)}) V : ℤ) * geoNum e V a
end GroundTheory.Heights₂.Heights.Targets


