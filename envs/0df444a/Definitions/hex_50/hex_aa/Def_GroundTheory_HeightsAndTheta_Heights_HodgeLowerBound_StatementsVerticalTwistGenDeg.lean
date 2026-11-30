-- Prove2me | Definitions.hex_50.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVerticalTwistGenDeg
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVerticalTwistGenDeg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:38:54.839138+00:00
-- url     : https://prove2.me/theorems/50aad536-7728-5299-81cf-39ef1f8a4b7f
-- title:
--   Statements Vertical Twist Gen Deg
-- statement:
--   Definitions and structural lemmas for Statements Vertical Twist Gen Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsVerticalTwistGenDeg.lean

import Mathlib
import Definitions.hex_c5.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StatementsVerticalGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.HilbertSamuel
def VerticalTwistGenDeg.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (d : ℕ) (a : K → ℤ)
    (s : Finset ℕ) (b : ℕ → K → ℤ) (f g : ℕ → MRing ι),
    IsArithVar P (d + 1) → (∀ p ∈ s, p.Prime ∧ IsVerticalDivisorAt P p (b p) (f p) (g p)) →
    genDeg P d (a + ∑ p ∈ s, b p) = genDeg P d a
end GroundTheory.Heights₂.Heights.LowerBoundFree


