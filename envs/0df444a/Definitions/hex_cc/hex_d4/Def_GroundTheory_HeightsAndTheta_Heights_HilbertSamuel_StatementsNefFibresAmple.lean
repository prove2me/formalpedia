-- Prove2me | Definitions.hex_cc.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefFibresAmple
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefFibresAmple
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:05:18.08456+00:00
-- url     : https://prove2.me/theorems/ccd4223c-51d4-5fa3-a458-1958deff09b3
-- title:
--   Statements Nef Fibres Ample
-- statement:
--   Definitions and structural lemmas for Statements Nef Fibres Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsNefFibresAmple.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
def NefFibresAmple.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
    (Ω : Type) [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω) (D : ℕ) (α : K → ℤ) (b a : ℕ),
    IsArithVar (mCoordIdeal y) (D + 1) → NefOnFibres (mCoordIdeal y) α → 1 ≤ b → 1 ≤ a →
    ∀ ℓ : ℕ, ℓ.Prime → KH.AmpleV (ZMod ℓ) (fibreIdeal ℓ y) (b • α + fun _ => (a : ℤ))
end GroundTheory.Heights₂.Heights.HilbertSamuel


