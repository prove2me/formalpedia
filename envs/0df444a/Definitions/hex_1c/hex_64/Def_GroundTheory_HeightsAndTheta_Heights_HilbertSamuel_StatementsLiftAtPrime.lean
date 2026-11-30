-- Prove2me | Definitions.hex_1c.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftAtPrime
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftAtPrime
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:32:07.795809+00:00
-- url     : https://prove2.me/theorems/1c64029c-a94f-59c3-a8f8-f5e4541d6438
-- title:
--   Statements Lift At Prime
-- statement:
--   Definitions and structural lemmas for Statements Lift At Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsLiftAtPrime.lean

import Mathlib
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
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
def LiftAtPrime.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
    (Ω : Type) [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω) (D : ℕ) (N : K → ℤ) (p : ℕ),
    IsArithVar (mCoordIdeal y) (D + 1) → p.Prime → KH.AmpleV (ZMod p) (fibreIdeal p y) N →
    ∃ q t₀ : ℕ, 1 ≤ q ∧ ∀ t : ℕ, t₀ ≤ t →
      ∃ (r : ℕ) (x' : Fin r → Ω), (∀ j, x' j ∈ chartLat y ((t * q) • N) 1) ∧
        ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → ∃ (u : Fin r → Ω) (v : Ω), (∀ j, u j ∈ chartRingZ y c) ∧
          v ∈ chartRingZ y c ∧ ∑ j, u j * (x' j * ∏ k, y ⟨k, c k⟩ ^ (-((t * q) • N) k)) + p * v = 1
end GroundTheory.Heights₂.Heights.HilbertSamuel


