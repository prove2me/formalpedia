-- Prove2me | Definitions.hex_a4.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShareBound
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShareBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:33:12.968137+00:00
-- url     : https://prove2.me/theorems/a495abf6-b65d-4cd7-8e8c-def2581fe037
-- title:
--   Statements Share Bound
-- statement:
--   Definitions and structural lemmas for Statements Share Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/StatementsShareBound.lean

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology
noncomputable section
def shareExp (e : ℕ) : ℕ := (e + 15) / 16
def ShareBound.Statement : Prop :=
  ∀ (n : ℕ) (MS : Type) [TopologicalSpace MS] [T2Space MS] [SecondCountableTopology MS]
    [ConnectedSpace MS] (De : MvPolynomial (Fin n) ℂ) (z : MS → (Fin n → ℂ)) (δ : ℕ)
    (e : ℕ) (f τ w₀ : MS → ℂ) (s : Fin n → MS → ℂ) (hF hθ hτ hW wn rh : MS → ℝ)
    (κ Cf Cτ cw CompactFixesLatticeTheory K : ℝ),
    MvPolynomial.eval 0 De ≠ 0 →
    IsCoveringOfDegree z (complementOf De) δ →
    HolomorphicAlong z f → HolomorphicAlong z τ → HolomorphicAlong z w₀ →
    (∀ p, w₀ p ≠ 0) → (∀ p i, s i p = z p i * w₀ p) →
    (∀ p, 0 < hF p) → (∀ p, 0 < hθ p) → (∀ p, 0 < hτ p) → (∀ p, 0 < hW p) → 0 < κ →
    (∀ p, hF p * hθ p * hτ p ^ shareExp e = κ * hW p ^ e) →
    (∀ p, ‖f p‖ * hF p ≤ Cf) →
    (∃ (θ : MS → ℂ) (Cθ : ℝ), HolomorphicAlong z θ ∧ θ ≠ 0 ∧ ∀ p, ‖θ p‖ * hθ p ≤ Cθ) →
    τ ≠ 0 →
    (∀ p, ‖τ p‖ * hτ p ≤ Cτ * Real.exp (-(4 * rh p))) →
    0 < cw → (∀ p, 0 ≤ wn p) → (∀ p, cw * Real.exp (-(rh p / 2)) ≤ wn p ^ 2) →
    (∀ p, -K ≤ rh p) →
    (∀ p, wn p ≤ CompactFixesLatticeTheory * (hW p * Real.sqrt (‖w₀ p‖ ^ 2 + ∑ i, ‖s i p‖ ^ 2))) →
    f = 0 ∨ ∃ p, z p = 0 ∧ ¬ OrderGT z f p e
section Inhabitant
end Inhabitant
end
end GroundTheory.Heights₂.Heights.EffectiveHS


