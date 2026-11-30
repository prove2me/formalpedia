-- Prove2me | Definitions.hex_81.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StFiniteCoverPuncturedPolydisc
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StFiniteCoverPuncturedPolydisc
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T23:41:59.772115+00:00
-- url     : https://prove2.me/theorems/8116716f-7add-4939-97e5-809e583a8545
-- title:
--   St Finite Cover Punctured Polydisc
-- statement:
--   Definitions and structural lemmas for St Finite Cover Punctured Polydisc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StFiniteCoverPuncturedPolydisc.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open Filter Topology
noncomputable section
def FiniteCoverPuncturedPolydisc.Statement : Prop :=
  ∀ (e N : ℕ) (c : Fin (e + 1) → ℂ) (r : ℝ) (Y : Type) [TopologicalSpace Y]
    (p : Y → ↥(Metric.ball c r ∩ {t : Fin (e + 1) → ℂ | t 0 ≠ 0})),
    0 < r → c 0 = 0 → IsCoveringMap p → (∀ z, (p ⁻¹' {z}).encard = N) →
    ∃ (m : ℕ) (ord : Fin m → ℕ) (δ : ℝ)
      (ψ : Fin m → ↥(Metric.ball c δ ∩ {t : Fin (e + 1) → ℂ | t 0 ≠ 0}) → Y),
      0 < δ ∧ δ ≤ 1 ∧ ∑ b, ord b = N ∧ (∀ b, 1 ≤ ord b) ∧ (∀ b, Continuous (ψ b)) ∧
      (∀ b t, ((p (ψ b t) : Fin (e + 1) → ℂ)) =
        Function.update (t : Fin (e + 1) → ℂ) 0 ((t : Fin (e + 1) → ℂ) 0 ^ ord b)) ∧
      (∀ b, Function.Injective (ψ b)) ∧
      (∀ b b', b ≠ b' → ∀ t t', ψ b t ≠ ψ b' t') ∧
      (∀ y, dist ((p y : Fin (e + 1) → ℂ)) c < δ ^ N → ∃ b t, ψ b t = y)
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets


