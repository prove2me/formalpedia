-- Prove2me | Definitions.hex_e9.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StUnbranchedFibreSections
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StUnbranchedFibreSections
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:46:43.650694+00:00
-- url     : https://prove2.me/theorems/e900e854-541e-4e2f-b9a2-5cdd42c16a3d
-- title:
--   St Unbranched Fibre Sections
-- statement:
--   Definitions and structural lemmas for St Unbranched Fibre Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StUnbranchedFibreSections.lean

import Mathlib
import Definitions.hex_12.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LocalParametrisation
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
open Topology
def UnbranchedFibreSections.Statement : Prop :=
  ∀ (σ : Type) [Fintype σ] (X : Set (σ → ℂ)) (w : σ → ℂ) (B : Set (σ → ℂ)) (d : ℕ)
    (A : (σ → ℂ) →L[ℂ] (Fin d → ℂ)) (D : Set (Fin d → ℂ)) (δ : (Fin d → ℂ) → ℂ) (N : ℕ),
    IsLocalParametrisation X w B A D δ N → ∀ y₀ ∈ D, δ y₀ ≠ 0 →
    ∃ (r : ℝ) (g : Fin N → (Fin d → ℂ) → σ → ℂ), 0 < r ∧ Metric.ball y₀ r ⊆ D ∧
      (∀ y ∈ Metric.ball y₀ r, δ y ≠ 0) ∧ (∀ i, AnalyticOnNhd ℂ (g i) (Metric.ball y₀ r)) ∧
      ∀ y ∈ Metric.ball y₀ r, Function.Injective (fun i => g i y) ∧
        {x | x ∈ X ∩ B ∧ A x = y} = Set.range (fun i => g i y)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets


