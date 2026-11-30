-- Prove2me | Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegularInjectivePieces
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegularInjectivePieces
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:05:44.728908+00:00
-- url     : https://prove2.me/theorems/672ffb77-a063-4fe8-b8f0-d8499be9a6e2
-- title:
--   St Regular Injective Pieces
-- statement:
--   Definitions and structural lemmas for St Regular Injective Pieces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StRegularInjectivePieces.lean

import Mathlib
import Definitions.hex_01.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StParamChartInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
def RegularInjectivePieces.Statement : Prop :=
  ∀ (d : ℕ) (U : Set (Fin d → ℂ)) (g : (Fin d → ℂ) → Fin d → ℂ), IsOpen U → DifferentiableOn ℂ g U →
    ∃ P : ℕ → Set (Fin d → ℂ), (∀ i, MeasurableSet (P i)) ∧ Pairwise (Function.onFun Disjoint P) ∧
      ⋃ i, P i = {w | w ∈ U ∧ LinearMap.det (fderiv ℂ g w : (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ) ≠ 0} ∧
      ∀ i, Set.InjOn g (P i)
end
end GroundTheory.Heights₂.Heights


