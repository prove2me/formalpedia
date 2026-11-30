-- Prove2me | Definitions.hex_3f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfolding
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfolding
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:42:06.007337+00:00
-- url     : https://prove2.me/theorems/3f5a26b3-e320-5448-b1b4-d1e4cabdab43
-- title:
--   Weighted Unfolding
-- statement:
--   Definitions and structural lemmas for Weighted Unfolding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/WeightedUnfolding.lean

import Mathlib
import Definitions.hex_d7.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open NumberField MeasureTheory GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open scoped ENNReal Matrix
def wBelowInd {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {V : HermSpace E N}
    (M : Majorant V) (c : InfinitePlace E → ℝ) (v : Fin N → E) (t : ℝ) (g : RealPts V) : ℝ≥0∞ :=
  if wNorm M c (gAct g⁻¹ (realVec v)) < t then 1 else 0
def WeightedUnfolding.Statement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (V : HermSpace E N)
    (M : Majorant V) (c : InfinitePlace E → ℝ), (∀ w, 0 < c w) →
    ∀ (L : Submodule (𝓞 E) (Fin N → E)) (v₀ : Fin N → E),
    IsLattice L → v₀ ∈ L → v₀ ≠ 0 → V.h v₀ v₀ = 0 →
    ∀ μ : Measure (RealPts V), μ.IsHaarMeasure →
    ∃ s : Set (RealPts V), MeasurableSet s ∧ IsFundamentalDomain (gammaVecInf V L v₀) s μ ∧
      (∫⁻ g in s, wBelowInd M c v₀ 1 g ∂μ) < ⊤ ∧
      ∀ t : ℝ, 0 < t → (∫⁻ g in s, wBelowInd M c v₀ t g ∂μ) =
        ENNReal.ofReal t ^ (2 * fDeg E * (N - 1)) * ∫⁻ g in s, wBelowInd M c v₀ 1 g ∂μ
end GroundTheory.Heights₂.Heights.NineStatements


