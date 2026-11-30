-- Prove2me | Definitions.hex_d7.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedScaling
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedScaling
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:30:39.665138+00:00
-- url     : https://prove2.me/theorems/d7fc54dd-78ca-5da5-b387-d45c1560d107
-- title:
--   Weighted Scaling
-- statement:
--   Definitions and structural lemmas for Weighted Scaling, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/WeightedScaling.lean

import Mathlib
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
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
section Weighted
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {N : ℕ}
def wNorm {V : HermSpace K N} (M : Majorant V) (c : InfinitePlace K → ℝ)
    (x : InfinitePlace K → Fin N → ℂ) : ℝ :=
  Real.sqrt (∑ w, c w * (ReciprocityTheory.ChartRestriction.G.SA.hf (starRingEnd ℂ) (M.H w) (x w) (x w)).re)
def wCount {V : HermSpace K N} (M : Majorant V) (c : InfinitePlace K → ℝ) (VV : Set (Fin N → K))
    (t : ℝ) (g : RealPts V) : ℝ≥0∞ :=
  (({v | v ∈ VV ∧ wNorm M c (gAct g⁻¹ (realVec v)) < t} : Set (Fin N → K)).encard : ℝ≥0∞)
end Weighted
def WeightedScaling.Statement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (V : HermSpace E N)
    (M : Majorant V) (c : InfinitePlace E → ℝ), (∀ w, 0 < c w) →
    ∀ (L : Submodule (𝓞 E) (Fin N → E)) (VV : Set (Fin N → E)),
    IsLattice L → VV ⊆ L → (∀ v ∈ VV, v ≠ 0 ∧ V.h v v = 0) →
    (∀ g : unitaryGroup V, g ∈ stab V L → ∀ v ∈ VV,
      ((g : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ v ∈ VV) →
    ∀ μ : Measure (RealPts V), μ.IsHaarMeasure →
    ∀ s : Set (RealPts V), IsFundamentalDomain (gammaInf V L) s μ →
    ∀ t : ℝ, (∀ θ : ℝ, 0 < θ → (∫⁻ g in s, wCount M c VV (θ * t) g ∂μ) =
        ENNReal.ofReal θ ^ (2 * fDeg E * (N - 1)) * ∫⁻ g in s, wCount M c VV t g ∂μ) ∧
      ((∃ C : ℕ, ∀ v ∈ VV, lineIndex L v ≤ C) → (∫⁻ g in s, wCount M c VV t g ∂μ) < ⊤)
end GroundTheory.Heights₂.Heights.NineStatements


