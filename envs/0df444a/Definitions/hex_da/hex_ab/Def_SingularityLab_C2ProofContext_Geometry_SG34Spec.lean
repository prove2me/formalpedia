-- Prove2me | Definitions.hex_da.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG34Spec
-- name    : SingularityLab_C2ProofContext_Geometry_SG34Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:42:05.505735+00:00
-- url     : https://prove2.me/theorems/daab4511-6642-5dd9-910a-985082c298c7
-- title:
--   Singularity Theorems II: SG34Spec construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.SG34Spec`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.SG34Spec.SurfaceFocalIndex`, `SingularityLab.Geometry.SG34Spec.SurfaceFocalScreen`, `SingularityLab.Geometry.SG34Spec.TrappedFocalIndexPackage`, `SingularityLab.Geometry.SG34Spec.focalComb`, `SingularityLab.Geometry.SG34Spec.screenFocal`, `SingularityLab.Geometry.SG34Spec.surfaceIndex`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG34Spec.lean, retained whole commands within lines 75–196. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG34Spec.lean#L75-L196. The GitHub mirror push is a separate publication operation.

import Mathlib
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Definitions.hex_4e.hex_63.Def_SingularityLab_C2ProofContext_Geometry_SG33Spec

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.Geometry.PW
end SingularityLab.Geometry.PW
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.PlaneWave
end SingularityLab.Geometry.PlaneWave
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
namespace SingularityLab.Geometry.SG29RSpec
end SingularityLab.Geometry.SG29RSpec
namespace SingularityLab.Geometry.SG29Spec
end SingularityLab.Geometry.SG29Spec
namespace SingularityLab.Geometry.SG30Spec
end SingularityLab.Geometry.SG30Spec
namespace SingularityLab.Geometry.SG31Spec
end SingularityLab.Geometry.SG31Spec
namespace SingularityLab.Geometry.SG32Spec
end SingularityLab.Geometry.SG32Spec
namespace SingularityLab.Geometry.SG33Spec
end SingularityLab.Geometry.SG33Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.ForwardHalfPlateauAverage
end SingularityLab.MatrixODE.ForwardHalfPlateauAverage
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
namespace SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
end SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.IsVariation
end SingularityLab.Geometry.LorentzMetric.IsVariation
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch
namespace SingularityLab.Geometry.LorentzMetric.UNData
end SingularityLab.Geometry.LorentzMetric.UNData
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
end SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
namespace SingularityLab.Geometry.LorentzSpacetime.C1At
end SingularityLab.Geometry.LorentzSpacetime.C1At
namespace SingularityLab.Geometry.LorentzSpacetime.CCone
end SingularityLab.Geometry.LorentzSpacetime.CCone
namespace SingularityLab.Geometry.LorentzSpacetime.CLIn
end SingularityLab.Geometry.LorentzSpacetime.CLIn
namespace SingularityLab.Geometry.LorentzSpacetime.Caus
end SingularityLab.Geometry.LorentzSpacetime.Caus
namespace SingularityLab.Geometry.LorentzSpacetime.CausLen
end SingularityLab.Geometry.LorentzSpacetime.CausLen
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover
end SingularityLab.Geometry.LorentzSpacetime.CausalCover
namespace SingularityLab.Geometry.LorentzSpacetime.Chain
end SingularityLab.Geometry.LorentzSpacetime.Chain
namespace SingularityLab.Geometry.LorentzSpacetime.ChartC
end SingularityLab.Geometry.LorentzSpacetime.ChartC
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.ChartT
end SingularityLab.Geometry.LorentzSpacetime.ChartT
namespace SingularityLab.Geometry.LorentzSpacetime.Chron
end SingularityLab.Geometry.LorentzSpacetime.Chron
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg
end SingularityLab.Geometry.LorentzSpacetime.GSeg
namespace SingularityLab.Geometry.LorentzSpacetime.HyperData
end SingularityLab.Geometry.LorentzSpacetime.HyperData
namespace SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
end SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzSpacetime.IsAchronal
end SingularityLab.Geometry.LorentzSpacetime.IsAchronal
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
end SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
end SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
namespace SingularityLab.Geometry.LorentzSpacetime.IsPiece
end SingularityLab.Geometry.LorentzSpacetime.IsPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart
end SingularityLab.Geometry.LorentzSpacetime.LCChart
namespace SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
end SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
namespace SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.PW
end SingularityLab.Geometry.LorentzSpacetime.PW
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.PastRay
end SingularityLab.Geometry.LorentzSpacetime.PastRay
namespace SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.ScreenData
end SingularityLab.Geometry.LorentzSpacetime.ScreenData
namespace SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
end SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
namespace SingularityLab.Geometry.LorentzSpacetime.TCone
end SingularityLab.Geometry.LorentzSpacetime.TCone
namespace SingularityLab.Geometry.LorentzSpacetime.TL
end SingularityLab.Geometry.LorentzSpacetime.TL
namespace SingularityLab.Geometry.LorentzSpacetime.TLs
end SingularityLab.Geometry.LorentzSpacetime.TLs
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneC
end SingularityLab.Geometry.LorentzSpacetimeC2.coneC
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneT
end SingularityLab.Geometry.LorentzSpacetimeC2.coneT
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
namespace SingularityLab.Geometry.LorentzMetric.UNData.mk
end SingularityLab.Geometry.LorentzMetric.UNData.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
end SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
namespace SingularityLab.Geometry.LorentzSpacetime.Chain.mk
end SingularityLab.Geometry.LorentzSpacetime.Chain.mk
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
end SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
end SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG34Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec SG33Spec
open Minkowski (E4 ev)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



/-- (Construction) the focal combination `Σ c_a J_a`. -/
noncomputable def focalComb {d : ℕ} (J : Fin d → ℝ → E) (c : Fin d → ℝ) : ℝ → E :=
  fun t => ∑ a, c a • J a t

/-- (Construction) the screen focal field `Σ c_a J_a + ((−β/t₁) t) γ′` (vanishes at `t₁` when
`Σ c_a J_a (t₁) = β γ′(t₁)`). -/
noncomputable def screenFocal (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (J : Fin d → ℝ → E) (c : Fin d → ℝ) (β t₁ : ℝ) :
    ℝ → E :=
  fun t => focalComb J c t + ((-β / t₁) * t) • vel (normalGeo S σ ℓ u₀) t

/-- (Construction) the surface-boundary index of a broken field:
`I(V₁; 0, t₁) + I(V₂; t₁, b) + χ(w, w)`. -/
noncomputable def surfaceIndex (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) (t₁ b : ℝ) : ℝ :=
  S.indexForm (normalGeo S σ ℓ u₀) V₁ 0 t₁ + S.indexForm (normalGeo S σ ℓ u₀) V₂ t₁ b +
    chiForm S σ ℓ u₀ w w



/-- **G9: the screen focal field** — actual Jacobi field on `D`, screen, initial value `∂_wσ`,
zero at `t₁`, non-tangential positive `D_t` at `t₁`, zero surface index on `[0, t₁]`. -/
def SurfaceFocalScreen (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 →
  ∀ (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ → IsOrthonormalTangent S σ u₀ u →
    ∀ J : Fin d → ℝ → E, IsSurfaceJacobi S σ ℓ u₀ u J →
    ∀ (c : Fin d → ℝ) (t₁ β : ℝ), c ≠ 0 → t₁ ∈ normalDom S σ ℓ u₀ → 0 < t₁ →
      focalComb J c t₁ = β • vel (normalGeo S σ ℓ u₀) t₁ →
      S.IsJacobiAlong (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) (normalDom S σ ℓ u₀) ∧
      screenFocal S σ ℓ u₀ J c β t₁ 0 = surfTan σ u₀ (∑ a, c a • u a) ∧
      screenFocal S σ ℓ u₀ J c β t₁ t₁ = 0 ∧
      (∀ t ∈ normalDom S σ ℓ u₀,
        S.gA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) (vel (normalGeo S σ ℓ u₀)) t = 0 ∧
        S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁))
          (vel (normalGeo S σ ℓ u₀)) t = 0) ∧
      (∀ μ : ℝ, S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) t₁ ≠
        μ • vel (normalGeo S σ ℓ u₀) t₁) ∧
      0 < S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁))
        (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁)) t₁ ∧
      S.indexForm (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) 0 t₁ +
        chiForm S σ ℓ u₀ (∑ a, c a • u a) (∑ a, c a • u a) = 0

/-- **G10: negative surface index beyond a focal point** (explicit broken construction) and the
SG-33 actual variation carrying the focal combination on a box containing `[0, b]`. -/
def SurfaceFocalIndex (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 →
  ∀ (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ → IsOrthonormalTangent S σ u₀ u →
    ∀ J : Fin d → ℝ → E, IsSurfaceJacobi S σ ℓ u₀ u J →
    ∀ (c : Fin d → ℝ) (t₁ β b : ℝ), c ≠ 0 → t₁ ∈ normalDom S σ ℓ u₀ → 0 < t₁ →
      focalComb J c t₁ = β • vel (normalGeo S σ ℓ u₀) t₁ → b ∈ normalDom S σ ℓ u₀ → t₁ < b →
      ∃ P : ℝ → E, S.IsParallelAlong (normalGeo S σ ℓ u₀) P (normalDom S σ ℓ u₀) ∧
        P t₁ = -S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) t₁ ∧
        C1Along (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) (normalDom S σ ℓ u₀) ∧
        C1Along (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) (normalDom S σ ℓ u₀) ∧
        (∀ t ∈ normalDom S σ ℓ u₀,
          S.gA (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) (vel (normalGeo S σ ℓ u₀)) t = 0) ∧
        conjCorrector P 0 t₁ b 0 = 0 ∧ conjCorrector P 0 t₁ b b = 0 ∧
        conjCorrector P 0 t₁ b t₁ = P t₁ ∧
        0 < conjEps
          (S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁))
            (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁)) t₁)
          (S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) 0 t₁ +
            S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) t₁ b) ∧
        ∀ ε : ℝ,
          (fun t => screenFocal S σ ℓ u₀ J c β t₁ t + ε • conjCorrector P 0 t₁ b t) 0 =
            surfTan σ u₀ (∑ a, c a • u a) ∧
          (fun t => screenFocal S σ ℓ u₀ J c β t₁ t + ε • conjCorrector P 0 t₁ b t) t₁ =
            (fun t => ε • conjCorrector P 0 t₁ b t) t₁ ∧
          surfaceIndex S σ ℓ u₀ (∑ a, c a • u a)
              (fun t => screenFocal S σ ℓ u₀ J c β t₁ t + ε • conjCorrector P 0 t₁ b t)
              (fun t => ε • conjCorrector P 0 t₁ b t) t₁ b =
            -2 * ε * S.gA (normalGeo S σ ℓ u₀)
                (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁))
                (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁)) t₁ +
              ε ^ 2 * (S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) 0 t₁ +
                S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) t₁ b) ∧
          (ε = conjEps
              (S.gA (normalGeo S σ ℓ u₀)
                (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁))
                (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁)) t₁)
              (S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) 0 t₁ +
                S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) t₁ b) →
            surfaceIndex S σ ℓ u₀ (∑ a, c a • u a)
              (fun t => screenFocal S σ ℓ u₀ J c β t₁ t + ε • conjCorrector P 0 t₁ b t)
              (fun t => ε • conjCorrector P 0 t₁ b t) t₁ b < 0) ∧
        ∃ L R δ : ℝ, b < R ∧ NormalVarBox S σ ℓ u₀ (∑ a, c a • u a) L R δ ∧
          ∀ t ∈ Ioo L R,
            varField (E := E) (normalVar S σ ℓ u₀ (∑ a, c a • u a)) t = focalComb J c t

/-- **G11: package** — the frozen SG-32 G5 dichotomy (same frame and maximal domain) with, in the
focal branch, a negative surface-index direction beyond the focal point for every `b ∈ D`. -/
def TrappedFocalIndexPackage (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → 0 < d →
  ∀ (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ → IsOrthonormalTangent S σ u₀ u →
    nullExpansion S σ ℓ u₀ u < 0 →
    (∀ t ∈ normalDom S σ ℓ u₀, 0 ≤ t → 0 ≤ S.ricA (normalGeo S σ ℓ u₀) t) →
    ∀ J : Fin d → ℝ → E, IsSurfaceJacobi S σ ℓ u₀ u J →
    ∃ (n : ℝ → E) (e : Fin d → ℝ → E),
      S.IsNullFrameAlong (normalGeo S σ ℓ u₀) n e (normalDom S σ ℓ u₀) ∧
      (∀ a, e a 0 = surfTan σ u₀ (u a)) ∧
      ((∃ t₁ ∈ normalDom S σ ℓ u₀, 0 < t₁ ∧ t₁ ≤ (d : ℝ) / -nullExpansion S σ ℓ u₀ u ∧
          Icc 0 t₁ ⊆ normalDom S σ ℓ u₀ ∧
          IsNullFocalForData S (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) e
            (chiMat S σ ℓ u₀ u) 0 t₁ ∧
          ∃ c : Fin d → ℝ, c ≠ 0 ∧ ∃ β : ℝ,
            focalComb J c t₁ = β • vel (normalGeo S σ ℓ u₀) t₁ ∧
            S.indexForm (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) 0 t₁ +
              chiForm S σ ℓ u₀ (∑ a, c a • u a) (∑ a, c a • u a) = 0 ∧
            (∃ b ∈ normalDom S σ ℓ u₀, t₁ < b) ∧
            ∀ b ∈ normalDom S σ ℓ u₀, t₁ < b →
              ∃ V₁ V₂ : ℝ → E,
                C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀) ∧
                C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀) ∧
                (∀ t ∈ normalDom S σ ℓ u₀,
                  S.gA (normalGeo S σ ℓ u₀) V₁ (vel (normalGeo S σ ℓ u₀)) t = 0 ∧
                  S.gA (normalGeo S σ ℓ u₀) V₂ (vel (normalGeo S σ ℓ u₀)) t = 0) ∧
                V₁ 0 = surfTan σ u₀ (∑ a, c a • u a) ∧ V₁ t₁ = V₂ t₁ ∧ V₂ b = 0 ∧
                surfaceIndex S σ ℓ u₀ (∑ a, c a • u a) V₁ V₂ t₁ b < 0) ∨
        ∀ t ∈ normalDom S σ ℓ u₀, t < (d : ℝ) / -nullExpansion S σ ℓ u₀ u)



end General



section Control











end Control

end SG34Spec

end SingularityLab.Geometry


