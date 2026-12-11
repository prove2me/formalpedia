-- Prove2me | Definitions.hex_02.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG39Spec
-- name    : SingularityLab_C2ProofContext_Geometry_SG39Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:48:07.332268+00:00
-- url     : https://prove2.me/theorems/02abd56c-1b32-58ff-ace1-ae6e2e194b99
-- title:
--   Singularity Theorems II: SG39Spec construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.SG39Spec`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.SG39Spec.HasFamCoeffs`, `SingularityLab.Geometry.SG39Spec.RadialDensityCoeff`, `SingularityLab.Geometry.SG39Spec.SurfaceDensityIndex`, `SingularityLab.Geometry.SG39Spec.famFirst`, `SingularityLab.Geometry.SG39Spec.famSecond`, `SingularityLab.Geometry.SG39Spec.headAcc`, `SingularityLab.Geometry.SG39Spec.headPair`, `SingularityLab.Geometry.SG39Spec.radialFam`, `SingularityLab.Geometry.SG39Spec.surfFam`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG39Spec.lean, retained whole commands within lines 91–222. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG39Spec.lean#L91-L222. The GitHub mirror push is a separate publication operation.

import Mathlib
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Definitions.hex_a1.hex_07.Def_SingularityLab_C2ProofContext_Geometry_SG38Spec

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
namespace SingularityLab.Geometry.SG34Spec
end SingularityLab.Geometry.SG34Spec
namespace SingularityLab.Geometry.SG35Spec
end SingularityLab.Geometry.SG35Spec
namespace SingularityLab.Geometry.SG36Spec
end SingularityLab.Geometry.SG36Spec
namespace SingularityLab.Geometry.SG37Spec
end SingularityLab.Geometry.SG37Spec
namespace SingularityLab.Geometry.SG38Spec
end SingularityLab.Geometry.SG38Spec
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

namespace SG39Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory
open SG32Spec SG34Spec SG35Spec SG36Spec SG38Spec

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



/-- (Construction) first `s`-coefficient of the actual density at `t`. -/
noncomputable def famFirst (S : LorentzSpacetimeC2 E X) (c : ℝ → ℝ → X) (t : ℝ) : ℝ :=
  deriv (fun s => famDensity S c s t) 0

/-- (Construction) second `s`-coefficient `Q(t)` of the actual density at `t`. -/
noncomputable def famSecond (S : LorentzSpacetimeC2 E X) (c : ℝ → ℝ → X) (t : ℝ) : ℝ :=
  deriv (deriv (fun s => famDensity S c s t)) 0

/-- (Construction) the SG-23 radial family `(s,t) ↦ radialVar γ V s t`. -/
noncomputable def radialFam (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) :
    ℝ → ℝ → X :=
  fun s t => S.radialVar γ V s t

/-- (Construction) the SG-35 glued surface-start family `(s,t) ↦ surfStartVar … s t`. -/
noncomputable def surfFam (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) (τ t₁ : ℝ) : ℝ → ℝ → X :=
  fun s t => surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s t

/-- (Construction) chart-`c` covariant `s`-acceleration of the head piece at `s = 0`
(`c = chartAt E (σ u₀)`): `A(t) = (1 − t/τ) K₀″(0) + (t/τ) K₁″(0) + Γ_c(V_c, V_c)`. -/
noncomputable def headAcc (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V : ℝ → E) (τ t : ℝ) : E :=
  (1 - t / τ) • deriv (deriv (startCorr (E := E) σ u₀ w)) 0 +
    (t / τ) • deriv (deriv (joinCorr S σ ℓ u₀ V τ)) 0 +
    (S.met (σ u₀)).Γ (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t))
      (rep (chartAt E (σ u₀)) (normalGeo S σ ℓ u₀) V t)
      (rep (chartAt E (σ u₀)) (normalGeo S σ ℓ u₀) V t)

/-- (Construction) `g_c(A(t), γ′(t))` in the chart `c = chartAt E (σ u₀)`. -/
noncomputable def headPair (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V : ℝ → E) (τ t : ℝ) : ℝ :=
  (S.met (σ u₀)).g (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t)) (headAcc S σ ℓ u₀ w V τ t)
    (deriv (fun r => chartAt E (σ u₀) (normalGeo S σ ℓ u₀ r)) t)





/-- **Coefficients of the actual density at `t`**: near `s = 0` the density `s ↦ famDensity S c s t`
is differentiable with derivative `D₁`, `D₁(0) = Q₁`, and `D₁` has derivative `Q₂` at `0`. -/
def HasFamCoeffs (S : LorentzSpacetimeC2 E X) (c : ℝ → ℝ → X) (t Q₁ Q₂ : ℝ) : Prop :=
  ∃ D₁ : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => famDensity S c r t) (D₁ s) s) ∧
    D₁ 0 = Q₁ ∧ HasDerivAt D₁ Q₂ 0





/-- **G32: the radial family's density coefficients** — curvature enters the second coefficient
pointwise: `(2 g(D_tV, γ′), 2 q_V)`, `q_V = indexDensity`. -/
def RadialDensityCoeff (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ) (V : ℝ → E), S.IsSpacetimeGeodesic γ I → C1Along γ V I →
    ∀ t ∈ I, famDensity S (radialFam S γ V) 0 t = S.gA γ (vel γ) (vel γ) t ∧
      HasFamCoeffs S (radialFam S γ V) t (2 * S.gA γ (S.covDA γ V) (vel γ) t)
        (2 * S.indexDensity γ V t)



/-- **G34: the SG-38 density coefficients of the actual SG-35 surface-start family and the surface
index** (pointwise on the pieces, boundary values, piecewise continuity, integrated identities). -/
def SurfaceDensityIndex (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    ∀ (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ),
      C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀) →
      C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀) →
      0 < τ → τ < t₁ → t₁ < b → b ∈ normalDom S σ ℓ u₀ →
      V₁ 0 = surfTan σ u₀ w → V₁ t₁ = V₂ t₁ → V₂ b = 0 →
      (∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) →
      (∀ t ∈ Ioo 0 τ,
        HasDerivAt (headPair S σ ℓ u₀ w V₁ τ) (deriv (headPair S σ ℓ u₀ w V₁ τ) t) t ∧
        HasFamCoeffs S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t
          (2 * S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) V₁)
            (vel (normalGeo S σ ℓ u₀)) t)
          (2 * (S.indexDensity (normalGeo S σ ℓ u₀) V₁ t +
            deriv (headPair S σ ℓ u₀ w V₁ τ) t))) ∧
      (∀ t ∈ Ioo τ t₁, HasFamCoeffs S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t
          (2 * S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) V₁)
            (vel (normalGeo S σ ℓ u₀)) t)
          (2 * S.indexDensity (normalGeo S σ ℓ u₀) V₁ t)) ∧
      (∀ t ∈ Ioo t₁ b, HasFamCoeffs S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t
          (2 * S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) V₂)
            (vel (normalGeo S σ ℓ u₀)) t)
          (2 * S.indexDensity (normalGeo S σ ℓ u₀) V₂ t)) ∧
      headPair S σ ℓ u₀ w V₁ τ 0 = nullSecondFF S σ ℓ u₀ w w ∧
      headPair S σ ℓ u₀ w V₁ τ τ = 0 ∧
      ContinuousOn (famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)) (Ioo 0 τ) ∧
      ContinuousOn (famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)) (Ioo τ t₁) ∧
      ContinuousOn (famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)) (Ioo t₁ b) ∧
      IntervalIntegrable (famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)) volume 0 b ∧
      (∫ t in (0 : ℝ)..τ, famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t) =
        2 * (S.indexForm (normalGeo S σ ℓ u₀) V₁ 0 τ + chiForm S σ ℓ u₀ w w) ∧
      (∫ t in (0 : ℝ)..b, famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t) =
        2 * surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b ∧
      (∫ t in (0 : ℝ)..b, famFirst S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t) = 0





end General



section Control























































end Control

end SG39Spec

end SingularityLab.Geometry


