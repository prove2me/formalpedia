-- Prove2me | Definitions.hex_00.hex_65.Def_SingularityLab_C2ProofContext_Geometry_C2TrappedFocalEvent
-- name    : SingularityLab_C2ProofContext_Geometry_C2TrappedFocalEvent
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:47:26.212365+00:00
-- url     : https://prove2.me/theorems/006548b4-f337-5cc6-b13d-055d4a8fd7e4
-- title:
--   Singularity Theorems II: C2TrappedFocalEvent construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.C2TrappedFocalEvent`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.c`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.c_ne`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.casesOn`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.e`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.endpoint_exists`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.focalComb_eq`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.focalData`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.frameAnchor`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.mk`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.mk.noConfusion`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.n`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.negative_index`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.noConfusion`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.nullFrame`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.rec`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.recOn`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.t₁`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.t₁_bound`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.t₁_mem`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.t₁_pos`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.t₁_segment`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.zero_index`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.β`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy.affine`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy.casesOn`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy.focal`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy.rec`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy.recOn`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2TrappedFocalEvent.lean, retained whole commands within lines 32–77. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2TrappedFocalEvent.lean#L32-L77. The GitHub mirror push is a separate publication operation.

import Mathlib
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UnitInterval
import Definitions.hex_c7.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_SG32Bridge
import Definitions.hex_de.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG35Spec
import Definitions.hex_37.hex_d5.Def_SingularityLab_C2ProofContext_Geometry_C2Q3Spec
import Definitions.hex_24.hex_d6.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNullDevelopment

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
namespace SingularityLab.Geometry.C1Along
end SingularityLab.Geometry.C1Along
namespace SingularityLab.Geometry.C2ChartBall
end SingularityLab.Geometry.C2ChartBall
namespace SingularityLab.Geometry.FormAlg
end SingularityLab.Geometry.FormAlg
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
end SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk




set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG31Spec SG32Spec SG34Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- The focal branch of SG34, with the null-frame and negative-index data retained explicitly. -/
structure C2FocalTimeCertificate
    (d : ℕ) [NeZero d] (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ)
    (J : Fin d → ℝ → E) where
  n : ℝ → E
  e : Fin d → ℝ → E
  nullFrame : S.IsNullFrameAlong (normalGeo S σ ℓ u₀) n e (normalDom S σ ℓ u₀)
  frameAnchor : ∀ a, e a 0 = SG32Spec.surfTan σ u₀ (u a)
  t₁ : ℝ
  t₁_mem : t₁ ∈ normalDom S σ ℓ u₀
  t₁_pos : 0 < t₁
  t₁_bound : t₁ ≤ (d : ℝ) / -SG32Spec.nullExpansion S σ ℓ u₀ u
  t₁_segment : Icc 0 t₁ ⊆ normalDom S σ ℓ u₀
  focalData : SG31Spec.IsNullFocalForData S (normalGeo S σ ℓ u₀)
    (normalDom S σ ℓ u₀) e (SG32Spec.chiMat S σ ℓ u₀ u) 0 t₁
  c : Fin d → ℝ
  c_ne : c ≠ 0
  β : ℝ
  focalComb_eq : SG34Spec.focalComb J c t₁ = β • vel (E := E) (normalGeo S σ ℓ u₀) t₁
  zero_index : S.indexForm (normalGeo S σ ℓ u₀)
      (SG34Spec.screenFocal S σ ℓ u₀ J c β t₁) 0 t₁ +
      SG32Spec.chiForm S σ ℓ u₀
        (∑ a, c a • u a) (∑ a, c a • u a) = 0
  endpoint_exists : ∃ b ∈ normalDom S σ ℓ u₀, t₁ < b
  negative_index : ∀ b ∈ normalDom S σ ℓ u₀, t₁ < b →
    ∃ V₁ V₂ : ℝ → E,
      C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀) ∧
      C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀) ∧
      (∀ t ∈ normalDom S σ ℓ u₀,
        S.gA (normalGeo S σ ℓ u₀) V₁ (vel (E := E) (normalGeo S σ ℓ u₀)) t = 0 ∧
        S.gA (normalGeo S σ ℓ u₀) V₂ (vel (E := E) (normalGeo S σ ℓ u₀)) t = 0) ∧
      V₁ 0 = SG32Spec.surfTan σ u₀ (∑ a, c a • u a) ∧
      V₁ t₁ = V₂ t₁ ∧ V₂ b = 0 ∧
      SG34Spec.surfaceIndex S σ ℓ u₀ (∑ a, c a • u a) V₁ V₂ t₁ b < 0

/-- The exact SG34 dichotomy, with the focal branch represented by the typed certificate. -/
inductive C2TrappedFocalDichotomy (S : LorentzSpacetimeC2 E X)
    (d : ℕ) [NeZero d] (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ)
    (J : Fin d → ℝ → E) : Prop
  | focal : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J →
      C2TrappedFocalDichotomy (S := S) d σ ℓ u₀ u J
  | affine : (∀ t ∈ normalDom S σ ℓ u₀,
      t < (d : ℝ) / -SG32Spec.nullExpansion S σ ℓ u₀ u) →
      C2TrappedFocalDichotomy (S := S) d σ ℓ u₀ u J







end LorentzSpacetimeC2

end SingularityLab.Geometry


