-- Prove2me | Definitions.hex_ef.hex_af.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNormalDirections
-- name    : SingularityLab_C2ProofContext_Geometry_C2CompactNormalDirections
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:59:03.250827+00:00
-- url     : https://prove2.me/theorems/efaf12d3-11d0-55ad-a72c-032f068710d3
-- title:
--   Singularity Theorems II: C2CompactNormalDirections construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.C2CompactNormalDirections`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.atlas_mem`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.carrierChart`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.casesOn`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.e`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.immersion`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.mk`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.mk.noConfusion`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.noConfusion`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.normalMap`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.normalMap_proj`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.normalMap_read`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.normals`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.parameter_sub`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.r`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.radius_pos`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.range_normalMap_subset`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.rec`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.recOn`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.regular`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.source`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.u₀`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.σ`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair.normalDirection_mk_mem_iff`, `SingularityLab.Geometry.LorentzSpacetimeC2.c2ChartUnitNormalBundle`, `SingularityLab.Geometry.LorentzSpacetimeC2.c2NormalDirectionSet`, `SingularityLab.Geometry.LorentzSpacetimeC2.c2NormalDirectionSet_iff_in_patch`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2CompactNormalDirections.lean, retained whole commands within lines 32–369. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2CompactNormalDirections.lean#L32-L369. The GitHub mirror push is a separate publication operation.

import Mathlib
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UnitInterval
import Definitions.hex_ad.hex_0e.Def_SingularityLab_C2ProofContext_Geometry_C2ChartNullDirections
import Definitions.hex_24.hex_0e.Def_SingularityLab_C2ProofContext_Geometry_C2DirectionSphereBundle
import Definitions.hex_d7.hex_f1.Def_SingularityLab_C2ProofContext_Geometry_C2EmbeddedChartRead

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
namespace SingularityLab.Geometry.C2EmbeddedCarrierChart
end SingularityLab.Geometry.C2EmbeddedCarrierChart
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
namespace SingularityLab.Geometry.C2EmbeddedCarrierChart.mk
end SingularityLab.Geometry.C2EmbeddedCarrierChart.mk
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate
end SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCoreComplete
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCoreComplete
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy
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
namespace SingularityLab.Geometry.SG32Spec.IsNullNormalSurfaceAt
end SingularityLab.Geometry.SG32Spec.IsNullNormalSurfaceAt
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology SG32Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- The normal constraint is the zero continuous linear functional on the actual tangent map. -/
def c2ChartUnitNormalBundle (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
    (φ : (Fin 2 → ℝ) → E) (K : Set (Fin 2 → ℝ)) : Set ((Fin 2 → ℝ) × E) :=
  {n | n ∈ S.c2ChartUnitNullBundle e he φ K ∧
    (((S.metric e he).g (φ n.1)) n.2).comp (fderiv ℝ φ n.1) = 0}



/-- A regular closed parameter ball in one actual chart of exactly the given carrier.
Compactness of its normal directions is a theorem, never a field. -/
structure C2RegularCarrierPatch (Z : Set X) where
  σ : (Fin 2 → ℝ) → X
  u₀ : Fin 2 → ℝ
  carrierChart : C2EmbeddedCarrierChart Z σ u₀
  e : OpenPartialHomeomorph X E
  atlas_mem : e ∈ atlas E X
  r : ℝ
  radius_pos : 0 < r
  parameter_sub : Metric.closedBall u₀ r ⊆ carrierChart.parameterDomain
  source : ∀ u ∈ Metric.closedBall u₀ r, σ u ∈ e.source
  regular : ∀ u ∈ Metric.closedBall u₀ r, ContDiffAt ℝ 2 (fun a => e (σ a)) u
  immersion : ∀ u ∈ Metric.closedBall u₀ r,
    Function.Injective (fderiv ℝ (fun a => e (σ a)) u)

variable {S}



variable (S)

/-- Actual normal directions in the continuous normalized tangent sphere bundle. The witness
is a regular exact parameterization of the same carrier, with no compactness provider. -/
def c2NormalDirectionSet (Z : Set X) : Set (C2DirectionSphereTotalSpace (E := E) (X := X)) :=
  {q | q.proj ∈ Z ∧ ∃ (σ : (Fin 2 → ℝ) → X) (u : Fin 2 → ℝ)
    (_C : C2EmbeddedCarrierChart Z σ u) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
    σ u = q.proj ∧ q.proj ∈ e.source ∧
      ContDiffAt ℝ 2 (fun a => e (σ a)) u ∧
      Function.Injective (fderiv ℝ (fun a => e (σ a)) u) ∧
      (((c2DirectionSphereLocalTriv (⟨e, he⟩ : atlas E X)) q).2 : E) ∈
        S.c2ChartNormalFiber e he (σ u) (fderiv ℝ (fun a => e (σ a)) u)}

namespace C2RegularCarrierPatch

variable {Z : Set X} (Q : C2RegularCarrierPatch (E := E) Z)

noncomputable def normals : Set ((Fin 2 → ℝ) × E) :=
  S.c2ChartUnitNormalBundle Q.e Q.atlas_mem (fun u => Q.e (Q.σ u))
    (Metric.closedBall Q.u₀ Q.r)





/-- Inclusion of one compact piece of actual normal directions into the continuous sphere
bundle, by the inverse of its actual local trivialization. -/
noncomputable def normalMap (n : Q.normals S) :
    C2DirectionSphereTotalSpace (E := E) (X := X) :=
  (c2DirectionSphereLocalTriv (⟨Q.e, Q.atlas_mem⟩ : atlas E X)).toOpenPartialHomeomorph.symm
    (Q.σ n.1.1, ⟨n.1.2, n.2.1.2.1⟩)





end C2RegularCarrierPatch

variable {S}

/-- Every regular exact carrier chart reads the intrinsic subset as its actual normal fiber. -/
theorem c2NormalDirectionSet_iff_in_patch {Z : Set X}
    (Q : C2RegularCarrierPatch (E := E) Z)
    (q : C2DirectionSphereTotalSpace (E := E) (X := X)) {u : Fin 2 → ℝ}
    (hu : u ∈ Metric.closedBall Q.u₀ Q.r) (hpoint : Q.σ u = q.proj) :
    q ∈ S.c2NormalDirectionSet Z ↔
      ((c2DirectionSphereLocalTriv (⟨Q.e, Q.atlas_mem⟩ : atlas E X) q).2 : E) ∈
        S.c2ChartNormalFiber Q.e Q.atlas_mem (Q.σ u)
          (fderiv ℝ (fun a => Q.e (Q.σ a)) u) := by
  constructor
  · rintro ⟨_, σ, v, C, e, he, hp, hx, hσ, hinj, hn⟩
    have hp' : σ v = Q.σ u := hp.trans hpoint.symm
    have htarget : σ v ∈ Q.e.source := hp' ▸ Q.source u hu
    have hsource : σ v ∈ e.source := hp ▸ hx
    have himage := c2ChartNormalFiber_transport_of_same_carrier (S := S) C
      (Q.carrierChart.recenter (Q.parameter_sub hu)) he Q.atlas_mem
      hsource htarget hσ (Q.regular u hu) hinj (Q.immersion u hu) hp'
    have hmem : c2UnitChartTransport e Q.e (σ v)
        ((c2DirectionSphereLocalTriv (⟨e, he⟩ : atlas E X) q).2 : E) ∈
        S.c2ChartNormalFiber Q.e Q.atlas_mem (Q.σ u)
          (fderiv ℝ (fun a => Q.e (Q.σ a)) u) := by
      rw [← himage]
      exact ⟨_, hn, rfl⟩
    rw [hp, c2DirectionSphereLocalTriv_change (⟨e, he⟩ : atlas E X)
      ⟨Q.e, Q.atlas_mem⟩ q hx (hpoint ▸ Q.source u hu)] at hmem
    exact hmem
  · intro hn
    have hz : q.proj ∈ Z := by
      rw [← hpoint]
      have h : Q.σ u ∈ Z ∩ Q.carrierChart.ambientDomain := by
        rw [← Q.carrierChart.image_eq]
        exact ⟨u, Q.parameter_sub hu, rfl⟩
      exact h.1
    exact ⟨hz, Q.σ, u, Q.carrierChart.recenter (Q.parameter_sub hu), Q.e, Q.atlas_mem,
      hpoint, hpoint ▸ Q.source u hu, Q.regular u hu, Q.immersion u hu, hn⟩

namespace C2RegularCarrierPatch

variable {Z : Set X} (Q : C2RegularCarrierPatch (E := E) Z)

theorem normalMap_proj (n : Q.normals S) : (Q.normalMap S n).proj = Q.σ n.1.1 := rfl

theorem normalMap_read (n : Q.normals S) :
    ((c2DirectionSphereLocalTriv (⟨Q.e, Q.atlas_mem⟩ : atlas E X) (Q.normalMap S n)).2 : E) =
      n.1.2 := by
  have h := (c2DirectionSphereLocalTriv
    (⟨Q.e, Q.atlas_mem⟩ : atlas E X)).toOpenPartialHomeomorph.right_inv
      (show (Q.σ n.1.1, (⟨n.1.2, n.2.1.2.1⟩ : C2DirectionSphere E)) ∈
        (c2DirectionSphereLocalTriv (⟨Q.e, Q.atlas_mem⟩ : atlas E X)).target from
        ⟨Q.source n.1.1 n.2.1.1, mem_univ _⟩)
  exact congrArg (fun p : X × C2DirectionSphere E => (p.2 : E)) h

theorem range_normalMap_subset : Set.range (Q.normalMap S) ⊆ S.c2NormalDirectionSet Z := by
  rintro q ⟨n, rfl⟩
  apply (c2NormalDirectionSet_iff_in_patch Q (Q.normalMap S n) n.2.1.1
    (Q.normalMap_proj n).symm).mpr
  rw [Q.normalMap_read]
  refine ⟨n.2.1.2.1, n.2.1.2.2.1, ?_, ?_⟩
  · intro w
    have h := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ => L w) n.2.2
    exact h
  · exact S.c2ChartUnitNullBundle_future Q.e Q.atlas_mem
      (fun u hu => Q.e.map_source (Q.source u hu)) n.2.1



end C2RegularCarrierPatch







/-- At a selected point of this same carrier the global direction fiber is the actual selected
unit normal fiber. The preferred chart is used only to state the vector reading. -/
theorem C2SelectedFutureNullPair.normalDirection_mk_mem_iff
    (P : C2SelectedFutureNullPair S) {Z : Set X}
    (C : C2EmbeddedCarrierChart Z P.σ P.u₀) {v : E} (hv : ‖v‖ = 1) :
    (⟨P.σ P.u₀, (⟨v, hv⟩ : C2DirectionSphere E)⟩ :
      C2DirectionSphereTotalSpace (E := E) (X := X)) ∈ S.c2NormalDirectionSet Z ↔
      v ∈ P.unitFutureNormalFiber := by
  let q : C2DirectionSphereTotalSpace (E := E) (X := X) := ⟨P.σ P.u₀, ⟨v, hv⟩⟩
  let c : atlas E X := ⟨chartAt E (P.σ P.u₀), chart_mem_atlas E _⟩
  let B := c2DirectionSphereCore (E := E) (X := X)
  have hread : ((c2DirectionSphereLocalTriv c q).2 : E) = v :=
    congrArg (fun p : X × C2DirectionSphere E => (p.2 : E))
      (B.localTrivAt_apply_mk (P.σ P.u₀) ⟨v, hv⟩)
  constructor
  · rintro ⟨_, σ, u, C', e, he, hp, hx, hσ, hinj, hn⟩
    have himage := c2ChartNormalFiber_transport_of_same_carrier (S := S) C' C
      he c.2 (hp ▸ hx) (hp ▸ mem_chart_source E (P.σ P.u₀))
      hσ P.plus_normal.2.1 hinj (surfTan_injective S P.plus_normal) hp
    have hmem : c2UnitChartTransport e c.1 (σ u)
        ((c2DirectionSphereLocalTriv (⟨e, he⟩ : atlas E X) q).2 : E) ∈
        S.c2ChartNormalFiber c.1 c.2 (P.σ P.u₀)
          (fderiv ℝ (fun a => c.1 (P.σ a)) P.u₀) := by
      rw [← himage]
      exact ⟨_, hn, rfl⟩
    have hpq : σ u = q.proj := hp
    rw [hpq, c2DirectionSphereLocalTriv_change (⟨e, he⟩ : atlas E X) c q hx
      (mem_chart_source E (P.σ P.u₀)), hread] at hmem
    exact hmem
  · intro hn
    have hz : P.σ P.u₀ ∈ Z := by
      have h : P.σ P.u₀ ∈ Z ∩ C.ambientDomain := by
        rw [← C.image_eq]
        exact ⟨P.u₀, C.base_mem, rfl⟩
      exact h.1
    refine ⟨hz, P.σ, P.u₀, C, c.1, c.2, rfl, mem_chart_source E _,
      P.plus_normal.2.1, surfTan_injective S P.plus_normal, ?_⟩
    rw [hread]
    exact hn



end LorentzSpacetimeC2
end SingularityLab.Geometry


