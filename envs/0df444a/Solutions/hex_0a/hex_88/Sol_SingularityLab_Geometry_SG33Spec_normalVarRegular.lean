-- Prove2me | solution 1 for SingularityLab.Geometry.SG33Spec.normalVarRegular
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:22:16.038792+00:00
-- url     : https://prove2.me/submissions/64304116-680c-4e1d-bc0c-3de758863f9e

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_83.hex_86.Def_SingularityLab_C2Context_Geometry_C2CausalDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.hex_8f.hex_49.Def_SingularityLab_C2Context_Geometry_C2ConjDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_fe.hex_ff.Def_SingularityLab_C2Context_Geometry_SG31Spec
import Definitions.hex_4a.hex_fa.Def_SingularityLab_C2Context_Geometry_SG32Spec
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_37.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_91.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_ChartCausal
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_d0.hex_da.Def_SingularityLab_C2ProofContext_Geometry_ExpMap
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_da.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_GeodesicFlow
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_94.hex_ad.Def_SingularityLab_C2ProofContext_Geometry_LocalCausal
import Definitions.hex_0c.hex_df.Def_SingularityLab_C2ProofContext_Geometry_LocalCausalChart
import Definitions.hex_17.hex_40.Def_SingularityLab_C2ProofContext_Geometry_LocalNormal
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_53.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_NullNormalPair
import Definitions.hex_69.hex_1c.Def_SingularityLab_C2ProofContext_Geometry_NullSurface
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.hex_f4.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_SG24Spec
import Definitions.hex_f2.hex_f6.Def_SingularityLab_C2ProofContext_Geometry_SG25Spec
import Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.hex_92.hex_5b.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
import Definitions.hex_5e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG28Sat
import Definitions.hex_d7.hex_99.Def_SingularityLab_C2ProofContext_Geometry_SG28Spec
import Definitions.hex_1e.hex_47.Def_SingularityLab_C2ProofContext_Geometry_SG29Reparam
import Definitions.hex_a8.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_SG29Spec
import Definitions.hex_a6.hex_03.Def_SingularityLab_C2ProofContext_Geometry_SG30Spec
import Definitions.hex_66.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_SG31Spec
import Definitions.hex_c7.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_SG32Bridge
import Definitions.hex_52.hex_d0.Def_SingularityLab_C2ProofContext_Geometry_SG32Spec
import Definitions.hex_4e.hex_63.Def_SingularityLab_C2ProofContext_Geometry_SG33Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_0b.hex_80.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsJacobiAlong_eqOn_two
import Theorems.hex_fa.hex_dd.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_gA_vel_const
import Theorems.hex_b7.hex_8a.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_endpointProps_of
import Theorems.hex_c5.hex_4a.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_exists_compact
import Theorems.hex_0b.hex_2b.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_variationProps_of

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

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]





namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] {M : LorentzMetricC2 E}

/-- `covD` depends only on the eventual germ of the vector field. -/
private theorem covD_congr {γ V₁ V₂ : ℝ → E} {t : ℝ} (hV : V₁ =ᶠ[𝓝 t] V₂) :
    M.covD γ V₁ t = M.covD γ V₂ t := by
  simp only [covD, hV.deriv_eq, hV.self_of_nhds]

namespace ChartMapC3

variable (C : M.ChartMapC3) {y : E}





















end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold



section Glue





variable {α β : Type*}



end Glue





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}













end LorentzMetric

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem rep_congr {e : OpenPartialHomeomorph X E} {γ : ℝ → X} {V W : ℝ → E} {t : ℝ}
    (h : V =ᶠ[𝓝 t] W) : rep e γ V =ᶠ[𝓝 t] rep e γ W :=
  h.mono fun s hs => by simp only [rep, hs]



namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)
























































end LorentzSpacetime

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



namespace LorentzMetricC2

















end LorentzMetricC2

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)























/-- **Actual velocity in any chart**: `(e ∘ γ)'(t) = D(transition)(vel γ t)`. -/
private theorem IsSpacetimeGeodesic.hasDerivAt_chart {γ : ℝ → X} {I : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) {t : ℝ} (ht : t ∈ I) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hte : γ t ∈ e.source) :
    HasDerivAt (fun s => e (γ s))
      (fderiv ℝ (transition (chartAt E (γ t)) e) (chartAt E (γ t) (γ t)) (vel γ t)) t :=
  SingularityLab.Geometry.hasDerivAt_chart (h.curveDiffAt S ht) he hte































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

























private theorem covDA_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V t = S.covDA γ W t :=
  LorentzMetricC2.covD_congr (rep_congr h)

private theorem covDA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V =ᶠ[𝓝 t] S.covDA γ W :=
  h.eventuallyEq_nhds.mono fun _ hs => S.covDA_congr hs

private theorem alongDiffAt_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W)
    (hV : AlongDiffAt γ V t) : AlongDiffAt γ W t :=
  hV.congr_of_eventuallyEq (rep_congr h).symm





































private theorem JacobiAt.congr {γ : ℝ → X} {J J' : ℝ → E} {t : ℝ} (h : J =ᶠ[𝓝 t] J')
    (hJ : S.JacobiAt γ J t) : S.JacobiAt γ J' t := by
  have hc := S.covDA_eventuallyEq (γ := γ) h
  refine ⟨⟨alongDiffAt_congr h hJ.1.1, alongDiffAt_congr hc hJ.1.2⟩, ?_⟩
  rw [← S.covDA_congr hc, show S.riemA γ J' (vel γ) (vel γ) t = S.riemA γ J (vel γ) (vel γ) t by
    simp only [riemA, h.self_of_nhds]]
  exact hJ.2







private theorem IsJacobiAlong.eqOn {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {K : Set ℝ} (hKo : IsOpen K) (hKc : IsPreconnected K) (hKI : K ⊆ I) {J₁ J₂ : ℝ → E}
    (h₁ : S.IsJacobiAlong γ J₁ K) (h₂ : S.IsJacobiAlong γ J₂ K) {s : ℝ} (hs : s ∈ K)
    (hJ : J₁ s = J₂ s) (hP : S.covDA γ J₁ s = S.covDA γ J₂ s) : EqOn J₁ J₂ K :=
  fun _ hr => (SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn_two S hγ hKo hKc hKI h₁ h₂ hs hJ hP hr).1









end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable {M : LorentzMetricC2 E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- The actual velocity from the derivative of the reading in any atlas chart. -/
private theorem vel_eq_trD_deriv {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (hte : γ t ∈ e.source) :
    vel (E := E) γ t = trD e (chartAt E (γ t)) (γ t) (deriv (fun s => e (γ s)) t) := by
  rw [(hγ.hasDerivAt_chart S ht he hte).deriv]
  exact (trD_inv (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) hte (vel γ t)).symm







private theorem maxGeo_spec (p : X) (v : E) (t₀ : ℝ) :
    t₀ ∈ S.maxDom p v t₀ ∧ S.maxGeo p v t₀ t₀ = p ∧ vel (E := E) (S.maxGeo p v t₀) t₀ = v ∧
    S.IsMaximalSpacetimeGeodesic (S.maxGeo p v t₀) (S.maxDom p v t₀) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → J ⊆ S.maxDom p v t₀ ∧ EqOn γ' (S.maxGeo p v t₀) J :=
  (Classical.choose_spec (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))).2





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ : ℝ}











private theorem realizationProps_of {γ : ℝ → X} {I : Set ℝ} {a b t₀ L R : ℝ} {V : Set (E × E)}
    (hγ : S.IsSpacetimeGeodesic γ I)
    (hF : SG22Spec.FamilyProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀))
    (hVP : SG22Spec.VariationProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀)) :
    SG22Spec.RealizationProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀) := by
  obtain ⟨-, -, hJI, hVo, -, hz₀V, hslice, ⟨η, hη, hηJ, -⟩, hcent, -, -, -, -⟩ := hF
  intro J₀ hJ₀
  have ht₀J : t₀ ∈ Ioo L R := hηJ ⟨by linarith, by linarith⟩
  set zc := SG22Spec.jacPath S γ t₀ J₀ with hzc_def
  have hzcd : ∀ s, HasDerivAt zc (J₀ t₀, S.covDA γ J₀ t₀ - (S.met (γ t₀)).Γ
      (SG22Spec.z0 (E := E) γ t₀).1 (SG22Spec.z0 (E := E) γ t₀).2 (J₀ t₀)) s := fun s =>
    (((hasDerivAt_id s).smul_const (J₀ t₀)).const_add _).prodMk
      (((hasDerivAt_id s).smul_const _).const_add _) |>.congr_deriv (by simp)
  have hzcc : Continuous zc := continuous_iff_continuousAt.2 fun s => (hzcd s).continuousAt
  have hzc0 : zc 0 = SG22Spec.z0 γ t₀ := by simp [hzc_def, SG22Spec.jacPath]
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, zc s ∈ V := by
    have hN : zc ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
      hzcc.continuousAt.preimage_mem_nhds (hVo.mem_nhds (by rw [hzc0]; exact hz₀V))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨δ, hδ, fun s hs => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hs
  have hzcC : ContDiffOn ℝ 1 zc (Ioo (-δ) δ) := by
    have : ContDiff ℝ 1 zc :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk
        (contDiff_const.add (contDiff_id.smul contDiff_const))
    exact this.contDiffOn
  obtain ⟨hgeo, hcentF, -, hjac, hv0, hc0, -⟩ := hVP zc δ hδ hδV hzcC hzc0
  rw [(hzcd 0).deriv] at hv0 hc0
  simp only [sub_add_cancel] at hc0
  have hJ₀J : S.IsJacobiAlong γ J₀ (Ioo L R) := fun t ht => hJ₀ t (hJI ht)
  have heq := SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn_two S hγ isOpen_Ioo isPreconnected_Ioo hJI hjac hJ₀J ht₀J hv0 hc0
  exact ⟨δ, hδ, hδV, hgeo, fun s hs => (hslice (zc s) (hδV s hs)).2.2.1, hcentF, hjac,
    fun t ht => heq ht⟩



/-- **SG-22 main theorem**: the common family on any compact segment with whole-`J` Jacobi
realization and actual endpoint derivatives, for every actual `C²` space-time. -/
private theorem compact_segment (S : LorentzSpacetimeC2 E X) : SG22Spec.CompactSegment S := by
  intro γ I a b t₀ hγ hab habI ht₀
  obtain ⟨L, R, V, -, hloc, -, hF⟩ := exists_compact (S := S) hγ hab habI ht₀
  have hVP := variationProps_of hloc hF
  exact ⟨L, R, V, S.famC (chartAt E (γ t₀)) t₀, hF, hVP, realizationProps_of hγ hF hVP,
    endpointProps_of hγ (habI ht₀) hab hF hVP⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

variable (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ}







private theorem base_mem_U : surfRead (E := E) σ u₀ u₀ ∈ (S.met (σ u₀)).U := S.met_mem_U (σ u₀)





























private theorem normalGeo_spec :
    (0 : ℝ) ∈ normalDom S σ ℓ u₀ ∧ normalGeo S σ ℓ u₀ 0 = σ u₀ ∧
      vel (E := E) (normalGeo S σ ℓ u₀) 0 = ℓ u₀ ∧
      S.IsMaximalSpacetimeGeodesic (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) :=
  let hm := S.maxGeo_spec (σ u₀) (ℓ u₀) 0
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩













































end SG32Spec

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG33Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

variable (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ}









/-- The actual variation field only depends on the germ of the family at `s = 0`. -/
private theorem varField_congr {F G : ℝ → ℝ → X} {t : ℝ} (h : ∀ᶠ s in 𝓝 (0 : ℝ), F s t = G s t) :
    varField (E := E) F t = varField G t := by
  have h0 : F 0 t = G 0 t := h.self_of_nhds
  show deriv (fun s => chartAt E (F 0 t) (F s t)) 0 = deriv (fun s => chartAt E (G 0 t) (G s t)) 0
  rw [h0]
  exact Filter.EventuallyEq.deriv_eq (h.mono fun s hs => by simp only [hs])

/-- A slice with the G3 data is the slice of `normalVar`. -/
private theorem slice_eq_normalVar {w : Fin d → ℝ} {L R s : ℝ} {F : ℝ → X} (h0 : (0 : ℝ) ∈ Ioo L R)
    (hsrc : σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source) (hg : S.IsSpacetimeGeodesic F (Ioo L R))
    (hF0 : F 0 = σ (u₀ + s • w))
    (hd : deriv (fun t => chartAt E (σ u₀) (F t)) 0 = ℓ (u₀ + s • w)) :
    Ioo L R ⊆ normalVarDom S σ ℓ u₀ w s ∧ EqOn F (normalVar S σ ℓ u₀ w s) (Ioo L R) := by
  have hsrc' : F 0 ∈ (chartAt E (σ u₀)).source := by rw [hF0]; exact hsrc
  have hv : vel (E := E) F 0 = normalVel σ ℓ u₀ w s := by
    rw [S.vel_eq_trD_deriv hg h0 (chart_mem_atlas E (σ u₀)) hsrc', hd, hF0]
    rfl
  exact (S.maxGeo_spec (σ (u₀ + s • w)) (normalVel σ ℓ u₀ w s) 0).2.2.2.2 F (Ioo L R) hg h0 hF0 hv









/-- **G7.** -/
private theorem __p2m_sourceProof_4aa538e90dce67de : NormalVarRegular S := by
  intro d σ ℓ u₀ h T hT hsub w
  obtain ⟨h0, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  obtain ⟨L, R, V, C, hFam, hVar, -, -⟩ := S.compact_segment (normalGeo S σ ℓ u₀)
    (normalDom S σ ℓ u₀) 0 T 0 hγ hT hsub (left_mem_Icc.2 hT)
  obtain ⟨hL, hR, hLR, hVo, -, hz0V, hzV, -⟩ := hFam
  have h0R : (0 : ℝ) < R := lt_of_le_of_lt hT hR
  have h0LR : (0 : ℝ) ∈ Ioo L R := ⟨hL, h0R⟩
  let zc : ℝ → E × E := fun s => (surfRead σ u₀ (u₀ + s • w), ℓ (u₀ + s • w))
  have hz0 : SG22Spec.z0 (normalGeo S σ ℓ u₀) 0 = zc 0 := by
    show (chartAt E (normalGeo S σ ℓ u₀ 0) (normalGeo S σ ℓ u₀ 0),
      vel (E := E) (normalGeo S σ ℓ u₀) 0) = _
    rw [hv0, hγ0]
    simp [zc, surfRead]
  have hφd := diff_surfRead S h
  have hℓd := diff_ell S h
  have hderiv : HasDerivAt zc (fderiv ℝ (surfRead σ u₀) u₀ w, fderiv ℝ ℓ u₀ w) 0 :=
    (hasDerivAt_line hφd w).prodMk (hasDerivAt_line hℓd w)
  have hφ1 : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ 1 (surfRead (E := E) σ u₀) u :=
    (h.2.1.of_le (by norm_num)).eventually (by simp)
  have hℓ1 : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ 1 ℓ u := h.2.2.1.eventually (by simp)
  have hzVev : ∀ᶠ s in 𝓝 (0 : ℝ), zc s ∈ V :=
    hderiv.continuousAt.preimage_mem_nhds (hVo.mem_nhds (hz0 ▸ hz0V))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_line hφ1 w).and ((eventually_line hℓ1 w).and
      ((eventually_line h.1 w).and (hzVev.and (eventually_line h.2.2.2.2.1 w)))))
  have hIoo : ∀ s ∈ Ioo (-δ) δ, ContDiffAt ℝ 1 (surfRead (E := E) σ u₀) (u₀ + s • w) ∧
      ContDiffAt ℝ 1 ℓ (u₀ + s • w) ∧ σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source ∧ zc s ∈ V ∧
      ((S.met (σ u₀)).g (surfRead σ u₀ (u₀ + s • w)) (ℓ (u₀ + s • w)) (ℓ (u₀ + s • w)) = 0 ∧
        ∀ v : Fin d → ℝ, (S.met (σ u₀)).g (surfRead σ u₀ (u₀ + s • w)) (ℓ (u₀ + s • w))
          (fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + s • w) v) = 0) :=
    fun s hs => hball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨hs.1, hs.2⟩)
  have hline : ∀ s : ℝ, ContDiffAt ℝ 1 (fun r : ℝ => u₀ + r • w) s := fun s =>
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hcd : ContDiffOn ℝ 1 zc (Ioo (-δ) δ) := fun s hs => by
    have h1 : ContDiffAt ℝ 1 (surfRead (E := E) σ u₀ ∘ fun r : ℝ => u₀ + r • w) s :=
      ContDiffAt.comp (g := surfRead (E := E) σ u₀) s (hIoo s hs).1 (hline s)
    have h2 : ContDiffAt ℝ 1 (ℓ ∘ fun r : ℝ => u₀ + r • w) s :=
      ContDiffAt.comp (g := ℓ) s (hIoo s hs).2.1 (hline s)
    exact (h1.prodMk h2).contDiffWithinAt
  obtain ⟨hgeo, -, hC1, hJac, hvar0, hcov0, -⟩ :=
    hVar zc δ hδ (fun s hs => (hIoo s hs).2.2.2.1) hcd hz0.symm
  have hdz : deriv zc 0 = (fderiv ℝ (surfRead σ u₀) u₀ w, fderiv ℝ ℓ u₀ w) := hderiv.deriv
  -- the slices of the compact-segment family are the slices of `normalVar`
  have hslice : ∀ s ∈ Ioo (-δ) δ, C (zc s) 0 = σ (u₀ + s • w) ∧
      deriv (fun t => chartAt E (σ u₀) (C (zc s) t)) 0 = ℓ (u₀ + s • w) := by
    intro s hs
    obtain ⟨-, hC0, hph, -⟩ := hzV (zc s) (hIoo s hs).2.2.2.1
    have hsrc := (hIoo s hs).2.2.1
    have hF0 : C (zc s) 0 = σ (u₀ + s • w) := by
      rw [hC0, hγ0]
      exact (chartAt E (σ u₀)).left_inv hsrc
    refine ⟨hF0, ?_⟩
    have := congrArg Prod.snd hph
    simp only [phaseRead, hγ0] at this
    exact this
  have hid : ∀ s ∈ Ioo (-δ) δ, Ioo L R ⊆ normalVarDom S σ ℓ u₀ w s ∧
      EqOn (C (zc s)) (normalVar S σ ℓ u₀ w s) (Ioo L R) := fun s hs =>
    slice_eq_normalVar S h0LR (hIoo s hs).2.2.1 (hgeo s hs) (hslice s hs).1 (hslice s hs).2
  have hnhd0 : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ
  have hvf : ∀ t ∈ Ioo L R,
      varField (E := E) (fun s => C (zc s)) t = varField (normalVar S σ ℓ u₀ w) t := fun t ht =>
    varField_congr (F := fun s => C (zc s)) (G := normalVar S σ ℓ u₀ w)
      (Filter.mem_of_superset hnhd0 fun s hs => (hid s hs).2 ht)
  have hvfev : ∀ t ∈ Ioo L R, varField (E := E) (fun s => C (zc s)) =ᶠ[𝓝 t]
      varField (normalVar S σ ℓ u₀ w) := fun t ht =>
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun τ hτ => hvf τ hτ
  have hJac' : S.IsJacobiAlong (normalGeo S σ ℓ u₀) (varField (normalVar S σ ℓ u₀ w)) (Ioo L R) :=
    fun t ht => JacobiAt.congr S (hvfev t ht) (hJac t ht)
  have hvar0' : varField (E := E) (normalVar S σ ℓ u₀ w) 0 = surfTan σ u₀ w := by
    rw [← hvf 0 h0LR, hvar0, hdz]; rfl
  have hcov0' : S.covDA (normalGeo S σ ℓ u₀) (varField (normalVar S σ ℓ u₀ w)) 0 =
      nullWeingarten S σ ℓ u₀ w := by
    rw [← covDA_congr S (γ := normalGeo S σ ℓ u₀) (hvfev 0 h0LR), hcov0, hdz, hz0]
    simp only [zc, zero_smul, add_zero, hγ0]
    rw [(S.met (σ u₀)).Γ_symm (base_mem_U S)]
    rfl
  have huniq : ∀ J : ℝ → E, S.IsJacobiAlong (normalGeo S σ ℓ u₀) J (normalDom S σ ℓ u₀) →
      J 0 = surfTan σ u₀ w → S.covDA (normalGeo S σ ℓ u₀) J 0 = nullWeingarten S σ ℓ u₀ w →
      EqOn J (varField (normalVar S σ ℓ u₀ w)) (Ioo L R) := fun J hJ hJ0 hDJ0 =>
    IsJacobiAlong.eqOn S hγ isOpen_Ioo isPreconnected_Ioo hLR
      (fun t ht => hJ t (hLR ht)) hJac' h0LR (by rw [hJ0, hvar0']) (by rw [hDJ0, hcov0'])
  -- joint `C¹` in every atlas chart, transferred from the frozen `VariationProps` clause
  have hC1' : ∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X →
      ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo L R, normalVar S σ ℓ u₀ w s t ∈ e.source →
        ContDiffAt ℝ 1 (fun q : ℝ × ℝ => phaseRead e (normalVar S σ ℓ u₀ w) q.1 q.2) (s, t) := by
    intro e he s hs t ht hst
    have hst' : C (zc s) t ∈ e.source := by rw [(hid s hs).2 ht]; exact hst
    refine (hC1 e he s hs t ht hst').congr_of_eventuallyEq ?_
    have hbox : Ioo (-δ) δ ×ˢ Ioo L R ∈ 𝓝 (s, t) :=
      prod_mem_nhds (isOpen_Ioo.mem_nhds hs) (isOpen_Ioo.mem_nhds ht)
    filter_upwards [hbox] with q hq
    have hEq := (hid q.1 hq.1).2
    refine Prod.ext ?_ ?_
    · show e (normalVar S σ ℓ u₀ w q.1 q.2) = e (C (zc q.1) q.2)
      rw [hEq hq.2]
    · show deriv (fun τ => e (normalVar S σ ℓ u₀ w q.1 τ)) q.2 =
        deriv (fun τ => e (C (zc q.1) τ)) q.2
      exact Filter.EventuallyEq.deriv_eq
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hq.2) fun τ hτ => congrArg (⇑e) (hEq hτ).symm)
  -- each slice: maximal, initial data, null on its whole maximal domain
  have hslices : ∀ s ∈ Ioo (-δ) δ,
      Ioo L R ⊆ normalVarDom S σ ℓ u₀ w s ∧
      S.IsMaximalSpacetimeGeodesic (normalVar S σ ℓ u₀ w s) (normalVarDom S σ ℓ u₀ w s) ∧
      normalVar S σ ℓ u₀ w s 0 = σ (u₀ + s • w) ∧
      σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source ∧
      deriv (fun t => chartAt E (σ u₀) (normalVar S σ ℓ u₀ w s t)) 0 = ℓ (u₀ + s • w) ∧
      ∀ t ∈ normalVarDom S σ ℓ u₀ w s,
        S.gA (normalVar S σ ℓ u₀ w s) (vel (normalVar S σ ℓ u₀ w s))
          (vel (normalVar S σ ℓ u₀ w s)) t = 0 := by
    intro s hs
    have hspec : (0 : ℝ) ∈ normalVarDom S σ ℓ u₀ w s ∧
        normalVar S σ ℓ u₀ w s 0 = σ (u₀ + s • w) ∧
        S.IsMaximalSpacetimeGeodesic (normalVar S σ ℓ u₀ w s) (normalVarDom S σ ℓ u₀ w s) := by
      obtain ⟨a, b, -, c, -⟩ := S.maxGeo_spec (σ (u₀ + s • w)) (normalVel σ ℓ u₀ w s) 0
      exact ⟨a, b, c⟩
    have hsrc := (hIoo s hs).2.2.1
    have hEq := (hid s hs).2
    have hder : deriv (fun t => chartAt E (σ u₀) (normalVar S σ ℓ u₀ w s t)) 0 =
        ℓ (u₀ + s • w) := by
      rw [← (hslice s hs).2]
      exact Filter.EventuallyEq.deriv_eq
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds h0LR) fun τ hτ =>
          congrArg (⇑(chartAt E (σ u₀))) (hEq hτ).symm)
    refine ⟨(hid s hs).1, hspec.2.2, hspec.2.1, hsrc, hder, fun t ht => ?_⟩
    have hsrc0 : normalVar S σ ℓ u₀ w s 0 ∈ (chartAt E (σ u₀)).source := by
      rw [hspec.2.1]; exact hsrc
    rw [hspec.2.2.1.gA_vel_const S ht hspec.1,
      S.gA_vel_chart (hspec.2.2.1.curveDiffAt S hspec.1) (chart_mem_atlas E (σ u₀)) hsrc0, hder,
      hspec.2.1]
    exact (hIoo s hs).2.2.2.2.1
  exact ⟨L, R, δ, hR, hL, h0R, hLR, hδ, hslices, hC1', hJac', hvar0', hcov0', huniq⟩











end SG33Spec

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.SG33Spec.__p2m_sourceProof_4aa538e90dce67de) := @SingularityLab.Geometry.SG33Spec.__p2m_sourceProof_4aa538e90dce67de
