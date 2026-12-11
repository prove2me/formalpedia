-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.c2_twoSided_maximal_development
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:48:16.860119+00:00
-- url     : https://prove2.me/submissions/06a25c37-b97b-4680-95ea-505028790b94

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
import Definitions.hex_d0.hex_21.Def_SingularityLab_C2Context_Geometry_C2HPComplete
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.hex_e3.hex_e4.Def_SingularityLab_C2Context_Geometry_C2HPGlobalBridge
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_0d.hex_18.Def_SingularityLab_C2Context_Geometry_C2Q3Spec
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
import Definitions.hex_6f.hex_83.Def_SingularityLab_C2ProofContext_Geometry_C2BoundaryLocalNull
import Definitions.hex_37.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.hex_57.hex_0d.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCoreHelpers
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_c9.hex_82.Def_SingularityLab_C2ProofContext_Geometry_C2CausalHorizonBase
import Definitions.hex_4a.hex_1b.Def_SingularityLab_C2ProofContext_Geometry_C2CausalLengthBase
import Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_7a.hex_9f.Def_SingularityLab_C2ProofContext_Geometry_C2CausalSets
import Definitions.hex_d0.hex_b3.Def_SingularityLab_C2ProofContext_Geometry_C2CompactChartBall
import Definitions.hex_24.hex_d6.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNullDevelopment
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_bb.hex_71.Def_SingularityLab_C2ProofContext_Geometry_C2CornerTimelike
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_e5.hex_28.Def_SingularityLab_C2ProofContext_Geometry_C2FiniteCausalCover
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_7f.hex_e6.Def_SingularityLab_C2ProofContext_Geometry_C2FutureGeodesicChain
import Definitions.hex_8c.hex_0c.Def_SingularityLab_C2ProofContext_Geometry_C2GSegReverse
import Definitions.hex_7f.hex_e5.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.hex_90.hex_87.Def_SingularityLab_C2ProofContext_Geometry_C2LengthInside
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_4c.hex_0c.Def_SingularityLab_C2ProofContext_Geometry_C2PastCausalRay
import Definitions.hex_76.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2PastChainDevelopment
import Definitions.hex_c3.hex_2b.Def_SingularityLab_C2ProofContext_Geometry_C2PastGeodesicChain
import Definitions.hex_ec.hex_21.Def_SingularityLab_C2ProofContext_Geometry_C2PastRayAppend
import Definitions.hex_37.hex_d5.Def_SingularityLab_C2ProofContext_Geometry_C2Q3Spec
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_4e.hex_b9.Def_SingularityLab_C2ProofContext_Geometry_C2RadialGSeg
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_f6.hex_42.Def_SingularityLab_C2ProofContext_Geometry_C2TimeReverse
import Definitions.hex_0e.hex_c0.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartBall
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
import Definitions.hex_52.hex_d0.Def_SingularityLab_C2ProofContext_Geometry_SG32Spec
import Definitions.hex_4e.hex_63.Def_SingularityLab_C2ProofContext_Geometry_SG33Spec
import Definitions.hex_da.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG34Spec
import Definitions.hex_de.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG35Spec
import Definitions.hex_5c.hex_a2.Def_SingularityLab_C2ProofContext_Geometry_SG36Spec
import Definitions.hex_a1.hex_07.Def_SingularityLab_C2ProofContext_Geometry_SG38Spec
import Definitions.hex_02.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG39Spec
import Definitions.hex_01.hex_4d.Def_SingularityLab_C2ProofContext_Geometry_SG40Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_fc.hex_07.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2FutureChain_exists_maximal_development
import Theorems.hex_4a.hex_fc.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2PastChain_bound
import Theorems.hex_1b.hex_ca.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2PastChain_develop_of_alignment
import Theorems.hex_40.hex_28.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_ccPiece_of_initial
import Theorems.hex_d7.hex_44.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2_corner_TL
import Theorems.hex_cc.hex_c7.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2_no_longer_mixed_vertices
import Theorems.hex_0f.hex_12.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2_not_TL_of_nearMax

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
namespace SingularityLab.Geometry.SG36Spec
end SingularityLab.Geometry.SG36Spec
namespace SingularityLab.Geometry.SG37Spec
end SingularityLab.Geometry.SG37Spec
namespace SingularityLab.Geometry.SG38Spec
end SingularityLab.Geometry.SG38Spec
namespace SingularityLab.Geometry.SG39Spec
end SingularityLab.Geometry.SG39Spec
namespace SingularityLab.Geometry.SG40Spec
end SingularityLab.Geometry.SG40Spec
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2AllCausalGeodesicsConjugate
end SingularityLab.Geometry.LorentzSpacetimeC2.C2AllCausalGeodesicsConjugate
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CLIn
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CLIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CausalCover
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CausalCover
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CausalDisconnectionWitness
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CausalDisconnectionWitness
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2ConeAt
end SingularityLab.Geometry.LorentzSpacetimeC2.C2ConeAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2FutureChain
end SingularityLab.Geometry.LorentzSpacetimeC2.C2FutureChain
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2GSeg
end SingularityLab.Geometry.LorentzSpacetimeC2.C2GSeg
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalBridge
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalBridge
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCoreComplete
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCoreComplete
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextTimelike
end SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextTimelike
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NoPastEnd
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NoPastEnd
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PastCausalRay
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PastCausalRay
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PastChain
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PastChain
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PastTimelikeRay
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PastTimelikeRay
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TL
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TL
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TLs
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TLs
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
end SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CausalCover.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CausalCover.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CausalDisconnectionWitness.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CausalDisconnectionWitness.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2FutureChain.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2FutureChain.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2GSeg.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2GSeg.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PastChain.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PastChain.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace SG27Cone

variable {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) {T : E} (hT : b T T < 0)
include hb hT











end SG27Cone

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}

































end LorentzSpacetimeC2



private theorem contDiffAt_chart_of_pref {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source) :
    ContDiffAt ℝ 1 (fun s => e (σ s)) t := by
  set c := chartAt E (σ t)
  have hτ : ContDiffAt ℝ 1 (transition c e) (c (σ t)) :=
    (transition_contDiffAt (chart_mem_atlas E (σ t)) he
      (mem_transition_source (mem_chart_source E (σ t)) ht)).of_le (by norm_num)
  exact (hτ.comp t h).congr_of_eventuallyEq (chart_curve_eventuallyEq hc (mem_chart_source E _))



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem continuousAt_deriv_of_c1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ} (h : ContDiffAt ℝ 1 f x) : ContinuousAt (deriv f) x := by
  obtain ⟨u, hu, hf⟩ := h.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.1 hu
  exact ((hf.mono hvu).continuousOn_deriv_of_isOpen hv le_rfl).continuousAt (hv.mem_nhds hxv)

private theorem aeEq_uIoc_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : EqOn f g (Ioo a b)) : f =ᵐ[volume.restrict (uIoc a b)] g := by
  rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall h)

namespace LorentzSpacetimeC2



variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}

private theorem continuousAt_chartSpeedC2 {η : ℝ → E} {t : ℝ} (hη : ContDiffAt ℝ 1 η t)
    (ht : η t ∈ e.target) : ContinuousAt (S.chartSpeedC2 e he η) t := by
  have hU : η t ∈ (S.metric e he).U := by rw [S.domain]; exact ht
  have hg : ContinuousAt (fun s => (S.metric e he).g (η s)) t :=
    ContinuousAt.comp (g := (S.metric e he).g) (f := η)
      ((S.metric e he).contDiffAt_g hU).continuousAt hη.continuousAt
  have hd := continuousAt_deriv_of_c1 hη
  exact ((hg.clm_apply hd).clm_apply hd).neg.sqrt























end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace PWC2

variable {Y : Type*} {Q Q' : (ℝ → Y) → ℝ → ℝ → Prop} {c : ℝ → Y} {a b : ℝ}

private theorem lt (hQ : ∀ σ a b, Q σ a b → a < b) (h : PWC2 Q c a b) : a < b := by
  induction h with
  | piece σ hσ _ => exact hQ _ _ _ hσ
  | trans _ _ h₁ h₂ => exact h₁.trans h₂



end PWC2

namespace PWC2





end PWC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

















private theorem c1_eventually {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source) :
    ∀ᶠ s in 𝓝 t, σ s ∈ e.source ∧ ContinuousAt σ s ∧ ContDiffAt ℝ 1 (fun r => e (σ r)) s := by
  have hce := contDiffAt_chart_of_pref hc h he ht
  have hev := eventually_mem_source hc ht
  have hcd : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 (fun s => e (σ s)) s := hce.eventually (by simp)
  filter_upwards [hev.eventually_nhds, hcd] with s hs hcs
  refine ⟨hs.self_of_nhds, ?_, hcs⟩
  have h1 : ContinuousAt (fun s => e.symm (e (σ s))) s :=
    (e.continuousAt_symm (e.map_source hs.self_of_nhds)).comp (f := fun s => e (σ s))
      hcs.continuousAt
  exact h1.congr (hs.mono fun u hu => e.left_inv hu)



private theorem speed_eventuallyEq {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source) :
    (fun s => Real.sqrt (-(S.gA σ (vel σ) (vel σ) s))) =ᶠ[𝓝 t]
      S.chartSpeedC2 e he (fun s => e (σ s)) := by
  filter_upwards [c1_eventually hc h he ht] with s hs
  simp only [chartSpeedC2]
  rw [S.gA_vel_chart (curveDiffAt_of_c1 he hs.1 hs.2.1 hs.2.2) he hs.1]

private theorem continuousAt_speed {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t) :
    ContinuousAt (fun s => Real.sqrt (-(S.gA σ (vel σ) (vel σ) s))) t := by
  have he := chart_mem_atlas E (σ t)
  have ht := mem_chart_source E (σ t)
  have := continuousAt_chartSpeedC2 (S := S) (he := he)
    (contDiffAt_chart_of_pref hc h he ht) ((chartAt E (σ t)).map_source ht)
  exact this.congr (speed_eventuallyEq hc h he ht).symm

private theorem CCPiece.continuousOn_speed {σ : ℝ → X} {a b : ℝ} (h : S.CCPiece σ a b) :
    ContinuousOn (fun s => Real.sqrt (-(S.gA σ (vel σ) (vel σ) s))) (Icc a b) :=
  fun t ht => (continuousAt_speed (h.2 t ht).1 (h.2 t ht).2.1).continuousWithinAt

private theorem speed_congr {c σ : ℝ → X} {t : ℝ} (h : c =ᶠ[𝓝 t] σ) :
    Real.sqrt (-(S.gA c (vel c) (vel c) t)) = Real.sqrt (-(S.gA σ (vel σ) (vel σ) t)) := by
  simp only [gA, vel_congr (E := E) h, h.self_of_nhds]

private theorem speed_eqOn {c σ : ℝ → X} {a b : ℝ} (heq : EqOn c σ (Icc a b)) :
    EqOn (fun t => Real.sqrt (-(S.gA c (vel c) (vel c) t)))
      (fun t => Real.sqrt (-(S.gA σ (vel σ) (vel σ) t))) (Ioo a b) := fun _ ht =>
  speed_congr (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
    fun _ hu => heq (Ioo_subset_Icc_self hu))

private theorem pw_integrable {c : ℝ → X} {a b : ℝ} (h : S.IsPWFutureCausalC2 c a b) :
    IntervalIntegrable (fun t => Real.sqrt (-(S.gA c (vel c) (vel c) t))) volume a b := by
  unfold IsPWFutureCausalC2 at h
  induction h with
  | @piece a b σ hσ heq =>
    have hσ' : S.CCPiece σ a b := hσ
    have hi : IntervalIntegrable (fun t => Real.sqrt (-(S.gA σ (vel σ) (vel σ) t))) volume a b :=
      (CCPiece.continuousOn_speed hσ').intervalIntegrable_of_Icc hσ'.1.le
    rw [intervalIntegrable_iff] at hi ⊢
    exact hi.congr (aeEq_uIoc_of_eqOn_Ioo hσ'.1.le (speed_eqOn heq).symm)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂



















variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E} {ρ κ r : ℝ}
  {Φ : E → E → E}







end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}



/-- Actual geodesic regularity supplies the actual C¹ causal piece; every causal datum here
is a proved pointwise property of the displayed geodesic, not a supplied curve-class field. -/
private theorem c2_ccPiece_geodesic {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ I) (hC : ∀ t ∈ Icc a b, S.C2ConeAt (γ t) (vel γ t)) :
    S.CCPiece γ a b := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  exact hγ.ccPiece_of_initial (hsub ha) (hC a ha).1 (hC a ha).2.1 (hC a ha).2.2 hab hsub











end LorentzSpacetimeC2











end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}



/-- The exact integral can be split at every closed-interval point, even at endpoints. -/
private theorem properTimeC2_split {c : ℝ → X} {a b s : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (hs : s ∈ Icc a b) :
    S.properTimeC2 c a b = S.properTimeC2 c a s + S.properTimeC2 c s b := by
  have hint := pw_integrable hc
  unfold properTimeC2
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact hint.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le (hc.lt (fun _ _ _ h => h.1)).le]
      exact Icc_subset_Icc le_rfl hs.2)
  · exact hint.mono_set (by
      rw [uIcc_of_le hs.2, uIcc_of_le (hc.lt (fun _ _ _ h => h.1)).le]
      exact Icc_subset_Icc hs.1 le_rfl)
















end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}











/-- Separate labels for the SAME physical junction can be identified explicitly. -/
private theorem c2_corner_TL' {u w w' v : X} {ℓ₁ ℓ₂ : ℝ}
    (σ₁ : C2GSeg S u w ℓ₁) (σ₂ : C2GSeg S w' v ℓ₂) (hw : w = w')
    (hnot : ∀ k : ℝ, 0 < k → vel (E := E) σ₂.γ 0 ≠ k • vel σ₁.γ 1) :
    S.C2TL u v (ℓ₁ + ℓ₂) := by
  subst w'
  exact c2_corner_TL σ₁ σ₂ hnot

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}
variable {C : ℕ → Set X}
  (hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n)
  {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ}
  (hc : ∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n))
  (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
  (hcC : ∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n)
  (hmax : ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
    ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1))
  {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
  {m : ℕ → ℝ} (hm : ∀ n, m n ∈ Icc (a n) (b n)) {x : X}

include hC hc hca hcb hcC hmax h𝒰 hm



/-- Arbitrary past vertex pairs, with their original future order retained. -/
private theorem C2PastChain.not_TL_vertices (ch : C2PastChain S 𝒰 c a m x)
    (k j : ℕ) (hkj : k ≤ j) :
    ¬ S.C2TL (ch.y j) (ch.y k) (∑ l ∈ Finset.Ico k j, ch.ℓ l) := by
  obtain ⟨hT, hlen⟩ := ch.bound (Filter.Eventually.of_forall hc)
    (fun n => (hm n).2) k j hkj
  exact c2_not_TL_of_nearMax hC hc hca hcb hcC hmax 𝒰 h𝒰
    (hT.mono (fun n hn => ⟨hn.1, hn.2.1, hn.2.2.trans (hm n).2⟩))
    (ch.lim j) (ch.lim k) hlen



end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}
variable {C : ℕ → Set X}
  (hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n)
  {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ}
  (hc : ∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n))
  (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
  (hcC : ∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n)
  (hmax : ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
    ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1))
  {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
  {m : ℕ → ℝ} (hm : ∀ n, m n ∈ Icc (a n) (b n)) {x : X}

include hC hc hca hcb hcC hmax h𝒰 hm



/-- Past segments are kept in their ORIGINAL future orientation. The later
segment starts at the physical endpoint of the preceding earlier segment. -/
private theorem C2PastChain.positive_alignment (ch : C2PastChain S 𝒰 c a m x) (j : ℕ) :
    ∃ k : ℝ, 0 < k ∧ vel (E := E) (ch.seg j).γ 0 =
      k • vel (ch.seg (j + 1)).γ 1 := by
  by_contra hno
  push Not at hno
  have hcorner := c2_corner_TL (ch.seg (j + 1)) (ch.seg j) (fun k hk => hno k hk)
  apply C2PastChain.not_TL_vertices hC hc hca hcb hcC hmax h𝒰 hm ch j (j + 2) (by omega)
  rw [show j + 2 = j + 1 + 1 by ring,
    Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top le_rfl,
    Finset.Ico_self, Finset.sum_empty, zero_add]
  simpa only [add_comm] using hcorner

/-- The actual incoming and outgoing first segments have a positive affine
alignment at the SAME physical compact-hit limit point. -/
private theorem c2_anchor_positive_alignment
    (chP : C2PastChain S 𝒰 c a m x) (chF : C2FutureChain S 𝒰 c m b x) :
    ∃ k : ℝ, 0 < k ∧ vel (E := E) (chF.seg 0).γ 0 =
      k • vel (chP.seg 0).γ 1 := by
  by_contra hno
  push Not at hno
  have hcorner := c2_corner_TL' (chP.seg 0) (chF.seg 0)
    (chP.y0.trans chF.y0.symm) (fun k hk => hno k hk)
  apply c2_no_longer_mixed_vertices hC hc hca hcb hcC hmax h𝒰 hm chP chF 1 1
  simpa using hcorner

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG40Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}











/-- Public actual near-maximal consumer derives every adjacent alignment;
only the actual physical anchor's positive factor remains to be obtained from
the already-proved mixed first-vertex theorem in the two-sided consumer. -/
private theorem C2PastChain.toGeodesic {C : ℕ → Set X}
    (hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n)
    {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ}
    (hc : ∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n))
    (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
    (hcC : ∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n)
    (hmax : ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
      ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1))
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {m : ℕ → ℝ} (hm : ∀ n, m n ∈ Icc (a n) (b n)) {x : X}
    (ch : C2PastChain S 𝒰 c a m x)
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    (h0 : (0 : ℝ) ∈ D) (hG0 : G 0 = x) {k : ℝ} (hk : 0 < k)
    (hvel : vel (E := E) G 0 = k • vel (ch.seg 0).γ 1) :
    ∃ s : ℕ → ℝ, s 0 = 0 ∧ StrictMono s ∧
      (∀ j, -s j ∈ D ∧ G (-s j) = ch.y j) ∧
      (∀ τ ∈ D, ∃ j, -s j < τ) ∧
      ∀ j, S.properTimeC2 G (-s j) 0 = ∑ l ∈ Finset.range j, ch.ℓ l := by
  exact ch.develop_of_alignment
    (C2PastChain.positive_alignment hC hc hca hcb hcC hmax h𝒰 hm ch)
    hG h0 hG0 hk hvel

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- The actual two chains have ONE maximal affine development, with exact lengths
on both sides. Every alignment premise is discharged from the actual near-maximal
family. The original maximal domain is retained throughout. -/
private theorem __p2m_sourceProof_688a3eb4c19192df {C : ℕ → Set X}
    (hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n)
    {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ}
    (hc : ∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n))
    (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
    (hcC : ∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n)
    (hmax : ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
      ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1))
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {m : ℕ → ℝ} (hm : ∀ n, m n ∈ Icc (a n) (b n)) {x : X}
    (chP : C2PastChain S 𝒰 c a m x) (chF : C2FutureChain S 𝒰 c m b x) :
    ∃ (G : ℝ → X) (D : Set ℝ) (sP sF : ℕ → ℝ),
      S.IsMaximalSpacetimeGeodesic G D ∧ (0 : ℝ) ∈ D ∧ G 0 = x ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel G t)) ∧
      sP 0 = 0 ∧ sF 0 = 0 ∧ StrictAnti sP ∧ StrictMono sF ∧
      (∀ i, sP i ∈ D ∧ G (sP i) = chP.y i) ∧
      (∀ j, sF j ∈ D ∧ G (sF j) = chF.y j) ∧
      (∀ τ ∈ D, ∃ i, sP i < τ) ∧ (∀ τ ∈ D, ∃ j, τ < sF j) ∧
      (∀ i, S.properTimeC2 G (sP i) 0 = ∑ l ∈ Finset.range i, chP.ℓ l) ∧
      (∀ j, S.properTimeC2 G 0 (sF j) = ∑ l ∈ Finset.range j, chF.ℓ l) ∧
      (∀ i j, S.properTimeC2 G (sP i) (sF j) =
        (∑ l ∈ Finset.range i, chP.ℓ l) + ∑ l ∈ Finset.range j, chF.ℓ l) ∧
      ∀ i j, ¬ S.C2TL (G (sP i)) (G (sF j)) (S.properTimeC2 G (sP i) (sF j)) := by
  obtain ⟨G, D, hG, h0, hGx, hGv, hCD, sF, hF0, hFm, hFj, hcof, hFlen⟩ :=
    C2FutureChain.exists_maximal_development hC hc hca hcb hcC hmax h𝒰 hm chF
  obtain ⟨k, hk, hkv⟩ := c2_anchor_positive_alignment
    hC hc hca hcb hcC hmax h𝒰 hm chP chF
  have hPv : vel (E := E) G 0 = k • vel (chP.seg 0).γ 1 := hGv.trans hkv
  obtain ⟨tP, hP0, hPm, hPj, hcoin, hPlen⟩ :=
    C2PastChain.toGeodesic hC hc hca hcb hcC hmax h𝒰 hm chP
      hG h0 hGx hk hPv
  let sP : ℕ → ℝ := fun i => -tP i
  have hP0' : sP 0 = 0 := by simp only [sP, hP0, neg_zero]
  have hPa : StrictAnti sP := by
    intro i j hij
    exact neg_lt_neg (hPm hij)
  have hPi : ∀ i, sP i ∈ D ∧ G (sP i) = chP.y i := hPj
  have hPlen' : ∀ i, S.properTimeC2 G (sP i) 0 =
      ∑ l ∈ Finset.range i, chP.ℓ l := hPlen
  have hPnonpos : ∀ i, sP i ≤ 0 := by
    intro i
    rw [← hP0']
    exact hPa.antitone (Nat.zero_le i)
  have hFnonneg : ∀ j, 0 ≤ sF j := by
    intro j
    rw [← hF0]
    exact hFm.monotone (Nat.zero_le j)
  have hmixlen : ∀ i j, S.properTimeC2 G (sP i) (sF j) =
      (∑ l ∈ Finset.range i, chP.ℓ l) + ∑ l ∈ Finset.range j, chF.ℓ l := by
    intro i j
    rcases lt_or_eq_of_le ((hPnonpos i).trans (hFnonneg j)) with hlt | heq
    · have hsub : Icc (sP i) (sF j) ⊆ D :=
        hG.1.2.1.Icc_subset (hPi i).1 (hFj j).1
      have hcG : S.IsPWFutureCausalC2 G (sP i) (sF j) :=
        PWC2.piece _ (c2_ccPiece_geodesic hG.1 hlt hsub
          (fun t ht => hCD t (hsub ht))) (fun _ _ => rfl)
      rw [properTimeC2_split hcG ⟨hPnonpos i, hFnonneg j⟩, hPlen', hFlen]
    · have hPi0 : sP i = 0 := by linarith [hPnonpos i, hFnonneg j]
      have hFj0 : sF j = 0 := by linarith [hPnonpos i, hFnonneg j]
      have hLP := hPlen' i
      have hLF := hFlen j
      rw [hPi0] at hLP
      rw [hFj0] at hLF
      simp only [properTimeC2, intervalIntegral.integral_same] at hLP hLF
      rw [hPi0, hFj0, ← hLP, ← hLF]
      simp only [properTimeC2, intervalIntegral.integral_same, zero_add]
  refine ⟨G, D, sP, sF, hG, h0, hGx, hCD, hP0', hF0, hPa, hFm,
    hPi, hFj, hcoin, hcof, hPlen', hFlen, hmixlen, ?_⟩
  intro i j hlong
  have hno := c2_no_longer_mixed_vertices hC hc hca hcb hcC hmax h𝒰 hm chP chF i j
  apply hno
  rw [← (hPi i).2, ← (hFj j).2]
  rw [← hmixlen i j]
  exact hlong



end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_688a3eb4c19192df) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_688a3eb4c19192df
