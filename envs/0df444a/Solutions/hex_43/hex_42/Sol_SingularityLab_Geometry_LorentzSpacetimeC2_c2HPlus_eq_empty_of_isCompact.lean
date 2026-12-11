-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.c2HPlus_eq_empty_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:48:33.151586+00:00
-- url     : https://prove2.me/submissions/f6cb8229-5f2c-497d-92e9-2edd8d8f5971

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
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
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
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_7f.hex_e5.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_4c.hex_0c.Def_SingularityLab_C2ProofContext_Geometry_C2PastCausalRay
import Definitions.hex_ec.hex_21.Def_SingularityLab_C2ProofContext_Geometry_C2PastRayAppend
import Definitions.hex_37.hex_d5.Def_SingularityLab_C2ProofContext_Geometry_C2Q3Spec
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_0e.hex_c0.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartBall
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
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
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_01.hex_9a.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2Caus_trans_chron
import Theorems.hex_2e.hex_62.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2Chron_eventually_left
import Theorems.hex_3c.hex_1f.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_CausIn_trans
import Theorems.hex_38.hex_93.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_TLPiece_comp_affine
import Theorems.hex_79.hex_41.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2_caus_caus_exists_midpoint
import Theorems.hex_40.hex_81.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_exists_c2PastInextTimelike
import Theorems.hex_1d.hex_ab.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_exists_c2_good_ray
import Theorems.hex_7f.hex_bf.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_localComparisonAt_exists
import Theorems.hex_41.hex_ce.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_mem_c2DPlusT_of_chron
import Theorems.hex_fc.hex_24.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_not_mem_closure_c2DPlusT
import Theorems.hex_f6.hex_99.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_pwc2_restrict
import Theorems.hex_63.hex_17.Thm_SingularityLab_Geometry_PWC2_joinIn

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
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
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
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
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
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2ConeAt
end SingularityLab.Geometry.LorentzSpacetimeC2.C2ConeAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2IsAchronal
end SingularityLab.Geometry.LorentzSpacetimeC2.C2IsAchronal
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2IsFutureTrapped
end SingularityLab.Geometry.LorentzSpacetimeC2.C2IsFutureTrapped
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextCausal
end SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextCausal
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextTimelike
end SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextTimelike
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NoPastEnd
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NoPastEnd
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PastCausalRay
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PastCausalRay
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PastTimelikeRay
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PastTimelikeRay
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
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk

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

private theorem mono (hQQ : ∀ σ a b, Q σ a b → Q' σ a b) (h : PWC2 Q c a b) : PWC2 Q' c a b := by
  induction h with
  | piece σ hσ heq => exact .piece σ (hQQ _ _ _ hσ) heq
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

end PWC2

namespace PWC2





end PWC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Generic continuity of a finite `PWC2` concatenation, assuming each piece is continuous. -/
private theorem pwc2_continuousOn {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ}
    (hQ : ∀ σ s t, Q σ s t → s < t)
    (hC : ∀ σ s t, Q σ s t → ContinuousOn σ (Icc s t))
    (h : PWC2 Q c a b) : ContinuousOn c (Icc a b) := by
  induction h with
  | piece σ hσ heq => exact (hC _ _ _ hσ).congr heq
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    have hab : a ≤ b := h₁.lt hQ |>.le
    have hbd : b ≤ d := h₂.lt hQ |>.le
    rw [← Icc_union_Icc_eq_Icc hab hbd]
    exact ih₁.union_of_isClosed ih₂ isClosed_Icc isClosed_Icc





/-- Continuity of one actual C² timelike piece. -/
private theorem TLPiece.continuousOn {σ : ℝ → X} {a b : ℝ} (h : S.TLPiece σ a b) :
    ContinuousOn σ (Icc a b) := fun t ht => (h.2 t ht).1.continuousWithinAt



/-- Restrict a finite piecewise actual C² causal curve to a strictly shorter closed segment. -/
private theorem IsPWFutureCausalC2.restrict {c : ℝ → X} {a b s t : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    S.IsPWFutureCausalC2 c s t := by
  unfold IsPWFutureCausalC2 at h ⊢
  exact pwc2_restrict (fun _ _ _ u v hσ huv hvt hwb =>
    ⟨hvt, fun r hr => hσ.2 r ⟨huv.trans hr.1, hr.2.trans hwb⟩⟩)
    h has hst htb

/-- A finite piecewise actual C² timelike curve is continuous on its full closed parameter segment. -/
private theorem IsPWFutureTimelikeC2.continuousOn {c : ℝ → X} {a b : ℝ}
    (h : S.IsPWFutureTimelikeC2 c a b) : ContinuousOn c (Icc a b) := by
  unfold IsPWFutureTimelikeC2 at h
  exact pwc2_continuousOn (fun _ _ _ hσ => hσ.1)
    (fun _ _ _ hσ => TLPiece.continuousOn hσ) h

/-- Restrict a finite piecewise actual C² timelike curve to a strictly shorter closed segment. -/
private theorem IsPWFutureTimelikeC2.restrict {c : ℝ → X} {a b s t : ℝ}
    (h : S.IsPWFutureTimelikeC2 c a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    S.IsPWFutureTimelikeC2 c s t := by
  unfold IsPWFutureTimelikeC2 at h ⊢
  exact pwc2_restrict (fun _ _ _ u v hσ huv hvt hwb =>
    ⟨hvt, fun r hr => hσ.2 r ⟨huv.trans hr.1, hr.2.trans hwb⟩⟩)
    h has hst htb





















private theorem TLPiece.cc {σ : ℝ → X} {a b : ℝ} (h : S.TLPiece σ a b) : S.CCPiece σ a b :=
  ⟨h.1, fun t ht => by
    obtain ⟨h1, h2, h3, h4⟩ := h.2 t ht
    refine ⟨h1, h2, fun h0 => ?_, h3.le, h4⟩
    simp [gA, h0] at h3⟩

private theorem pw_timelike_causal {c : ℝ → X} {a b : ℝ} (h : S.IsPWFutureTimelikeC2 c a b) :
    S.IsPWFutureCausalC2 c a b :=
  PWC2.mono (fun _ _ _ hσ => TLPiece.cc hσ) h











variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E} {ρ κ r : ℝ}
  {Φ : E → E → E}







end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

namespace PWC2



end PWC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}





/-- Two actual timelike connections inside one set compose inside that same set. -/
private theorem ChronIn.trans {R : Set X} {x y z : X}
    (h₁ : S.ChronIn R x y) (h₂ : S.ChronIn R y z) : S.ChronIn R x z := by
  obtain ⟨c, a, b, hc, hca, hcb, hcR⟩ := h₁
  obtain ⟨d, u, v, hd, hdu, hdv, hdR⟩ := h₂
  have hshift : ∀ σ a b m, S.TLPiece σ a b →
      S.TLPiece (fun t => σ (t + m)) (a - m) (b - m) := by
    intro σ a b m hσ
    simpa only [one_mul, div_one] using hσ.comp_affine (l := 1) (m := m) one_pos
  obtain ⟨q, hq, hq0, hq1, hqR⟩ := PWC2.joinIn (fun _ _ _ hσ => hσ.1) hshift
    hc hd (hcb.trans hdu.symm) hcR hdR
  exact ⟨q, a, b + (v - u), hq, hq0.trans hca, hq1.trans hdv, hqR⟩



/-- Global actual C² chronology is transitive. -/
private theorem C2Chron.trans {x y z : X} (h₁ : S.C2Chron x y) (h₂ : S.C2Chron y z) :
    S.C2Chron x z := ChronIn.trans h₁ h₂

/-- Global actual C² causal reachability is transitive, including its reflexive cases. -/
private theorem C2Caus.trans {x y z : X} (h₁ : S.C2Caus x y) (h₂ : S.C2Caus y z) :
    S.C2Caus x z := CausIn.trans h₁ h₂

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}















private theorem isOpen_c2ChronPast (y : X) : IsOpen {x | S.C2Chron x y} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact hx.eventually_left


end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- An actual finite timelike connection is an actual causal connection. -/
private theorem C2Chron.caus {x y : X} (h : S.C2Chron x y) : S.C2Caus x y := by
  obtain ⟨c, a, b, hc, hca, hcb, hcR⟩ := h
  exact Or.inr ⟨c, a, b, pw_timelike_causal hc, hca, hcb, hcR⟩

/-- Actual causal reachability includes its stated reflexive alternative. -/
private theorem C2Caus.refl (x : X) : S.C2Caus x x := Or.inl rfl

private theorem c2TLPiece_chartLine {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {p v : E} {a b : ℝ} (hab : a < b)
    (hmem : ∀ t ∈ Icc a b, p + t • v ∈ e.target)
    (hcone : ∀ t ∈ Icc a b, S.coneT e he (p + t • v) v) :
    S.TLPiece (fun t => e.symm (p + t • v)) a b := by
  refine ⟨hab, ?_⟩
  intro t ht
  let c : ℝ → X := fun r => e.symm (p + r • v)
  have hlin : ContDiff ℝ 1 (fun r : ℝ => p + r • v) := by fun_prop
  have htarget := hmem t ht
  have hread : (fun r => e (c r)) =ᶠ[𝓝 t] (fun r => p + r • v) := by
    filter_upwards [hlin.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds htarget)] with r hr
    exact e.right_inv hr
  have hsrc : c t ∈ e.source := e.map_target htarget
  have hct : e (c t) = p + t • v := e.right_inv htarget
  have hc : ContinuousAt c t := (e.continuousAt_symm htarget).comp (f := fun r : ℝ => p + r • v)
    hlin.continuous.continuousAt
  have hc1 : ContDiffAt ℝ 1 (fun r => e (c r)) t :=
    hlin.contDiffAt.congr_of_eventuallyEq hread
  have hder : deriv (fun r => e (c r)) t = v := by
    rw [hread.deriv_eq]
    simpa using (((hasDerivAt_id t).smul_const v).const_add p).deriv
  have hdiff := curveDiffAt_of_c1 he hsrc hc hc1
  have hneg : S.gA c (vel c) (vel c) t < 0 := by
    rw [S.gA_vel_chart hdiff he hsrc, hder, hct]
    exact (hcone t ht).1
  have hv0 : vel (E := E) c t ≠ 0 := by
    intro hzero
    simp [gA, hzero] at hneg
  have htrans : trD (chartAt E (c t)) e (c t) (vel c t) = v :=
    (deriv_chart hdiff he hsrc).symm.trans hder
  refine ⟨hc, contDiffAt_pref_of_chart hc he hsrc hc1, hneg, ?_⟩
  apply (S.isFutureVecC2_iff_chart hneg.le hv0 he hsrc).2
  rw [htrans, hct]
  exact (hcone t ht).2

private theorem exists_c2TimelikeArc_near (x : X) (U : Set X) (hU : U ∈ 𝓝 x) :
    ∃ (c : ℝ → X) (h : ℝ), 0 < h ∧ c 0 = x ∧
      (∀ t ∈ Icc (-h) h, c t ∈ U) ∧ S.IsPWFutureTimelikeC2 c (-h) h := by
  let e := chartAt E x
  have he : e ∈ atlas E X := chart_mem_atlas E x
  have hx : x ∈ e.source := mem_chart_source E x
  have hxt : e x ∈ e.target := e.map_source hx
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ := localComparisonAt_exists S e he hx
  rcases hcmp.1 with
    ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, hRO, hUO, hpU, hUR, hT, hlegal⟩
  have hro : 0 < ro := hri.trans_le hriro
  let T₀ := S.timeField e he (e x)
  let c : ℝ → X := fun t => e.symm (e x + t • T₀)
  have hlin : Continuous (fun t : ℝ => e x + t • T₀) := by fun_prop
  have hzero : c 0 = x := by simpa only [c, zero_smul, add_zero] using e.left_inv hx
  have hc0 : ContinuousAt c 0 := by
    have hs : ContinuousAt e.symm (e x + (0 : ℝ) • T₀) := by
      simpa only [zero_smul, add_zero] using e.continuousAt_symm hxt
    exact hs.comp (f := fun t : ℝ => e x + t • T₀) hlin.continuousAt
  have hevR : ∀ᶠ t in 𝓝 (0 : ℝ), e x + t • T₀ ∈ Metric.ball (e x) ro :=
    hlin.continuousAt.preimage_mem_nhds (by
      simpa only [zero_smul, add_zero] using
        Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hro))
  have hevU : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U :=
    hc0.preimage_mem_nhds (by rw [hzero]; exact hU)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hevR.and hevU)
  let h := δ / 2
  have hh : 0 < h := by dsimp [h]; linarith
  have hseg : ∀ t ∈ Icc (-h) h,
      e x + t • T₀ ∈ Metric.ball (e x) ro ∧ c t ∈ U := by
    intro t ht
    apply hball
    rw [Real.dist_eq, sub_zero, abs_lt]
    dsimp [h] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hpiece : S.TLPiece c (-h) h :=
    c2TLPiece_chartLine he (by linarith)
      (fun t ht => hD.1 (Metric.ball_subset_ball hroρ (hseg t ht).1))
      (fun t ht => hT _ (hseg t ht).1)
  exact ⟨c, h, hh, hzero, fun t ht => (hseg t ht).2,
    PWC2.piece c hpiece (fun _ _ => rfl)⟩

variable (S)

/-- Every neighbourhood contains a point in the actual chronological future. -/
private theorem exists_c2Chron_near_future (x : X) :
    ∀ U ∈ 𝓝 x, ∃ y ∈ U, S.C2Chron x y := by
  intro U hU
  obtain ⟨c, h, hh, hzero, hmem, hc⟩ := exists_c2TimelikeArc_near (S := S) x U hU
  refine ⟨c h, hmem h ⟨by linarith, le_rfl⟩, c, 0, h,
    hc.restrict (by linarith) hh le_rfl, hzero, rfl, fun _ _ => mem_univ _⟩



















/-- A strict chronological successor of a point in the closure is in the timelike future. -/
private theorem mem_c2IFut_of_closure_c2JFut_chron {A : Set X} {y z : X}
    (hy : y ∈ closure (S.C2JFut A)) (hyz : S.C2Chron y z) : z ∈ S.C2IFut A := by
  obtain ⟨y', hy'chron, a, ha, hay'⟩ :=
    mem_closure_iff_nhds.1 hy _ hyz.eventually_left
  exact ⟨a, ha, hay'.trans_chron hy'chron⟩



end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace C2ChartBall







variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E}
  {he : e ∈ atlas E X} {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}

/-- The centre lies in the chart source; this is read from the proved local data. -/
private theorem center_mem_source (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ) : p ∈ e.source := by
  rcases hcmp.1 with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  exact hpU.1

/-- Every closed ball strictly smaller than the inner radius is in the actual chart target. -/
private theorem closedBall_sub_target (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : Metric.closedBall (e p) r ⊆ e.target := by
  rcases hcmp.1 with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  intro y hy
  exact hD.1 (Metric.ball_subset_ball (hriro.trans hroρ) (Metric.closedBall_subset_ball hr hy))

/-- Finite-dimensional compactness is transferred through the actual chart inverse. -/
private theorem isCompact_CB (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : IsCompact (CB e p r) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono (closedBall_sub_target hcmp hr))



private theorem isOpen_OB (e : OpenPartialHomeomorph X E) (p : X) (r : ℝ) : IsOpen (OB e p r) :=
  e.isOpen_inter_preimage Metric.isOpen_ball

private theorem OB_sub_CB (e : OpenPartialHomeomorph X E) (p : X) (r : ℝ) : OB e p r ⊆ CB e p r :=
  fun x hx => ⟨e x,Metric.ball_subset_closedBall hx.2,e.left_inv hx.1⟩







private theorem OB_mem_nhds (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : 0 < r) : OB e p r ∈ 𝓝 p :=
  (isOpen_OB e p r).mem_nhds ⟨center_mem_source hcmp,Metric.mem_ball_self hr⟩



















end C2ChartBall
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}



private theorem C2IsAchronal.subset_c2EFut {K : Set X} (hK : S.C2IsAchronal K) :
    K ⊆ S.C2EFut K := by
  intro x hx
  refine ⟨⟨x, hx, C2Caus.refl x⟩, ?_⟩
  rintro ⟨y, hy, hyx⟩
  exact hK hy hx hyx







end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2



variable {S : LorentzSpacetimeC2 E X}

/-- Actual local comparison charts exist for every point of every actual C² metric. -/
private theorem exists_c2LocalChart (S : LorentzSpacetimeC2 E X) (p : X) :
    Nonempty (S.C2LocalChart p) := by
  let e := chartAt E p
  have he : e ∈ atlas E X := chart_mem_atlas E p
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ :=
    localComparisonAt_exists S e he (mem_chart_source E p)
  exact ⟨⟨e, he, ρ, κ, ro, ri, Φ, hcmp⟩⟩

namespace C2LocalChart
variable {p : X} (L : S.C2LocalChart p)





private theorem ri_pos : 0 < L.ri := by
  rcases L.hcmp.1 with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  exact hri

private theorem isOpen_OB (r : ℝ) : IsOpen (L.OB r) :=
  C2ChartBall.isOpen_OB L.e p r

private theorem OB_mem_nhds {r : ℝ} (hr : 0 < r) : L.OB r ∈ 𝓝 p :=
  C2ChartBall.OB_mem_nhds L.hcmp hr



end C2LocalChart





end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

private theorem IsPWFutureCausalC2.caus_between {c : ℝ → X} {a b s t : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) : S.C2Caus (c s) (c t) := by
  rcases hst.lt_or_eq with hst | rfl
  · exact Or.inr ⟨c, s, t, hc.restrict hs.1 hst ht.2, rfl, rfl, fun _ _ => mem_univ _⟩
  · exact C2Caus.refl _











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

private theorem C2PastCausalRay.caus {c : ℝ → X} (hc : S.C2PastCausalRay c)
    {a b : ℝ} (hab : a ≤ b) (hb0 : b ≤ 0) : S.C2Caus (c a) (c b) := by
  rcases hab.lt_or_eq with hab | rfl
  · have ha0 : a < 0 := hab.trans_le hb0
    exact (hc a ha0).caus_between ⟨le_rfl, ha0.le⟩ ⟨hab.le, hb0⟩ hab.le
  · exact C2Caus.refl _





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
variable (S : LorentzSpacetimeC2 E X)















variable {S}

private theorem C2PastTimelikeRay.causal {c : ℝ → X} (hc : S.C2PastTimelikeRay c) :
    S.C2PastCausalRay c := fun a ha => pw_timelike_causal (hc a ha)







private theorem subset_c2DPlusT (B : Set X) : B ⊆ S.C2DPlusT B := by
  intro x hx c hc hc0
  exact ⟨0, le_rfl, by rw [hc0]; exact hx⟩





end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/- Public actual-C² copy of the private chart-line proof in C2CausalSets. -/








/-- The actual existence theorem makes DPlusT nonvacuous: it lies in the actual
causal future of its source. No chronology or strong causality hypothesis is needed. -/
private theorem c2DPlusT_subset_c2JFut (B : Set X) : S.C2DPlusT B ⊆ S.C2JFut B := by
  intro x hx
  obtain ⟨c, hc, hc0⟩ := S.exists_c2PastInextTimelike x
  obtain ⟨t, ht, htB⟩ := hx c hc hc0
  refine ⟨c t, htB, ?_⟩
  rw [← hc0]
  exact hc.1.causal.caus ht le_rfl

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















/-- A recurring actual causal ray converges at a point of strong causality. -/
private theorem C2PastCausalRay.tendsto_of_frequently {c : ℝ → X} (hc : S.C2PastCausalRay c) {p : X}
    (hsc : S.C2StronglyCausalAt p) (hfr : ∀ U ∈ 𝓝 p, ∃ᶠ t in atBot, c t ∈ U) :
    Tendsto c atBot (𝓝 p) := by
  intro U hU
  obtain ⟨V, hV, -, hVc⟩ := hsc U hU
  obtain ⟨t₁, ht₁V, ht₁0⟩ := ((hfr V hV).and_eventually (eventually_le_atBot 0)).exists
  rw [Filter.mem_map, mem_atBot_sets]
  refine ⟨t₁, fun t ht => ?_⟩
  obtain ⟨t₂, ht₂V, ht₂⟩ := ((hfr V hV).and_eventually (eventually_lt_atBot t)).exists
  have hPW : S.IsPWFutureCausalC2 c t₂ t₁ :=
    (hc (t₂ - 1) (by linarith)).restrict (by linarith) (by linarith) ht₁0
  exact hVc c t₂ t₁ ⟨by linarith, hPW⟩ ht₂V ht₁V t ⟨ht₂.le, ht⟩

private theorem C2PastCausalRay.not_frequently {c : ℝ → X} (hc : S.C2PastCausalRay c)
    (hno : C2NoPastEnd c) (hsc : S.C2StronglyCausal) (p : X) :
    ¬ ∀ U ∈ 𝓝 p, ∃ᶠ t in atBot, c t ∈ U :=
  fun hfr => hno ⟨p, hc.tendsto_of_frequently (hsc p) hfr⟩

/-- Actual strong causality plus actual absence of a past endpoint gives compact escape. -/
private theorem C2PastCausalRay.eventually_not_mem {c : ℝ → X} (hc : S.C2PastCausalRay c)
    (hno : C2NoPastEnd c) (hsc : S.C2StronglyCausal) {Q : Set X} (hQ : IsCompact Q) :
    ∀ᶠ t in atBot, c t ∉ Q := by
  by_contra h
  rw [Filter.not_eventually] at h
  simp only [not_not] at h
  obtain ⟨p, -, hp⟩ := hQ.exists_mapClusterPt_of_frequently h
  exact hc.not_frequently hno hsc p (mapClusterPt_iff_frequently.1 hp)

private theorem C2PastCausalRay.exists_not_mem {c : ℝ → X} (hc : S.C2PastCausalRay c)
    (hno : C2NoPastEnd c) (hsc : S.C2StronglyCausal) {Q : Set X} (hQ : IsCompact Q) (T : ℝ) :
    ∃ t ≤ T, c t ∉ Q :=
  ((hc.eventually_not_mem hno hsc hQ).and (eventually_le_atBot T)).exists.imp
    (fun _ h => ⟨h.2, h.1⟩)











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

private theorem C2PastTimelikeRay.chron {c : ℝ → X} (hc : S.C2PastTimelikeRay c)
    {a b : ℝ} (hab : a < b) (hb0 : b ≤ 0) : S.C2Chron (c a) (c b) := by
  have ha0 : a < 0 := hab.trans_le hb0
  exact ⟨c, a, b, (hc a ha0).restrict le_rfl hab hb0,
    rfl, rfl, fun _ _ => mem_univ _⟩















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

/-- Pure topology: a nearby right-hand parameter remains in a prescribed neighbourhood. -/
private theorem c2_exists_near_right {c : ℝ → X} {a b τ : ℝ}
    (hc : ContinuousOn c (Icc a b)) (hτ : τ ∈ Icc a b) (hτb : τ < b)
    {W : Set X} (hW : W ∈ 𝓝 (c τ)) : ∃ u ∈ Ioo τ b, c u ∈ W := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc τ hτ).preimage_mem_nhdsWithin hW)
  let u := min (τ + δ / 2) ((τ + b) / 2)
  have hu1 : τ < u := lt_min (by linarith) (by linarith)
  have hu2 : u ≤ τ + δ / 2 := min_le_left _ _
  have hu3 : u ≤ (τ + b) / 2 := min_le_right _ _
  refine ⟨u, ⟨hu1, by linarith⟩, hball ⟨?_, ⟨by linarith [hτ.1], by linarith⟩⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith



namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {Z : Set X}











/-- Horismos starts in the causal future of its original source. -/
private theorem c2JFut_c2EFut_subset (Z : Set X) :
    S.C2JFut (S.C2EFut Z) ⊆ S.C2JFut Z := by
  rintro x ⟨a, ha, hax⟩
  obtain ⟨z, hz, hza⟩ := ha.1
  exact ⟨z, hz, hza.trans hax⟩

/-- This closure inclusion uses actual timelike-ray existence, not a vacuous quantifier. -/
private theorem closure_c2DPlusT_subset (Z : Set X) :
    closure (S.C2DPlusT (S.C2EFut Z)) ⊆ closure (S.C2JFut Z) :=
  closure_mono fun _ hx => c2JFut_c2EFut_subset Z (c2DPlusT_subset_c2JFut _ hx)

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
variable {S : LorentzSpacetimeC2 E X} {Z : Set X}

/-- Compactness of the actual future horizon contradicts actual strong causality
unless the horizon is empty. -/
private theorem __p2m_sourceProof_be38b43f47da73e2 (hsc : S.C2StronglyCausal) (hZc : IsClosed Z)
    (hZa : S.C2IsAchronal Z) (hH : IsCompact (S.C2HPlus (S.C2EFut Z))) :
    S.C2HPlus (S.C2EFut Z) = ∅ := by
  classical
  let A := S.C2EFut Z
  let D := S.C2DPlusT A
  let H := S.C2HPlus A
  by_contra hne
  obtain ⟨h₀, hh₀⟩ := nonempty_iff_ne_empty.2 hne
  have hU : ∀ x : X, ∃ U V : Set X,
      IsOpen U ∧ IsCompact (closure U) ∧ x ∈ U ∧ V ∈ 𝓝 x ∧ V ⊆ U ∧
      ∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b →
        c a ∈ V → c b ∈ V → ∀ t ∈ Icc a b, c t ∈ U := by
    intro x
    obtain ⟨L⟩ := S.exists_c2LocalChart x
    have hr : 0 < L.ri / 2 := half_pos L.ri_pos
    have hrri : L.ri / 2 < L.ri := half_lt_self L.ri_pos
    obtain ⟨V, hV, hVU, hVc⟩ := hsc x _ (L.OB_mem_nhds hr)
    have hCB : IsCompact (L.CB (L.ri / 2)) :=
      C2ChartBall.isCompact_CB L.hcmp hrri
    refine ⟨L.OB (L.ri / 2), V, L.isOpen_OB _,
      hCB.of_isClosed_subset isClosed_closure
        (closure_minimal (C2ChartBall.OB_sub_CB _ _ _) hCB.isClosed),
      mem_of_mem_nhds (L.OB_mem_nhds hr), hV, hVU, ?_⟩
    intro c a b hc hca hcb
    exact hVc c a b ⟨(hc.lt (fun _ _ _ h => h.1)).le, hc⟩ hca hcb
  choose U V hUo hUc hxU hV hVU hVc using hU
  obtain ⟨F, hFH, hcov⟩ := hH.elim_nhds_subcover (fun x => interior (V x))
    (fun x _ => interior_mem_nhds.2 (hV x))
  let Good : X → X → Prop := fun q i =>
    i ∈ F ∧ q ∈ interior (V i) ∧ q ∈ S.C2IFut Z ∧ q ∉ D
  have hstep : ∀ q i, ∃ q' qn inx : X, Good q i →
      S.C2Chron q' q ∧ q' ∉ U i ∧ S.C2Chron qn q' ∧ Good qn inx := by
    intro q i
    by_cases hG : Good q i
    swap
    · exact ⟨q, q, i, fun h => absurd h hG⟩
    obtain ⟨hiF, hqV, hqI, hqD⟩ := hG
    obtain ⟨γ, hγ, hγ0, hγI⟩ := exists_c2_good_ray hsc hZc hqI hqD
    obtain ⟨t, ht, htU⟩ := hγ.1.causal.exists_not_mem hγ.2 hsc (hUc i) 0
    have htU' : γ t ∉ U i := fun h => htU (subset_closure h)
    have ht0 : t < 0 := lt_of_le_of_ne ht fun h => htU' (by
      rw [h, hγ0]
      exact hVU i (interior_subset hqV))
    have hq'D := not_mem_closure_c2DPlusT hγ hγI ht
    obtain ⟨z₀, hz₀, μ, α, β, hμ, hμα, hμβ, hμR⟩ := hγI t ht
    have hαβ : α < β := hμ.lt (fun _ _ _ h => h.1)
    have hμc := hμ.continuousOn
    let P : Set ℝ := {u | u ∈ Icc α β ∧ μ u ∈ closure D}
    have hPc : IsClosed P := by
      have hc := hμc.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_closure (s := D))
      have hPeq : P = Icc α β ∩ μ ⁻¹' closure D := by ext u; simp [P]
      rw [hPeq]
      exact hc
    have hαP : α ∈ P := ⟨⟨le_rfl, hαβ.le⟩,
      subset_closure (subset_c2DPlusT _
        (by rw [hμα]; exact hZa.subset_c2EFut hz₀))⟩
    have hPb : BddAbove P := ⟨β, fun u hu => hu.1.2⟩
    let τ : ℝ := sSup P
    have hτP : τ ∈ P := hPc.csSup_mem ⟨α, hαP⟩ hPb
    have hτβ : τ < β := lt_of_le_of_ne hτP.1.2 fun h => hq'D (by
      rw [← hμβ, ← h]
      exact hτP.2)
    have hafter : ∀ u ∈ Ioc τ β, μ u ∉ closure D := by
      intro u hu hmem
      exact absurd (le_csSup hPb ⟨⟨hτP.1.1.trans hu.1.le, hu.2⟩, hmem⟩)
        (not_le.2 hu.1)
    have hμI : ∀ u ∈ Ioc α β, μ u ∈ S.C2IFut Z := by
      intro u hu
      exact ⟨z₀, hz₀, by
        rw [← hμα]
        exact ⟨μ, α, u, hμ.restrict le_rfl hu.1 hu.2,
          rfl, rfl, fun _ _ => mem_univ _⟩⟩
    have hτH : μ τ ∈ H := by
      refine ⟨hτP.2, ?_⟩
      rintro ⟨d, hdD, hτd⟩
      obtain ⟨u, hu, huW⟩ := c2_exists_near_right hμc hτP.1 hτβ
        ((S.isOpen_c2ChronPast d).mem_nhds hτd)
      exact hafter u ⟨hu.1, hu.2.le⟩ (subset_closure
        (mem_c2DPlusT_of_chron
          (hμI u ⟨lt_of_le_of_lt hτP.1.1 hu.1, hu.2.le⟩) hdD huW))
    obtain ⟨i', hi'F, hi'⟩ : ∃ i' ∈ F, μ τ ∈ interior (V i') := by
      have hc := hcov hτH
      simp only [mem_iUnion] at hc
      obtain ⟨i', hi', h⟩ := hc
      exact ⟨i', hi', h⟩
    obtain ⟨u, hu, huV⟩ := c2_exists_near_right hμc hτP.1 hτβ
      (isOpen_interior.mem_nhds hi')
    refine ⟨γ t, μ u, i', fun _ => ⟨?_, htU', ?_, hi'F, huV,
      hμI u ⟨lt_of_le_of_lt hτP.1.1 hu.1, hu.2.le⟩,
      fun h => hafter u ⟨hu.1, hu.2.le⟩ (subset_closure h)⟩⟩
    · rw [← hγ0]
      exact hγ.1.chron ht0 le_rfl
    · exact ⟨μ, u, β, hμ.restrict (hτP.1.1.trans hu.1.le) hu.2 le_rfl,
        rfl, hμβ, fun _ _ => mem_univ _⟩
  choose nq' nq ni hnq using hstep
  obtain ⟨i₀, hi₀F, hi₀⟩ : ∃ i ∈ F, h₀ ∈ interior (V i) := by
    have hc := hcov hh₀
    simp only [mem_iUnion] at hc
    obtain ⟨i, hi, h⟩ := hc
    exact ⟨i, hi, h⟩
  obtain ⟨q₁, hq₁V, hq₁⟩ := S.exists_c2Chron_near_future h₀ _
    (isOpen_interior.mem_nhds hi₀)
  have hG₁ : Good q₁ i₀ := ⟨hi₀F, hq₁V,
    S.mem_c2IFut_of_closure_c2JFut_chron (closure_c2DPlusT_subset Z hh₀.1) hq₁,
    fun hD => hh₀.2 ⟨q₁, hD, hq₁⟩⟩
  let sq : ℕ → X × X := fun k => Nat.rec (motive := fun _ => X × X) (q₁, i₀)
    (fun _ st => (nq st.1 st.2, ni st.1 st.2)) k
  have hgood : ∀ k, Good (sq k).1 (sq k).2 := by
    intro k
    induction k with
    | zero => exact hG₁
    | succ k ih => exact (hnq _ _ ih).2.2.2
  have hR : ∀ k,
      S.C2Chron (nq' (sq k).1 (sq k).2) (sq k).1 ∧
      nq' (sq k).1 (sq k).2 ∉ U (sq k).2 ∧
      S.C2Chron (sq (k + 1)).1 (nq' (sq k).1 (sq k).2) :=
    fun k => ⟨(hnq _ _ (hgood k)).1, (hnq _ _ (hgood k)).2.1,
      (hnq _ _ (hgood k)).2.2.1⟩
  have hchain : ∀ j d,
      S.C2Chron (sq (j + d + 1)).1 (nq' (sq j).1 (sq j).2) := by
    intro j d
    induction d with
    | zero => exact (hR j).2.2
    | succ d ih =>
      have h1 : S.C2Chron (sq (j + d + 1 + 1)).1 (sq (j + d + 1)).1 :=
        (hR (j + d + 1)).2.2.trans (hR (j + d + 1)).1
      rw [show j + (d + 1) + 1 = j + d + 1 + 1 by ring]
      exact h1.trans ih
  obtain ⟨j, hj, k, hk, hjk, hijk⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (F.card + 1)) (t := F) (f := fun k => (sq k).2)
      (by simp) (fun k _ => (hgood k).1)
  have key : ∀ j k, j < k → (sq j).2 = (sq k).2 → False := by
    intro j k hjk hijk
    obtain ⟨d, rfl⟩ : ∃ d, k = j + d + 1 := ⟨k - j - 1, by omega⟩
    have hVk : (sq (j + d + 1)).1 ∈ V (sq j).2 := by
      rw [hijk]
      exact interior_subset (hgood (j + d + 1)).2.1
    have hVj : (sq j).1 ∈ V (sq j).2 := interior_subset (hgood j).2.1
    have hxne : (sq (j + d + 1)).1 ≠ nq' (sq j).1 (sq j).2 := by
      intro heq
      apply (hR j).2.1
      rw [← heq]
      exact hVU _ hVk
    have hyne : nq' (sq j).1 (sq j).2 ≠ (sq j).1 := by
      intro heq
      apply (hR j).2.1
      rw [heq]
      exact hVU _ hVj
    obtain ⟨c, a, m, b, ham, hmb, hc, hca, hcm, hcb⟩ :=
      c2_caus_caus_exists_midpoint (hchain j d).caus (hR j).1.caus hxne hyne
    have hmid := hVc (sq j).2 c a b hc (by rw [hca]; exact hVk)
      (by rw [hcb]; exact hVj) m ⟨ham.le, hmb.le⟩
    rw [hcm] at hmid
    exact (hR j).2.1 hmid
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h hijk
  · exact key k j h hijk.symm

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_be38b43f47da73e2) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_be38b43f47da73e2
