-- Prove2me | solution 1 for SingularityLab.Geometry.c2LinearRepair_tlPiece_eventually
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:30:47.949993+00:00
-- url     : https://prove2.me/submissions/d60772a8-2788-43fb-814a-188bb4df6095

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
import Definitions.hex_c8.hex_72.Def_SingularityLab_C2Context_Geometry_C2DirectionSphereBundle
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_7c.hex_3c.Def_SingularityLab_C2Context_Geometry_C2HP1970Statement
import Definitions.hex_d0.hex_21.Def_SingularityLab_C2Context_Geometry_C2HPComplete
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_c5.hex_31.Def_SingularityLab_C2Context_Geometry_C2NullDirectionTransition
import Definitions.hex_55.hex_8f.Def_SingularityLab_C2Context_Geometry_C2OrientedTrappedFocal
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
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_7a.hex_9f.Def_SingularityLab_C2ProofContext_Geometry_C2CausalSets
import Definitions.hex_9a.hex_ef.Def_SingularityLab_C2ProofContext_Geometry_C2ChartNormalCompatibility
import Definitions.hex_ad.hex_0e.Def_SingularityLab_C2ProofContext_Geometry_C2ChartNullDirections
import Definitions.hex_d0.hex_b3.Def_SingularityLab_C2ProofContext_Geometry_C2CompactChartBall
import Definitions.hex_ef.hex_af.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNormalDirections
import Definitions.hex_24.hex_d6.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNullDevelopment
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_24.hex_0e.Def_SingularityLab_C2ProofContext_Geometry_C2DirectionSphereBundle
import Definitions.hex_03.hex_5d.Def_SingularityLab_C2ProofContext_Geometry_C2EmbeddedCarrierShrink
import Definitions.hex_d7.hex_f1.Def_SingularityLab_C2ProofContext_Geometry_C2EmbeddedChartRead
import Definitions.hex_93.hex_9e.Def_SingularityLab_C2ProofContext_Geometry_C2EmbeddedTangent
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_24.hex_b6.Def_SingularityLab_C2ProofContext_Geometry_C2ExpansionFrameInvariant
import Definitions.hex_8e.hex_2f.Def_SingularityLab_C2ProofContext_Geometry_C2FixedScaleFocalInput
import Definitions.hex_ea.hex_ef.Def_SingularityLab_C2ProofContext_Geometry_C2FixedScaleNormalData
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_5f.hex_72.Def_SingularityLab_C2ProofContext_Geometry_C2GlobalDirectionScale
import Definitions.hex_7f.hex_e5.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.hex_87.hex_e0.Def_SingularityLab_C2ProofContext_Geometry_C2LocalExpansionRead
import Definitions.hex_7c.hex_c7.Def_SingularityLab_C2ProofContext_Geometry_C2NonlinearChartSplice
import Definitions.hex_83.hex_a8.Def_SingularityLab_C2ProofContext_Geometry_C2NonlinearJunctionRepair
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_4c.hex_0c.Def_SingularityLab_C2ProofContext_Geometry_C2PastCausalRay
import Definitions.hex_37.hex_d5.Def_SingularityLab_C2ProofContext_Geometry_C2Q3Spec
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_a7.hex_4f.Def_SingularityLab_C2ProofContext_Geometry_C2SelectedNullNormalization
import Definitions.hex_8a.hex_b3.Def_SingularityLab_C2ProofContext_Geometry_C2SelectedNullRayClassification
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_00.hex_65.Def_SingularityLab_C2ProofContext_Geometry_C2TrappedFocalEvent
import Definitions.hex_0e.hex_c0.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartBall
import Definitions.hex_1b.hex_3b.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartRepair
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
import Definitions.hex_da.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG34Spec
import Definitions.hex_a8.hex_20.Def_SingularityLab_C2ProofContext_Geometry_SG35Chart
import Definitions.hex_71.hex_cd.Def_SingularityLab_C2ProofContext_Geometry_SG35Head
import Definitions.hex_de.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG35Spec
import Definitions.hex_5c.hex_a2.Def_SingularityLab_C2ProofContext_Geometry_SG36Spec
import Definitions.hex_a1.hex_07.Def_SingularityLab_C2ProofContext_Geometry_SG38Spec
import Definitions.hex_50.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG39Main
import Definitions.hex_02.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG39Spec
import Definitions.hex_01.hex_4d.Def_SingularityLab_C2ProofContext_Geometry_SG40Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_7c.hex_3b.Thm_SingularityLab_Geometry_LorentzMetricC2_chartPhaseEnergy_uniform_small_shift
import Theorems.hex_90.hex_62.Thm_SingularityLab_Geometry_SG37Spec_chordTimelikeOfDensity
import Theorems.hex_ed.hex_5c.Thm_SingularityLab_Geometry_SG40Spec_c1CurveAt_of_chart
import Theorems.hex_3c.hex_82.Thm_SingularityLab_Geometry_SG40Spec_ftl_shift
import Theorems.hex_39.hex_6f.Thm_SingularityLab_Geometry_c2LinearRepair_future_of_chart_pair
import Theorems.hex_b8.hex_5b.Thm_SingularityLab_Geometry_c2LinearRepair_phase_uniform_small
import Theorems.hex_ad.hex_e0.Thm_SingularityLab_Geometry_c2LinearRepair_start_future_pair_eventually
import Theorems.hex_fb.hex_76.Thm_SingularityLab_Geometry_c2LinearRepair_uniform_target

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
namespace SingularityLab.Geometry.C2AtlasScaleCover
end SingularityLab.Geometry.C2AtlasScaleCover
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
namespace SingularityLab.Geometry.SG35Chart
end SingularityLab.Geometry.SG35Chart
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
namespace SingularityLab.Geometry.C2AtlasScaleCover.mk
end SingularityLab.Geometry.C2AtlasScaleCover.mk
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch
end SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch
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
namespace SingularityLab.Geometry.SG40Spec.GluedData
end SingularityLab.Geometry.SG40Spec.GluedData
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.mk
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

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG40Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory
open SG32Spec SG34Spec SG35Spec SG36Spec SG38Spec SG39Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]























private theorem vel_shift (c : ℝ → X) (a r : ℝ) :
    vel (E := E) (fun r => c (a + r)) r = vel (E := E) c (a + r) :=
  deriv_comp_const_add (fun t => chartAt E (c (a + r)) (c t)) a r



private theorem c1_shift {c : ℝ → X} {a r : ℝ} (h : C1CurveAt (E := E) c (a + r)) :
    C1CurveAt (E := E) (fun r => c (a + r)) r := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨ContinuousAt.comp (g := c) (f := fun r : ℝ => a + r) (x := r) h1
    (continuous_const.add continuous_id).continuousAt, ?_⟩
  exact ContDiffAt.comp (g := fun t => chartAt E (c (a + r)) (c t)) (f := fun r : ℝ => a + r) r h2
    (contDiffAt_const.add contDiffAt_id)





end SG40Spec

end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology ContinuousLinearMap Asymptotics SG35Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [TopologicalSpace X]



private theorem c2RepairBeta_left {a b : ℝ} (hab : a < b) : c2RepairBeta a b a = 1 := by
  unfold c2RepairBeta
  exact div_self (sub_pos.mpr hab).ne'

private theorem c2RepairBeta_right (a b : ℝ) : c2RepairBeta a b b = 0 := by
  simp [c2RepairBeta]

private theorem hasDerivAt_c2RepairBeta (a b t : ℝ) :
    HasDerivAt (c2RepairBeta a b) (-(b - a)⁻¹) t := by
  have h := ((hasDerivAt_const t b).sub (hasDerivAt_id t)).div_const (b - a)
  convert h using 1 <;> first | rfl | (simp only [zero_sub, one_div, neg_div])

private theorem contDiff_c2RepairBeta (a b : ℝ) : ContDiff ℝ 1 (c2RepairBeta a b) :=
  (contDiff_const.sub contDiff_id).div_const _



















private theorem c2JunctionMismatch_zero {e : OpenPartialHomeomorph X E}
    {L R : ℝ → ℝ → X} {a : ℝ} (h : L 0 a = R 0 a) : c2JunctionMismatch e L R a 0 = 0 := by
  simp only [c2JunctionMismatch, h, sub_self]







private theorem c2LinearRepair_read {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ}
    (hmem : c2LinearRepairRead e R Δ a b s t ∈ e.target) :
    e (c2LinearRepair e R Δ a b s t) = c2LinearRepairRead e R Δ a b s t := e.right_inv hmem

/-- Exact junction equality. Only the actual left point's membership in the right chart is
needed; the matching is an equality in X, not an equality of preferred-chart approximations. -/
private theorem c2LinearRepair_left {e : OpenPartialHomeomorph X E}
    {L R : ℝ → ℝ → X} {a b s : ℝ} (hab : a < b) (hL : L s a ∈ e.source) :
    c2LinearRepair e R (c2JunctionMismatch e L R a) a b s a = L s a := by
  unfold c2LinearRepair c2LinearRepairRead
  rw [c2RepairBeta_left hab, one_smul]
  have hread : e (R s a) + c2JunctionMismatch e L R a s = e (L s a) := by
    unfold c2JunctionMismatch
    abel
  rw [hread]
  exact e.left_inv hL

/-- Linear β already keeps the next endpoint canonical. A neighbourhood-zero cutoff is
unnecessary because derivative jumps are permitted by the original finite PW class. -/
private theorem c2LinearRepair_right {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s : ℝ} (hR : R s b ∈ e.source) :
    c2LinearRepair e R Δ a b s b = R s b := by
  unfold c2LinearRepair c2LinearRepairRead
  rw [c2RepairBeta_right, zero_smul, add_zero]
  exact e.left_inv hR



/-- The derivative is an actual derivative in the real curve parameter. -/
private theorem hasDerivAt_c2LinearRepairRead {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ} {v : E}
    (hR : HasDerivAt (fun r => e (R s r)) v t) :
    HasDerivAt (c2LinearRepairRead e R Δ a b s) (v - (b - a)⁻¹ • Δ s) t := by
  have h := hR.add ((hasDerivAt_c2RepairBeta a b t).smul_const (Δ s))
  refine h.congr_deriv ?_
  simp only [neg_smul, sub_eq_add_neg]

/-- The inverse-chart identity is differentiated on an ACTUAL open target neighbourhood. -/
private theorem c2LinearRepair_chart_hasDerivAt {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ} {v : E}
    (hR : HasDerivAt (fun r => e (R s r)) v t)
    (hmem : c2LinearRepairRead e R Δ a b s t ∈ e.target) :
    HasDerivAt (fun r => e (c2LinearRepair e R Δ a b s r)) (v - (b - a)⁻¹ • Δ s) t := by
  have hd := hasDerivAt_c2LinearRepairRead (Δ := Δ) (a := a) (b := b) hR
  have heq : (fun r => e (c2LinearRepair e R Δ a b s r)) =ᶠ[𝓝 t]
      c2LinearRepairRead e R Δ a b s := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hmem)] with r hr
    exact e.right_inv hr
  exact hd.congr_of_eventuallyEq heq

private theorem c2LinearRepair_continuousAt {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ} {v : E}
    (hR : HasDerivAt (fun r => e (R s r)) v t)
    (hmem : c2LinearRepairRead e R Δ a b s t ∈ e.target) :
    ContinuousAt (c2LinearRepair e R Δ a b s) t :=
  (e.continuousAt_symm hmem).comp (hasDerivAt_c2LinearRepairRead (Δ := Δ) (a := a) (b := b) hR).continuousAt

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem c2LinearRepair_c1CurveAt {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ}
    (hR : ContDiffAt ℝ 1 (fun r => e (R s r)) t)
    (hmem : c2LinearRepairRead e R Δ a b s t ∈ e.target) :
    C1CurveAt (E := E) (c2LinearRepair e R Δ a b s) t := by
  have hread : ContDiffAt ℝ 1 (c2LinearRepairRead e R Δ a b s) t :=
    hR.add ((contDiff_c2RepairBeta a b).contDiffAt.smul contDiffAt_const)
  have hc : ContinuousAt (c2LinearRepair e R Δ a b s) t :=
    (e.continuousAt_symm hmem).comp hread.continuousAt
  have heq : (fun r => e (c2LinearRepair e R Δ a b s r)) =ᶠ[𝓝 t]
      c2LinearRepairRead e R Δ a b s := by
    filter_upwards [hread.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hmem)] with r hr
    exact e.right_inv hr
  exact SG40Spec.c1CurveAt_of_chart he hc (e.map_target hmem) (hread.congr_of_eventuallyEq heq)

private theorem c2LinearRepair_density (S : LorentzSpacetimeC2 E X)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ} {v : E}
    (hR : HasDerivAt (fun r => e (R s r)) v t)
    (hmem : c2LinearRepairRead e R Δ a b s t ∈ e.target) :
    S.gA (c2LinearRepair e R Δ a b s) (vel (c2LinearRepair e R Δ a b s))
      (vel (c2LinearRepair e R Δ a b s)) t =
      (S.metric e he).g (c2LinearRepairRead e R Δ a b s t)
        (v - (b - a)⁻¹ • Δ s) (v - (b - a)⁻¹ • Δ s) := by
  have hc := c2LinearRepair_continuousAt hR hmem
  have hd := c2LinearRepair_chart_hasDerivAt hR hmem
  have hsrc := e.map_target hmem
  have hcd := curveDiffAt_of_chart hc he hsrc hd.differentiableAt
  rw [S.gA_vel_chart hcd he hsrc, hd.deriv, c2LinearRepair_read hmem]









/-- Lowest existing generic future-direction result, shifted to an arbitrary interval.
No joint C² family/density or single straight-baseline hypothesis is required. -/
private theorem c2_tlPiece_of_c1_density_start (S : LorentzSpacetimeC2 E X) {c : ℝ → X} {a b : ℝ}
    (hab : a < b) (hc1 : ∀ t ∈ Icc a b, C1CurveAt (E := E) c t)
    (hneg : ∀ t ∈ Icc a b, S.gA c (vel c) (vel c) t < 0)
    (hfut : S.IsFutureVecC2 (c a) (vel c a)) : S.TLPiece c a b := by
  have hshift : S.IsFutureTimelikeC1On (fun r => c (a + r)) 0 (b - a) := by
    apply SG37Spec.chordTimelikeOfDensity S (fun r => c (a + r)) (b - a) (sub_pos.mpr hab)
      (fun r hr => SG40Spec.c1_shift (hc1 (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩))
    · intro r hr
      have h := hneg (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      change (S.met (c (a + r))).g _ (vel (fun r => c (a + r)) r) (vel (fun r => c (a + r)) r) < 0
      rw [SG40Spec.vel_shift]
      exact h
    · simpa only [SG40Spec.vel_shift, add_zero] using hfut
  exact ⟨hab, SG40Spec.ftl_shift S hshift⟩

end SingularityLab.Geometry

end

section



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : Type*} [TopologicalSpace T]
namespace LorentzMetricC2
variable (M : LorentzMetricC2 E)





/-- Explicit negative quadratic margin after a uniformly negligible actual phase repair.
Future orientation and the fact that Q is a real curve's phase are separate geometric tasks. -/
private theorem chartPhaseEnergy_negative_after_small_shift {K : Set T} (hK : IsCompact K)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) {P Q : ℝ × T → E × E}
    (hP : ContinuousOn P (Icc (-R) R ×ˢ K)) (hQ : ContinuousOn Q (Icc (-R) R ×ˢ K))
    (hP0 : ∀ t ∈ K, ContinuousAt P (0, t)) (hQ0 : ∀ t ∈ K, ContinuousAt Q (0, t))
    (hMP : ∀ t ∈ K, (P (0, t)).1 ∈ M.U) (hMQ : ∀ t ∈ K, (Q (0, t)).1 ∈ M.U)
    (hPQ : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K,
      ‖P (s, t) - Q (s, t)‖ ≤ ε * s ^ 2)
    (hneg : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, M.chartPhaseEnergy (P (s, t)) ≤ -η * s ^ 2) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K,
      M.chartPhaseEnergy (Q (s, t)) ≤ -(η / 2) * s ^ 2 ∧
        (s ≠ 0 → M.chartPhaseEnergy (Q (s, t)) < 0) := by
  have herror := M.chartPhaseEnergy_uniform_small_shift hK hR hP hQ hP0 hQ0 hMP hMQ hPQ
    (η / 2) (half_pos hη)
  filter_upwards [hneg, herror] with s hs he
  intro t ht
  have hq : M.chartPhaseEnergy (Q (s, t)) ≤ -(η / 2) * s ^ 2 := by
    have hlo := (abs_le.mp (he t ht)).1
    linarith [hs t ht]
  refine ⟨hq, fun hs0 => ?_⟩
  exact hq.trans_lt (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hs0))

end LorentzMetricC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology ContinuousLinearMap Asymptotics SG35Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [TopologicalSpace X]



variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



/-- Actual sufficiently small NONZERO repair slices are future timelike, with the same
junction and canonical right endpoint. All premises refer to the displayed actual families,
actual chart source, actual metric density or ordinary analytic regularity.

`hread0` and `hvel0` are the central ambient continuity facts delivered by an actual open SG40
box; closed-strip continuity alone does not imply these ambient endpoint facts. -/
private theorem __p2m_sourceProof_4222e20fe3008e66 (S : LorentzSpacetimeC2 E X)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {L R : ℝ → ℝ → X} {v : ℝ → ℝ → E} {Δ : ℝ → E} {a b ρ η : ℝ}
    (hab : a < b) (hρ : 0 < ρ) (hη : 0 < η)
    (hΔeq : Δ = c2JunctionMismatch e L R a) (hjoin0 : L 0 a = R 0 a)
    (hLcont : ContinuousAt (fun s => L s a) 0)
    (hsrc : ∀ s : ℝ, |s| < ρ → ∀ t ∈ Icc a b, R s t ∈ e.source)
    (hread : ContinuousOn (fun p : ℝ × ℝ => e (R p.1 p.2)) (Icc (-ρ) ρ ×ˢ Icc a b))
    (hvel : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc (-ρ) ρ ×ˢ Icc a b))
    (hread0 : ∀ t ∈ Icc a b, ContinuousAt (fun p : ℝ × ℝ => e (R p.1 p.2)) (0, t))
    (hvel0 : ∀ t ∈ Icc a b, ContinuousAt (fun p : ℝ × ℝ => v p.1 p.2) (0, t))
    (hΔcont : ContinuousOn Δ (Icc (-ρ) ρ))
    (hΔsmall : Δ =o[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 2))
    (hderiv : ∀ s : ℝ, |s| < ρ → ∀ t ∈ Icc a b,
      HasDerivAt (fun r => e (R s r)) (v s t) t)
    (hc1 : ∀ s : ℝ, |s| < ρ → ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (fun r => e (R s r)) t)
    (hnegative : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      (S.metric e he).g (e (R s t)) (v s t) (v s t) ≤ -η * s ^ 2)
    (hfuture0 : (S.metric e he).g (e (R 0 a)) (S.timeField e he (e (R 0 a))) (v 0 a) < 0) :
    ∃ δ > 0, δ ≤ ρ ∧ ∀ s : ℝ, s ≠ 0 → |s| < δ →
      S.TLPiece (c2LinearRepair e R Δ a b s) a b ∧
      c2LinearRepair e R Δ a b s a = L s a ∧ c2LinearRepair e R Δ a b s b = R s b ∧
      ∀ t ∈ Icc a b,
        S.gA (c2LinearRepair e R Δ a b s) (vel (c2LinearRepair e R Δ a b s))
          (vel (c2LinearRepair e R Δ a b s)) t ≤ -(η / 2) * s ^ 2 := by
  let M := S.metric e he
  let Box : Set (ℝ × ℝ) := Icc (-ρ) ρ ×ˢ Icc a b
  let P : ℝ × ℝ → E × E := fun p => (e (R p.1 p.2), v p.1 p.2)
  let Q : ℝ × ℝ → E × E := fun p =>
    (c2LinearRepairRead e R Δ a b p.1 p.2, v p.1 p.2 - (b - a)⁻¹ • Δ p.1)
  have hΔ0 : Δ 0 = 0 := by rw [hΔeq]; exact c2JunctionMismatch_zero hjoin0
  have hΔat : ContinuousAt Δ 0 := hΔcont.continuousAt (Icc_mem_nhds (by linarith) hρ)
  have hD : ContinuousOn (fun p : ℝ × ℝ => Δ p.1) Box :=
    hΔcont.comp continuousOn_fst (fun p hp => hp.1)
  have hβ : ContinuousOn (fun p : ℝ × ℝ => c2RepairBeta a b p.2) Box :=
    (contDiff_c2RepairBeta a b).continuous.comp_continuousOn continuousOn_snd
  have hP : ContinuousOn P Box := hread.prodMk hvel
  have hQ : ContinuousOn Q Box :=
    (hread.add (hβ.smul hD)).prodMk (hvel.sub (continuousOn_const.smul hD))
  have hP0 : ∀ t ∈ Icc a b, ContinuousAt P (0, t) := fun t ht =>
    (hread0 t ht).prodMk (hvel0 t ht)
  have hQ0 : ∀ t ∈ Icc a b, ContinuousAt Q (0, t) := by
    intro t ht
    have hd : ContinuousAt (fun p : ℝ × ℝ => Δ p.1) (0, t) :=
      hΔat.comp_of_eq continuousAt_fst rfl
    have hb' : ContinuousAt (fun p : ℝ × ℝ => c2RepairBeta a b p.2) (0, t) :=
      (contDiff_c2RepairBeta a b).continuous.continuousAt.comp continuousAt_snd
    exact ((hread0 t ht).add (hb'.smul hd)).prodMk
      ((hvel0 t ht).sub (continuousAt_const.smul hd))
  have hsrc0 : ∀ t ∈ Icc a b, R 0 t ∈ e.source :=
    hsrc 0 (by simpa only [abs_zero] using hρ)
  have hMP : ∀ t ∈ Icc a b, (P (0, t)).1 ∈ M.U := by
    intro t ht
    rw [S.domain]
    exact e.map_source (hsrc0 t ht)
  have hMQ : ∀ t ∈ Icc a b, (Q (0, t)).1 ∈ M.U := by
    intro t ht
    simpa only [Q, c2LinearRepairRead, hΔ0, smul_zero, add_zero] using hMP t ht
  have hPQ : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      ‖P (s, t) - Q (s, t)‖ ≤ ε * s ^ 2 := c2LinearRepair_phase_uniform_small hab hΔsmall
  have hneg : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      M.chartPhaseEnergy (Q (s, t)) ≤ -(η / 2) * s ^ 2 ∧
        (s ≠ 0 → M.chartPhaseEnergy (Q (s, t)) < 0) :=
    M.chartPhaseEnergy_negative_after_small_shift isCompact_Icc hρ hη
      hP hQ hP0 hQ0 hMP hMQ hPQ hnegative
  obtain ⟨δT, hδT, hT⟩ := c2LinearRepair_uniform_target hread0 hΔat hΔ0 hsrc0
  have htarget : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      c2LinearRepairRead e R Δ a b s t ∈ e.target := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδT] with s hs
    exact hT s (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hreadA : ContinuousAt (fun s : ℝ => e (R s a)) 0 :=
    (hread0 a ha).comp_of_eq
      (show ContinuousAt (fun s : ℝ => (s, a)) 0 from
        continuousAt_id.prodMk continuousAt_const) rfl
  have hvelA : ContinuousAt (fun s : ℝ => v s a) 0 :=
    (hvel0 a ha).comp_of_eq
      (show ContinuousAt (fun s : ℝ => (s, a)) 0 from
        continuousAt_id.prodMk continuousAt_const) rfl
  have hstart := c2LinearRepair_start_future_pair_eventually S he
    (R := R) (v := fun s => v s a) (Δ := Δ) (a := a) (b := b)
    hreadA hvelA hΔat hΔ0 (hsrc0 a ha) hfuture0
  have hL0 : L 0 a ∈ e.source := by rw [hjoin0]; exact hsrc0 a ha
  have hLsource : ∀ᶠ s in 𝓝 (0 : ℝ), L s a ∈ e.source :=
    hLcont.preimage_mem_nhds (e.open_source.mem_nhds hL0)
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < ρ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with s hs
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs
  have hall : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 →
      S.TLPiece (c2LinearRepair e R Δ a b s) a b ∧
      c2LinearRepair e R Δ a b s a = L s a ∧ c2LinearRepair e R Δ a b s b = R s b ∧
      ∀ t ∈ Icc a b,
        S.gA (c2LinearRepair e R Δ a b s) (vel (c2LinearRepair e R Δ a b s))
          (vel (c2LinearRepair e R Δ a b s)) t ≤ -(η / 2) * s ^ 2 := by
    filter_upwards [hneg, htarget, hstart, hLsource, hsmall] with s hn ht hf hl hs
    intro hs0
    have hC1 : ∀ t ∈ Icc a b, C1CurveAt (E := E) (c2LinearRepair e R Δ a b s) t :=
      fun t htime => c2LinearRepair_c1CurveAt he (hc1 s hs t htime) (ht t htime)
    have hnegative' : ∀ t ∈ Icc a b,
        S.gA (c2LinearRepair e R Δ a b s) (vel (c2LinearRepair e R Δ a b s))
          (vel (c2LinearRepair e R Δ a b s)) t < 0 := by
      intro t htime
      rw [c2LinearRepair_density S he (hderiv s hs t htime) (ht t htime)]
      exact (hn t htime).2 hs0
    have hfuture := c2LinearRepair_future_of_chart_pair S he (hderiv s hs a ha)
      (ht a ha) ((hn a ha).2 hs0) hf.2
    refine ⟨c2_tlPiece_of_c1_density_start S hab hC1 hnegative' hfuture, ?_,
      c2LinearRepair_right (hsrc s hs b hb), ?_⟩
    · rw [hΔeq]
      exact c2LinearRepair_left hab hl
    · intro t htime
      rw [c2LinearRepair_density S he (hderiv s hs t htime) (ht t htime)]
      exact (hn t htime).1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hall
  refine ⟨min δ ρ, lt_min hδ hρ, min_le_right _ _, fun s hs0 hs => ?_⟩
  exact hball (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      lt_of_lt_of_le hs (min_le_left δ ρ)) hs0

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.__p2m_sourceProof_4222e20fe3008e66) := @SingularityLab.Geometry.__p2m_sourceProof_4222e20fe3008e66
