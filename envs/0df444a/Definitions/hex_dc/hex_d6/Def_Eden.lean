-- Prove2me | Definitions.hex_dc.hex_d6.Def_Eden
-- name    : Eden
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T15:05:06.001161+00:00
-- url     : https://prove2.me/theorems/dcd61d1d-50d7-4f10-9db7-04712ff7e522
-- title:
--   Eden
-- statement:
--   Definitions and structural lemmas for Eden, from Matthew J. Colbrook (MColbrook/Eden_conjecture; see pinned Apache-2.0 LICENSE, NOTICE.md, and formalization.yaml)'s pinned Counterexample to the unrestricted form of Eden's conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden.lean

import Definitions.hex_64.hex_40.Def_Eden_Algebra
import Definitions.hex_4d.hex_4b.Def_Eden_ScalarFlow
import Definitions.hex_d2.hex_59.Def_Eden_ScalarCalculus
import Definitions.hex_d9.hex_5a.Def_Eden_PlanarFlow
import Definitions.hex_b3.hex_52.Def_Eden_Evolution
import Definitions.hex_62.hex_d6.Def_Eden_Uniqueness
import Definitions.hex_a0.hex_dd.Def_Eden_InitialDerivative
import Definitions.hex_53.hex_29.Def_Eden_CartesianDerivative
import Definitions.hex_a7.hex_c9.Def_Eden_GrowthRates
import Definitions.hex_29.hex_a1.Def_Eden_OrthogonalFrames
import Definitions.hex_67.hex_18.Def_Eden_DerivativeFrames
import Definitions.hex_46.hex_26.Def_Eden_DerivativeDecomposition
import Definitions.hex_48.hex_d5.Def_Eden_SingularValues
import Definitions.hex_72.hex_51.Def_Eden_StationaryFactors
import Definitions.hex_51.hex_0c.Def_Eden_RadialDynamics
import Definitions.hex_df.hex_a5.Def_Eden_InvariantSets
import Definitions.hex_6e.hex_23.Def_Eden_StrictInvariance
import Definitions.hex_38.hex_fd.Def_Eden_FactorBounds
import Definitions.hex_d2.hex_97.Def_Eden_VolumeGrowth
import Definitions.hex_15.hex_f2.Def_Eden_PhysicalRadius
import Definitions.hex_d1.hex_f2.Def_Eden_AttractorDistance
import Definitions.hex_ef.hex_60.Def_Eden_UniformAttraction
import Definitions.hex_08.hex_af.Def_Eden_CompleteTrajectories
import Definitions.hex_e3.hex_d5.Def_Eden_SingularValueFunction
import Definitions.hex_ec.hex_e9.Def_Eden_FiniteTimeDimension
import Definitions.hex_7d.hex_85.Def_Eden_OrderedStationarySpectrum
import Definitions.hex_59.hex_1b.Def_Eden_RealTimeAverages
import Definitions.hex_02.hex_44.Def_Eden_FactorLimits
import Definitions.hex_df.hex_b8.Def_Eden_Sorting
import Definitions.hex_75.hex_29.Def_Eden_LyapunovExponents
import Definitions.hex_32.hex_3a.Def_Eden_KaplanYorke
import Definitions.hex_3a.hex_bc.Def_Eden_SpectrumTable
import Definitions.hex_60.hex_65.Def_Eden_DimensionTable
import Definitions.hex_22.hex_5d.Def_Eden_LogarithmicInterpolation
import Definitions.hex_cd.hex_14.Def_Eden_InterpolationSign
import Definitions.hex_3f.hex_e1.Def_Eden_FiniteTimeKaplanYorke
import Definitions.hex_05.hex_f8.Def_Eden_DimensionConvergenceCriteria
import Definitions.hex_04.hex_c5.Def_Eden_NeutralDimensionBounds
import Definitions.hex_1a.hex_e2.Def_Eden_LimitingInterpolation
import Definitions.hex_42.hex_5b.Def_Eden_DimensionConvergence
import Definitions.hex_50.hex_28.Def_Eden_EventualDimensionFormulas
import Definitions.hex_93.hex_97.Def_Eden_RadialReturns
import Definitions.hex_bd.hex_f6.Def_Eden_RotationReturns
import Definitions.hex_f4.hex_bf.Def_Eden_PeriodicSets
import Definitions.hex_88.hex_f2.Def_Eden_CircleOrbits
import Definitions.hex_10.hex_5f.Def_Eden_PeriodicOrbits
import Definitions.hex_6a.hex_e8.Def_Eden_PeriodicDimensions
import Definitions.hex_50.hex_ea.Def_Eden_PeriodicGap
import Definitions.hex_e2.hex_99.Def_Eden_TorusAngles
import Definitions.hex_bc.hex_e1.Def_Eden_VectorFieldDerivative
import Definitions.hex_ff.hex_f4.Def_Eden_Divergence
import Definitions.hex_bc.hex_e8.Def_Eden_PlanarVectorField
import Definitions.hex_12.hex_e3.Def_Eden_PolynomialVectorField
import Definitions.hex_e0.hex_83.Def_Eden_JointSmoothness
import Definitions.hex_f0.hex_96.Def_Eden_RadialQualitative
import Definitions.hex_0d.hex_e4.Def_Eden_AngularLifts
import Definitions.hex_98.hex_10.Def_Eden_VolumeConsequences
import Definitions.hex_e1.hex_3e.Def_Eden_PlanarDerivative
import Definitions.hex_54.hex_93.Def_Eden_PlanarSingularValues
import Definitions.hex_ea.hex_b4.Def_Eden_PlanarMovingFrame
import Definitions.hex_5e.hex_29.Def_Eden_ExteriorGeometry
import Definitions.hex_91.hex_84.Def_Eden_LogarithmicSums
import Definitions.hex_59.hex_1e.Def_Eden_ExteriorLimits
import Definitions.hex_63.hex_92.Def_Eden_SelectedSums
import Definitions.hex_e4.hex_f3.Def_Eden_ExteriorMaximalGrowth
import Definitions.hex_13.hex_02.Def_Eden_ExponentSums
import Definitions.hex_4e.hex_df.Def_Eden_CommonIndex
import Definitions.hex_2e.hex_32.Def_Eden_CommonIndexPeriodic
import Definitions.hex_75.hex_6e.Def_Eden_Nontransitivity
import Definitions.hex_50.hex_86.Def_Eden_SelectedProducts
import Definitions.hex_b7.hex_c3.Def_Eden_ExteriorOperatorNorm
import Definitions.hex_e9.hex_0e.Def_Eden_ExteriorGram
import Definitions.hex_22.hex_18.Def_Eden_ExteriorSingularValues
import Definitions.hex_ea.hex_b4.Def_Eden_ExteriorCocycle
import Definitions.hex_b9.hex_ca.Def_Eden_IntegerGrowthBounds
import Definitions.hex_f5.hex_c0.Def_Eden_GlobalGrowth
import Definitions.hex_23.hex_35.Def_Eden_RealSubadditive
import Definitions.hex_75.hex_89.Def_Eden_GlobalGrowthLimits
import Definitions.hex_a5.hex_7a.Def_Eden_ExactGlobalGrowth
import Definitions.hex_1a.hex_8b.Def_Eden_GlobalGrowthDimension
import Definitions.hex_c6.hex_d1.Def_Eden_HausdorffGeometry
import Definitions.hex_b5.hex_69.Def_Eden_HausdorffDimensions
import Definitions.hex_7d.hex_ee.Def_Eden_TorusDirections
import Definitions.hex_bf.hex_e4.Def_Eden_TorusRecurrence
import Definitions.hex_ff.hex_cf.Def_Eden_FrequencyEvolution
import Definitions.hex_1c.hex_00.Def_Eden_FrequencyUniqueness
import Definitions.hex_f6.hex_c8.Def_Eden_FrequencyRotation
import Definitions.hex_df.hex_1d.Def_Eden_FrequencyAttractor
import Definitions.hex_26.hex_bd.Def_Eden_FrequencySingularValues
import Definitions.hex_a7.hex_e9.Def_Eden_FrequencyDimensions
import Definitions.hex_8e.hex_07.Def_Eden_RationalFrequency
import Definitions.hex_5f.hex_35.Def_Eden_InstabilityGeometry
import Definitions.hex_16.hex_78.Def_Eden_NonlinearInstability
import Definitions.hex_fd.hex_e2.Def_Eden_PeriodicGlobalGrowth
import Definitions.hex_fc.hex_7b.Def_Eden_PeriodicGlobalDimension
import Definitions.hex_a7.hex_dd.Def_Eden_InterpolationConcavity
set_option autoImplicit true


