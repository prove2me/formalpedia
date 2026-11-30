-- Prove2me | solution 1 for CountingMatroid.Analysis.SuccessfulPrefixAbortBound.conditional_successful_prefix_abort_mass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-24T16:57:09.574994+00:00
-- url     : https://prove2.me/submissions/9b144378-4825-458b-8632-981fa1490f87

import Definitions.hex_23.hex_3c.Def_CountingMatroidSupport_Computation_Charged
import Definitions.hex_88.hex_78.Def_CountingMatroidSupport_Computation_Charged_Extension1
import Definitions.hex_43.hex_3e.Def_CountingMatroidSupport_Computation_Charged_Extension2
import Definitions.hex_30.hex_6e.Def_CountingMatroidSupport_Computation_Cost
import Definitions.hex_64.hex_e9.Def_CountingMatroidSupport_Computation_Cost_Extension1
import Definitions.hex_f2.hex_92.Def_CountingMatroidSupport_Computation_Dict
import Definitions.hex_5d.hex_5e.Def_CountingMatroidSupport_Computation_Heap
import Definitions.hex_b3.hex_8b.Def_CountingMatroidSupport_Computation_Machine
import Definitions.hex_c9.hex_4f.Def_CountingMatroidSupport_Computation_Machine_Extension1
import Definitions.hex_8a.hex_b6.Def_CountingMatroidSupport_Computation_Num
import Definitions.hex_5a.hex_35.Def_CountingMatroidSupport_Computation_Queue
import Definitions.hex_e3.hex_9d.Def_CountingMatroidSupport_Computation_Rand
import Definitions.hex_62.hex_f7.Def_CountingMatroidSupport_Computation_Roster
import Definitions.hex_66.hex_af.Def_CountingMatroidSupport_Computation_Slot
import Definitions.hex_63.hex_ed.Def_CountingMatroidSupport_Computation_Space
import Definitions.hex_92.hex_04.Def_CountingMatroidSupport_Computation_Std
import Definitions.hex_ce.hex_ee.Def_CountingMatroidSupport_MarkovChains_Chains_Metropolis
import Definitions.hex_c9.hex_80.Def_CountingMatroidSupport_MarkovChains_Techniques_Dirichlet
import Definitions.hex_a2.hex_52.Def_CountingMatroidSupport_MarkovChains_Techniques_HittingTime
import Definitions.hex_21.hex_46.Def_CountingMatroidSupport_MarkovChains_Techniques_PotentialDecay
import Definitions.hex_15.hex_52.Def_CountingMatroidSupport_MarkovChains_Techniques_SpectralGap
import Definitions.hex_89.hex_55.Def_CountingMatroidSupport_Probability_Bilinear
import Definitions.hex_72.hex_4d.Def_CountingMatroidSupport_Probability_FinDist
import Definitions.hex_97.hex_b0.Def_CountingMatroidSupport_Probability_FinDistFunctional
import Definitions.hex_94.hex_bb.Def_CountingMatroid_Analysis_AnnealingPartitionDrift
import Definitions.hex_cf.hex_66.Def_CountingMatroid_Analysis_BalancedCliqueFlow
import Definitions.hex_30.hex_e3.Def_CountingMatroid_Analysis_BoundedRunPhase
import Definitions.hex_47.hex_3d.Def_CountingMatroid_Analysis_BoundedRunPhaseHistory
import Definitions.hex_a6.hex_70.Def_CountingMatroid_Analysis_BoundedRunPhaseWork
import Definitions.hex_71.hex_b7.Def_CountingMatroid_Analysis_BoundedUniformAbortMass
import Definitions.hex_00.hex_ef.Def_CountingMatroid_Analysis_BoundedUniformReplay
import Definitions.hex_de.hex_25.Def_CountingMatroid_Analysis_CappedRestartFinalTraceDomination
import Definitions.hex_0d.hex_6c.Def_CountingMatroid_Analysis_CappedReturnSubstationary
import Definitions.hex_4a.hex_42.Def_CountingMatroid_Analysis_CappedTraceIterationSubkernel
import Definitions.hex_75.hex_c1.Def_CountingMatroid_Analysis_CappedTraceReturnSubkernel
import Definitions.hex_9b.hex_73.Def_CountingMatroid_Analysis_ChainDrawSiteReplay
import Definitions.hex_17.hex_cf.Def_CountingMatroid_Analysis_ChainStepIntervalReplay
import Definitions.hex_b6.hex_b6.Def_CountingMatroid_Analysis_ConditionalDefectCoefficients
import Definitions.hex_0e.hex_95.Def_CountingMatroid_Analysis_ConditionalDefectExtractionCoefficients
import Definitions.hex_d9.hex_f2.Def_CountingMatroid_Analysis_ConditionalDefectQuadratics
import Definitions.hex_2a.hex_4b.Def_CountingMatroid_Analysis_ConditionalObservationAbortMass
import Definitions.hex_81.hex_f0.Def_CountingMatroid_Analysis_ConditionalSelectedStateSum
import Definitions.hex_7b.hex_1b.Def_CountingMatroid_Analysis_ConditionalTransversalSlots
import Definitions.hex_c6.hex_e0.Def_CountingMatroid_Analysis_ConditionalTransversalSplitTransport
import Definitions.hex_3d.hex_2e.Def_CountingMatroid_Analysis_ConditionalVarianceTree
import Definitions.hex_e1.hex_1f.Def_CountingMatroid_Analysis_CoveredChainIndexedSubkernel
import Definitions.hex_19.hex_ab.Def_CountingMatroid_Analysis_CoveredChainStepSubkernel
import Definitions.hex_b8.hex_d3.Def_CountingMatroid_Analysis_CubicTensorContraction
import Definitions.hex_fe.hex_73.Def_CountingMatroid_Analysis_DefectPartitionPositive
import Definitions.hex_d0.hex_d4.Def_CountingMatroid_Analysis_DefectPartitionQuadraticConstruction
import Definitions.hex_40.hex_28.Def_CountingMatroid_Analysis_DefectSlotConservation
import Definitions.hex_2e.hex_79.Def_CountingMatroid_Analysis_DefectSlotSplitSignature
import Definitions.hex_66.hex_41.Def_CountingMatroid_Analysis_DisjointFlowSum
import Definitions.hex_9b.hex_1b.Def_CountingMatroid_Analysis_EmbeddedFlow
import Definitions.hex_5e.hex_97.Def_CountingMatroid_Analysis_EmpiricalPhaseCertificate
import Definitions.hex_e9.hex_97.Def_CountingMatroid_Analysis_EstimateMedianResource
import Definitions.hex_af.hex_09.Def_CountingMatroid_Analysis_ExchangeFlowEnergy
import Definitions.hex_da.hex_a5.Def_CountingMatroid_Analysis_FinishPhaseEmpiricalUpdate
import Definitions.hex_6b.hex_08.Def_CountingMatroid_Analysis_FinishPhaseWork
import Definitions.hex_2c.hex_78.Def_CountingMatroid_Analysis_FiniteStoppedFiberMass
import Definitions.hex_ab.hex_ec.Def_CountingMatroid_Analysis_FiniteSuffixDrawAbortMass
import Definitions.hex_73.hex_0c.Def_CountingMatroid_Analysis_FirstPhaseFailure
import Definitions.hex_e5.hex_43.Def_CountingMatroid_Analysis_IdealExchangeChain
import Definitions.hex_b3.hex_06.Def_CountingMatroid_Analysis_InitialMultipliersGood
import Definitions.hex_ff.hex_0f.Def_CountingMatroid_Analysis_LeafCliqueFlow
import Definitions.hex_87.hex_3b.Def_CountingMatroid_Analysis_LorentzianDirectionalSignature
import Definitions.hex_eb.hex_88.Def_CountingMatroid_Analysis_ObservableProjection
import Definitions.hex_40.hex_f0.Def_CountingMatroid_Analysis_ObservableVarianceDecomposition
import Definitions.hex_0e.hex_d5.Def_CountingMatroid_Analysis_ObservationRoundDrawSiteCovered
import Definitions.hex_41.hex_6b.Def_CountingMatroid_Analysis_ObservationRoundDrawSites
import Definitions.hex_95.hex_a7.Def_CountingMatroid_Analysis_ObservePhaseWork
import Definitions.hex_71.hex_c2.Def_CountingMatroid_Analysis_OmittedRankWeightPolynomial
import Definitions.hex_36.hex_8e.Def_CountingMatroid_Analysis_OmittedSlotCoefficientFormula
import Definitions.hex_dd.hex_c2.Def_CountingMatroid_Analysis_OmittedSlotQuadratic
import Definitions.hex_11.hex_8d.Def_CountingMatroid_Analysis_OmittedTutteNormalization
import Definitions.hex_17.hex_53.Def_CountingMatroid_Analysis_PhaseChainWork
import Definitions.hex_47.hex_42.Def_CountingMatroid_Analysis_PhaseMeanCertificate
import Definitions.hex_b9.hex_cb.Def_CountingMatroid_Analysis_PhaseObservationExperiment
import Definitions.hex_b9.hex_5e.Def_CountingMatroid_Analysis_PhaseResourcePrimitives
import Definitions.hex_71.hex_0a.Def_CountingMatroid_Analysis_PositiveTimeTraceChain
import Definitions.hex_07.hex_81.Def_CountingMatroid_Analysis_PositiveTimeTraceHarmonic
import Definitions.hex_47.hex_61.Def_CountingMatroid_Analysis_PositiveTimeTraceKernel
import Definitions.hex_99.hex_a6.Def_CountingMatroid_Analysis_ProgramExchangeAcceptanceSubkernel
import Definitions.hex_99.hex_5e.Def_CountingMatroid_Analysis_QuadraticNonpositiveHyperplane
import Definitions.hex_69.hex_fb.Def_CountingMatroid_Analysis_RankWeightQuadraticSignature
import Definitions.hex_9a.hex_a9.Def_CountingMatroid_Analysis_RankWeightSupportExchange
import Definitions.hex_2b.hex_5f.Def_CountingMatroid_Analysis_RationalAcceptanceSubkernel
import Definitions.hex_66.hex_01.Def_CountingMatroid_Analysis_RationalHeight
import Definitions.hex_0a.hex_60.Def_CountingMatroid_Analysis_RecordedObservationTrajectory
import Definitions.hex_80.hex_6e.Def_CountingMatroid_Analysis_RecordedTraceContinuationBound
import Definitions.hex_c6.hex_51.Def_CountingMatroid_Analysis_RelativeObservationBounds
import Definitions.hex_e1.hex_62.Def_CountingMatroid_Analysis_RestartAttemptAccounting
import Definitions.hex_78.hex_67.Def_CountingMatroid_Analysis_RestartAttemptBudget
import Definitions.hex_12.hex_66.Def_CountingMatroid_Analysis_RestartAttemptMoment
import Definitions.hex_15.hex_7f.Def_CountingMatroid_Analysis_RestartDrawProbe
import Definitions.hex_ab.hex_bb.Def_CountingMatroid_Analysis_RestartDrawProbeAbort
import Definitions.hex_51.hex_ac.Def_CountingMatroid_Analysis_RestartDrawProbeBitBound
import Definitions.hex_41.hex_f7.Def_CountingMatroid_Analysis_RestartDrawProbeCoverage
import Definitions.hex_d2.hex_2f.Def_CountingMatroid_Analysis_RestartDrawProbeReplay
import Definitions.hex_93.hex_77.Def_CountingMatroid_Analysis_RestartDrawProbeScanReplay
import Definitions.hex_f2.hex_76.Def_CountingMatroid_Analysis_RestartPhaseBitCoverage
import Definitions.hex_2a.hex_85.Def_CountingMatroid_Analysis_RestartReturnAbortAttribution
import Definitions.hex_1a.hex_b2.Def_CountingMatroid_Analysis_RestartStageAbortAttribution
import Definitions.hex_a0.hex_c5.Def_CountingMatroid_Analysis_RestartStageAttemptMean
import Definitions.hex_bf.hex_d0.Def_CountingMatroid_Analysis_RestartStageWarmStart
import Definitions.hex_82.hex_83.Def_CountingMatroid_Analysis_RestartSuffixMassDefinition
import Definitions.hex_a7.hex_ad.Def_CountingMatroid_Analysis_ReturnAttemptTail
import Definitions.hex_5c.hex_b1.Def_CountingMatroid_Analysis_ScheduleAbortBudget
import Definitions.hex_7f.hex_eb.Def_CountingMatroid_Analysis_ScheduleConfidence
import Definitions.hex_04.hex_d8.Def_CountingMatroid_Analysis_ScheduleDrawTrialsBridge
import Definitions.hex_4e.hex_02.Def_CountingMatroid_Analysis_ScheduleOpeningCost
import Definitions.hex_86.hex_25.Def_CountingMatroid_Analysis_ScheduleThermalSetupCost
import Definitions.hex_69.hex_3a.Def_CountingMatroid_Analysis_SelectedMetropolisKernel
import Definitions.hex_e3.hex_28.Def_CountingMatroid_Analysis_SelectedPairedBijection
import Definitions.hex_7f.hex_8f.Def_CountingMatroid_Analysis_SlotBlockSignature
import Definitions.hex_d5.hex_78.Def_CountingMatroid_Analysis_SlotDemandPairing
import Definitions.hex_51.hex_56.Def_CountingMatroid_Analysis_SlotDemandRecursion
import Definitions.hex_6c.hex_0f.Def_CountingMatroid_Analysis_SlotTransportFlow
import Definitions.hex_f5.hex_ec.Def_CountingMatroid_Analysis_SquarefreeCoordinateHessian
import Definitions.hex_62.hex_59.Def_CountingMatroid_Analysis_StationaryMeanIdentities
import Definitions.hex_61.hex_2b.Def_CountingMatroid_Analysis_StationaryMeanLowerBound
import Definitions.hex_e9.hex_37.Def_CountingMatroid_Analysis_StationaryObservableMSE
import Definitions.hex_f4.hex_4b.Def_CountingMatroid_Analysis_StationaryPathMoment
import Definitions.hex_f7.hex_03.Def_CountingMatroid_Analysis_StationaryReturnOccupation
import Definitions.hex_f6.hex_c4.Def_CountingMatroid_Analysis_StoppedDrawHistory
import Definitions.hex_c6.hex_3c.Def_CountingMatroid_Analysis_ThreePairSignatureSchur
import Definitions.hex_5a.hex_16.Def_CountingMatroid_Analysis_TransversalClassPartition
import Definitions.hex_4e.hex_0d.Def_CountingMatroid_Analysis_TransversalEventMean
import Definitions.hex_b3.hex_3d.Def_CountingMatroid_Analysis_TransversalPartition
import Definitions.hex_80.hex_b6.Def_CountingMatroid_Analysis_TransversalProjection
import Definitions.hex_fe.hex_21.Def_CountingMatroid_Analysis_TransversalTraceSpectralGap
import Definitions.hex_15.hex_be.Def_CountingMatroid_Analysis_TwoPairSignatureBound
import Definitions.hex_b8.hex_6f.Def_CountingMatroid_Interface_Pseudocode
import Definitions.hex_a5.hex_3f.Def_CountingMatroid_Interface_Pseudocode_Extension1
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_a8.hex_2c.Def_CountingMatroid_Model_Run
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Data.BitVec
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Theorems.hex_a6.hex_35.Thm_CountingMatroid_Analysis_ConditionalObservationAbortMass_conditional_observation_abort_mass
import Theorems.hex_6a.hex_54.Thm_CountingMatroid_Analysis_ConditionalRestartAbortMass_conditional_restart_abort_mass
import Theorems.hex_0d.hex_3d.Thm_CountingMatroid_Analysis_ScheduleAbortBudget_least_draw_trials_threshold
import Theorems.hex_a2.hex_89.Thm_CountingMatroid_Analysis_SuccessfulPrefixAbortBound_observation_failure_cases

namespace CountingMatroid.Interface
end CountingMatroid.Interface
namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace Arlib
end Arlib
namespace CountingMatroid.Analysis.SuccessfulPrefixAbortBound
end CountingMatroid.Analysis.SuccessfulPrefixAbortBound
namespace CountingMatroid.Analysis.ObservationRoundDrawCover
end CountingMatroid.Analysis.ObservationRoundDrawCover
namespace CountingMatroid.Analysis.RestartPhaseIntervalReplay
end CountingMatroid.Analysis.RestartPhaseIntervalReplay
namespace CountingMatroid.Analysis.InitialRestartLaw
end CountingMatroid.Analysis.InitialRestartLaw
namespace CountingMatroid.Analysis.TransversalRankBridge
end CountingMatroid.Analysis.TransversalRankBridge
namespace CountingMatroid.Analysis.GreedyRankCorrect
end CountingMatroid.Analysis.GreedyRankCorrect
namespace CountingMatroid.Analysis.TraceReturnIntervalReplay
end CountingMatroid.Analysis.TraceReturnIntervalReplay
namespace CountingMatroid.Analysis.ObservePhaseIntervalReplay
end CountingMatroid.Analysis.ObservePhaseIntervalReplay
namespace CountingMatroid.Analysis.BoundedRunResourceEnvelope
end CountingMatroid.Analysis.BoundedRunResourceEnvelope
namespace CountingMatroid.Analysis.BoundedRunOtherSteps
end CountingMatroid.Analysis.BoundedRunOtherSteps
namespace CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
end CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
namespace CountingMatroid.Analysis.LeastHalvingsCost
end CountingMatroid.Analysis.LeastHalvingsCost
namespace CountingMatroid.Analysis
end CountingMatroid.Analysis
namespace CountingMatroid.Analysis.RestartPhaseWork
end CountingMatroid.Analysis.RestartPhaseWork
namespace CountingMatroid.Analysis.BoundedRunPhase
end CountingMatroid.Analysis.BoundedRunPhase
namespace CountingMatroid.Analysis.FinishPhaseWeightsSize
end CountingMatroid.Analysis.FinishPhaseWeightsSize
namespace CountingMatroid.Analysis.BoundedRunOracleCalls
end CountingMatroid.Analysis.BoundedRunOracleCalls
namespace CountingMatroid.Analysis.ResourceBound
end CountingMatroid.Analysis.ResourceBound
namespace CountingMatroid.Analysis.FiniteTapePrefixBound
end CountingMatroid.Analysis.FiniteTapePrefixBound
namespace CountingMatroid.Analysis.FiniteObservationMarkov
end CountingMatroid.Analysis.FiniteObservationMarkov
namespace CountingMatroid.Analysis.StoppingDrawPrefixCover
end CountingMatroid.Analysis.StoppingDrawPrefixCover
namespace CountingMatroid.Analysis.PhaseBitCursorBound
end CountingMatroid.Analysis.PhaseBitCursorBound
namespace CountingMatroid.Analysis.PhaseHistoryMultiplierLength
end CountingMatroid.Analysis.PhaseHistoryMultiplierLength
namespace CountingMatroid.Analysis.ChainStepBitBound
end CountingMatroid.Analysis.ChainStepBitBound
namespace CountingMatroid.Analysis.ObservationRoundDrawSites
end CountingMatroid.Analysis.ObservationRoundDrawSites
namespace CountingMatroid.Analysis.ClassifiedStateSelection
end CountingMatroid.Analysis.ClassifiedStateSelection
namespace CountingMatroid.Analysis.SuccessfulPhaseReplay
end CountingMatroid.Analysis.SuccessfulPhaseReplay
namespace CountingMatroid.Analysis.SinglePhaseIntervalReplay
end CountingMatroid.Analysis.SinglePhaseIntervalReplay
namespace CountingMatroid.Analysis.ChainStepNoninvalid
end CountingMatroid.Analysis.ChainStepNoninvalid
namespace CountingMatroid.Analysis.RestartPhaseTransversal
end CountingMatroid.Analysis.RestartPhaseTransversal
namespace CountingMatroid.Analysis.ScheduleResourceEnvelope
end CountingMatroid.Analysis.ScheduleResourceEnvelope
namespace CountingMatroid.Analysis.ScheduleCostEnvelope
end CountingMatroid.Analysis.ScheduleCostEnvelope
namespace CountingMatroid.Analysis.ScheduleValueEnvelope
end CountingMatroid.Analysis.ScheduleValueEnvelope
namespace CountingMatroid.Analysis.ConditionalRestartAbortMass
end CountingMatroid.Analysis.ConditionalRestartAbortMass
namespace CountingMatroid.Analysis.RestartCostDrawCover
end CountingMatroid.Analysis.RestartCostDrawCover
namespace CountingMatroid.Analysis.RestartAttemptDrawCover
end CountingMatroid.Analysis.RestartAttemptDrawCover
namespace CountingMatroid.Analysis.RestartAttemptDrawSites
end CountingMatroid.Analysis.RestartAttemptDrawSites
namespace CountingMatroid.Analysis.ConditionalLeafClassifier
end CountingMatroid.Analysis.ConditionalLeafClassifier
namespace CountingMatroid.Analysis.SlotOmissionPatternCharacterization
end CountingMatroid.Analysis.SlotOmissionPatternCharacterization
namespace CountingMatroid.Analysis.TwoLabelDerivativeNilpotence
end CountingMatroid.Analysis.TwoLabelDerivativeNilpotence
namespace CountingMatroid.Analysis.MixedDirectionalRankWeightSignature
end CountingMatroid.Analysis.MixedDirectionalRankWeightSignature
namespace CountingMatroid.Analysis.RankWeightCoordinateLorentzian
end CountingMatroid.Analysis.RankWeightCoordinateLorentzian
namespace CountingMatroid.Analysis.RankWeightCoordinateSignature
end CountingMatroid.Analysis.RankWeightCoordinateSignature
namespace CountingMatroid.Analysis.RankWeightResidualSignature
end CountingMatroid.Analysis.RankWeightResidualSignature
namespace CountingMatroid.Analysis.RankWeightClosurePair
end CountingMatroid.Analysis.RankWeightClosurePair
namespace CountingMatroid.Analysis.ClosureClassQuadraticBound
end CountingMatroid.Analysis.ClosureClassQuadraticBound
namespace CountingMatroid.Analysis.SquarefreeFullDerivative
end CountingMatroid.Analysis.SquarefreeFullDerivative
namespace CountingMatroid.Analysis.BinaryRankWeightSignature
end CountingMatroid.Analysis.BinaryRankWeightSignature
namespace CountingMatroid.Analysis.CubicDirectionalSignature
end CountingMatroid.Analysis.CubicDirectionalSignature
namespace CountingMatroid.Analysis.CubicTensorRayleighContraction
end CountingMatroid.Analysis.CubicTensorRayleighContraction
namespace CountingMatroid.Analysis.NonnegativeContractionLimit
end CountingMatroid.Analysis.NonnegativeContractionLimit
namespace CountingMatroid.Analysis.QuadraticHyperplanePointwiseLimit
end CountingMatroid.Analysis.QuadraticHyperplanePointwiseLimit
namespace CountingMatroid.Analysis.ConnectedRayleighHyperplane
end CountingMatroid.Analysis.ConnectedRayleighHyperplane
namespace CountingMatroid.Analysis.ConnectedNormalizedRayleigh
end CountingMatroid.Analysis.ConnectedNormalizedRayleigh
namespace CountingMatroid.Analysis.ConnectedLaplacianKernel
end CountingMatroid.Analysis.ConnectedLaplacianKernel
namespace CountingMatroid.Analysis.RayleighFixedKernel
end CountingMatroid.Analysis.RayleighFixedKernel
namespace CountingMatroid.Analysis.QuadraticSignatureHyperplane
end CountingMatroid.Analysis.QuadraticSignatureHyperplane
namespace CountingMatroid.Analysis.CubicExchangeCut
end CountingMatroid.Analysis.CubicExchangeCut
namespace CountingMatroid.Analysis.CubicThirdDerivativeSupport
end CountingMatroid.Analysis.CubicThirdDerivativeSupport
namespace CountingMatroid.Analysis.NonnegativeDirectionalMConvexSupport
end CountingMatroid.Analysis.NonnegativeDirectionalMConvexSupport
namespace CountingMatroid.Analysis.LinearSubstitutionHessian
end CountingMatroid.Analysis.LinearSubstitutionHessian
namespace CountingMatroid.Analysis.LinearPolynomialChainRule
end CountingMatroid.Analysis.LinearPolynomialChainRule
namespace CountingMatroid.Analysis.PairedRankValue
end CountingMatroid.Analysis.PairedRankValue
namespace CountingMatroid.Analysis.SignatureOrthogonalNonpositive
end CountingMatroid.Analysis.SignatureOrthogonalNonpositive
namespace CountingMatroid.Analysis.TypeMassLowerBounds
end CountingMatroid.Analysis.TypeMassLowerBounds
namespace CountingMatroid.Analysis.ExchangeProposalGeometry
end CountingMatroid.Analysis.ExchangeProposalGeometry
namespace CountingMatroid.Analysis.SlotLeafGeometry
end CountingMatroid.Analysis.SlotLeafGeometry
namespace CountingMatroid.Analysis.LeafExchangeProposal
end CountingMatroid.Analysis.LeafExchangeProposal
namespace CountingMatroid.Analysis.BalancedCliqueEnergy
end CountingMatroid.Analysis.BalancedCliqueEnergy
namespace CountingMatroid.Analysis.OnePairObservablePoincare
end CountingMatroid.Analysis.OnePairObservablePoincare
namespace Arlib.MarkovChains
end Arlib.MarkovChains
namespace Arlib.MarkovChains.FinChain
end Arlib.MarkovChains.FinChain
namespace Arlib.MarkovChains.FinKernel
end Arlib.MarkovChains.FinKernel
namespace Arlib.Probability
end Arlib.Probability
namespace Arlib.Probability.FinDist
end Arlib.Probability.FinDist
namespace Arlib.Probability.FinKernel
end Arlib.Probability.FinKernel
namespace CountingMatroid.Analysis.ScheduledTransversalTraceMixing
end CountingMatroid.Analysis.ScheduledTransversalTraceMixing
namespace CountingMatroid.Analysis.PositiveTimeTraceMixing
end CountingMatroid.Analysis.PositiveTimeTraceMixing
namespace CountingMatroid.Analysis.IdealChainNonnegDefinite
end CountingMatroid.Analysis.IdealChainNonnegDefinite
namespace CountingMatroid.Analysis.ObservablePoincare
end CountingMatroid.Analysis.ObservablePoincare
namespace CountingMatroid.Analysis.DefectMeanExchangeFlow
end CountingMatroid.Analysis.DefectMeanExchangeFlow
namespace CountingMatroid.Analysis.DefectTransportRaw
end CountingMatroid.Analysis.DefectTransportRaw
namespace CountingMatroid.Analysis.DefectLeafClassifier
end CountingMatroid.Analysis.DefectLeafClassifier
namespace CountingMatroid.Analysis.DefectSlotRoot
end CountingMatroid.Analysis.DefectSlotRoot
namespace CountingMatroid.Analysis.DefectSlotBudget
end CountingMatroid.Analysis.DefectSlotBudget
namespace CountingMatroid.Analysis.DefectSlotFutureBound
end CountingMatroid.Analysis.DefectSlotFutureBound
namespace CountingMatroid.Analysis.DefectTransportTwoPairs
end CountingMatroid.Analysis.DefectTransportTwoPairs
namespace CountingMatroid.Analysis.DefectPartitionTriangle
end CountingMatroid.Analysis.DefectPartitionTriangle
namespace CountingMatroid.Analysis.DefectPartitionQuadraticExtraction
end CountingMatroid.Analysis.DefectPartitionQuadraticExtraction
namespace CountingMatroid.Analysis.ConditionalOperationalCoefficients
end CountingMatroid.Analysis.ConditionalOperationalCoefficients
namespace CountingMatroid.Analysis.ConditionalOccupancyCoefficients
end CountingMatroid.Analysis.ConditionalOccupancyCoefficients
namespace CountingMatroid.Analysis.TransversalVarianceBound
end CountingMatroid.Analysis.TransversalVarianceBound
namespace CountingMatroid.Analysis.ConditionalDefectCoefficientBounds
end CountingMatroid.Analysis.ConditionalDefectCoefficientBounds
namespace CountingMatroid.Analysis.ObservableEnergyDual
end CountingMatroid.Analysis.ObservableEnergyDual
namespace CountingMatroid.Analysis.StationaryCovarianceSum
end CountingMatroid.Analysis.StationaryCovarianceSum
namespace CountingMatroid.Analysis.FinitePhaseEstimationBound
end CountingMatroid.Analysis.FinitePhaseEstimationBound
namespace CountingMatroid.Analysis.BoundedUniformSubkernel
end CountingMatroid.Analysis.BoundedUniformSubkernel
namespace CountingMatroid.Analysis.BoundedUniformSuccessWords
end CountingMatroid.Analysis.BoundedUniformSuccessWords
namespace CountingMatroid.Analysis.FiniteStoppedKernelBind
end CountingMatroid.Analysis.FiniteStoppedKernelBind
namespace CountingMatroid.Analysis.FinitePhaseExecutionAbort
end CountingMatroid.Analysis.FinitePhaseExecutionAbort
namespace CountingMatroid.Analysis.FiniteTapeFirstPhaseBound
end CountingMatroid.Analysis.FiniteTapeFirstPhaseBound
section


set_option autoImplicit false

/-!
The concrete doubling search meets the capped-draw probability threshold.
The schedule budget combines its per-phase draw terms with the restart-tail
term. These are deterministic numerical bounds; operational event bounds
are supplied separately by the conditional abort modules.
-/

namespace CountingMatroid.Analysis.ScheduleAbortBudget

open CountingMatroid.Model CountingMatroid.Model.Operations
open Arlib.Computation (Charged)









/-- INTERNAL: Numerical form of the per-phase restart and draw budget,
separated from schedule evaluation so arithmetic does not unfold the program.
TEXLINE: main.tex:1233-1239,1405-1421 -/
private theorem abort_budget_of_threshold (L B N D : ℕ)
    (hLnat : 0 < L) (ht : 32 * (3 * L * (B + N)) ≤ 2 ^ D) :
    (L : ℚ) / (100 * ((L : ℚ) + 1) ^ 2) +
      3 * (B : ℚ) * (1 / 2 : ℚ) ^ D +
      3 * (N : ℚ) * (1 / 2 : ℚ) ^ D ≤ 3 / (32 * ((L : ℚ) + 1)) := by
  have hL : (1 : ℚ) ≤ L := by exact_mod_cast hLnat
  have htq : 32 * (3 * (L : ℚ) * ((B : ℚ) + N)) ≤ (2 : ℚ) ^ D := by
    exact_mod_cast ht
  have hdraw : 3 * ((B : ℚ) + N) * (1 / 2 : ℚ) ^ D ≤
      1 / (16 * ((L : ℚ) + 1)) := by
    rw [div_pow, one_pow, mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hc : 16 * ((L : ℚ) + 1) ≤ 32 * L := by linarith
    calc
      _ ≤ (3 * ((B : ℚ) + N)) * (32 * L) := by
        exact mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ _ := by nlinarith [htq]
  have htail : (L : ℚ) / (100 * ((L : ℚ) + 1) ^ 2) ≤
      1 / (32 * ((L : ℚ) + 1)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg (L : ℚ)]
  calc
    _ = (L : ℚ) / (100 * ((L : ℚ) + 1) ^ 2) +
        3 * ((B : ℚ) + N) * (1 / 2 : ℚ) ^ D := by ring
    _ ≤ 1 / (32 * ((L : ℚ) + 1)) +
        1 / (16 * ((L : ℚ) + 1)) := add_le_add htail hdraw
    _ = _ := by field_simp; ring



/-- INTERNAL: Transfer a property of charged continuation values through a bind. -/
private theorem val_bind_property {α β : Type}
    (c : Charged Op Cell α) (f : α → Charged Op Cell β)
    (P : β → Prop) (h : ∀ x, P (f x).val) : P (c >>= f).val := by
  simpa only [Charged.val_bind] using h c.val

/-- INTERNAL: The final schedule operations store a sufficient draw-trial count. -/
private theorem schedule_tail_good (bε : ℕ) (rho : ℚ) (L : ℕ) (eta : ℚ)
    (tau restartCap observations : ℕ) (p : InputParams) :
    drawFieldsGood (do
      let attemptsAndObservations ← natAdd restartCap observations
      let threeL ← natMul 3 L
      let drawCalls ← natMul threeL attemptsAndObservations
      let drawTrials ← CountingMatroid.Program.leastDrawTrials drawCalls
      let bδ ← CountingMatroid.Program.leastHalvings p.δ
      let tenBδ ← natMul 10 bδ
      let repetitions ← successor tenBδ
      pure (AnnealingSchedule.mk bε rho L eta tau restartCap observations
        drawCalls drawTrials bδ repetitions) : Charged Op Cell AnnealingSchedule).val := by
  simp only [Charged.val_bind, Charged.val_pure, natAdd, natMul,
    Charged.val_op, drawFieldsGood]
  exact least_draw_trials_threshold _

/-- INTERNAL: The charged schedule satisfies its capped-draw threshold.
TEXLINE: main.tex:1405-1421 -/
theorem schedule_draw_threshold (n : ℕ) (p : InputParams) :
    let s := CountingMatroid.Interface.Pseudocode.setup n p
    32 * (3 * s.L * (s.restartCap + s.observations)) ≤ 2 ^ s.drawTrials := by
  change drawFieldsGood (CountingMatroid.Program.schedule n p).val
  unfold CountingMatroid.Program.schedule
  iterate 29
    apply val_bind_property
    intro
  exact schedule_tail_good _ _ _ _ _ _ _ p

/-- INTERNAL: A positive ground size gives a positive phase count.
TEXLINE: main.tex:1116-1126 -/
private theorem schedule_phase_count_pos (n : ℕ) (p : InputParams) (hn : 0 < n) :
    0 < (CountingMatroid.Interface.Pseudocode.setup n p).L := by
  have hLformula : (CountingMatroid.Interface.Pseudocode.setup n p).L =
      2 * n * (n + (CountingMatroid.Program.leastHalvings (p.ε / 10)).val) := by
    simp only [CountingMatroid.Interface.Pseudocode.setup,
      CountingMatroid.Program.schedule, Charged.val_bind, Charged.val_pure,
      natMul, natAdd, ratDiv, Charged.val_op, Charged.val_opMany]
  rw [hLformula]
  positivity

/-- INTERNAL: The schedule's restart-tail term and per-phase capped-draw
terms fit the conditional execution-abort budget. The extra factor two in
the draw budget covers `L + 1 ≤ 2L` for positive ground size.
TEXLINE: main.tex:1233-1239,1405-1421 -/
theorem schedule_abort_budget (n : ℕ) (p : InputParams) (hn : 0 < n) :
    let s := CountingMatroid.Interface.Pseudocode.setup n p
    (s.L : ℚ) / (100 * ((s.L : ℚ) + 1) ^ 2) +
      3 * (s.restartCap : ℚ) * (1 / 2 : ℚ) ^ s.drawTrials +
      3 * (s.observations : ℚ) * (1 / 2 : ℚ) ^ s.drawTrials ≤
        3 / (32 * ((s.L : ℚ) + 1)) := by
  exact abort_budget_of_threshold _ _ _ _ (schedule_phase_count_pos n p hn)
    (schedule_draw_threshold n p)

end CountingMatroid.Analysis.ScheduleAbortBudget

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r24 · proved · the actual capped doubling search meets `32*M ≤ 2^D`; positive phase count and the charged schedule tail give the combined `3/[32(L+1)]` abort budget. Direct field reduction was replaced by continuation-property propagation and separate numerical arithmetic.
-/

end
set_option autoImplicit false

/-!
The conditional execution-abort estimate needed for the lower-tail proof.
The completion-failure characterization and the finite union-bound assembly
are proved. The quantitative estimate uses the separate conditional restart
and observation abort bounds; their operational coupling proofs remain open
in their respective modules. All events retain the actual program outputs.
-/

namespace CountingMatroid.Analysis.SuccessfulPrefixAbortBound
end CountingMatroid.Analysis.SuccessfulPrefixAbortBound
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.SuccessfulPrefixAbortBound

open CountingMatroid.Model CountingMatroid.Program
open CountingMatroid.Analysis.PhaseObservationExperiment

/-- INTERNAL: Bound the abort mass after fixing a consumed prefix of a
successful history. This includes restart-cap exhaustion and all capped
rejection draws, with finite-block coverage proved as part of the estimate.
The draw budget is 1/[16(L+1)] and the restart-tail budget is 1/[32(L+1)].
TEXLINE: main.tex:1207-1239,1392-1421 -/
theorem solution (n r : ℕ)
    (M₁ M₂ : Matroid (Fin n)) (o₁ o₂ : IndependenceOracle n)
    (p : InputParams) (hn : 0 < n) (hfull : FullGround M₁ M₂)
    (hr : CommonRank r M₁ M₂) (h₁ : ExactOracle M₁ o₁)
    (h₂ : ExactOracle M₂ o₂) (hpositive : 0 < commonBaseCount M₁ M₂)
    (j : ℕ) (hj : j < (CountingMatroid.Interface.Pseudocode.setup n p).L)
    (pref : List Bool) (hprefix : SuccessfulPhasePrefix n r o₁ o₂ p j pref) :
    let s := CountingMatroid.Interface.Pseudocode.setup n p
    let t := CountingMatroid.Model.Run.blockLength n r p - pref.length
    (Set.ncard {suffix : List Bool | suffix.length = t ∧
      (∀ a < j, FirstPhaseFailure.CertifiedPhase r o₁ o₂
        (fun i => ((pref ++ suffix)[i]?).getD false) s a) ∧
      ¬ ObservationCompleted r o₁ o₂
        (fun i => ((pref ++ suffix)[i]?).getD false) s j} : ENNReal) *
      (1 / 2 : ENNReal) ^ t ≤ 3 / (32 * ((s.L : ENNReal) + 1)) := by
  classical
  let s := CountingMatroid.Interface.Pseudocode.setup n p
  let t := CountingMatroid.Model.Run.blockLength n r p - pref.length
  let tape := fun suffix : List Bool => fun i : ℕ => ((pref ++ suffix)[i]?).getD false
  let previous := fun suffix : List Bool =>
    ∀ a < j, FirstPhaseFailure.CertifiedPhase r o₁ o₂ (tape suffix) s a
  let restartBad : Set (List Bool) := {suffix | suffix.length = t ∧ previous suffix ∧
    ∃ current : AnnealingCursor n,
      BoundedRunPhaseHistory.phaseHistory r o₁ o₂ (tape suffix) s j = some current ∧
      (restartPhase r o₁ o₂ (tape suffix) s current.tables j current.bitCursor).val = none}
  let observationBad : Set (List Bool) := {suffix | suffix.length = t ∧ previous suffix ∧
    ∃ current : AnnealingCursor n,
      BoundedRunPhaseHistory.phaseHistory r o₁ o₂ (tape suffix) s j = some current ∧
      ∃ start, (restartPhase r o₁ o₂ (tape suffix) s current.tables j
        current.bitCursor).val = some start ∧
        (observePhase r o₁ o₂ (tape suffix) s (s.ρ ^ j)
          current.currentWeights start).val = none}
  let bad : Set (List Bool) := {suffix | suffix.length = t ∧ previous suffix ∧
    ¬ ObservationCompleted r o₁ o₂ (tape suffix) s j}
  have hcover : bad ⊆ restartBad ∪ observationBad := by
    intro suffix hsuffix
    obtain ⟨current, hh, hf⟩ := observation_failure_cases r o₁ o₂ p hn
      (tape suffix) j hj hsuffix.2.1 hsuffix.2.2
    rcases hf with hr | ⟨start, hr, ho⟩
    · exact Or.inl ⟨hsuffix.1, hsuffix.2.1, current, hh, hr⟩
    · exact Or.inr ⟨hsuffix.1, hsuffix.2.1, current, hh, start, hr, ho⟩
  have hrfinite : restartBad.Finite :=
    (List.finite_length_eq Bool t).subset (fun _ h => h.1)
  have hofinite : observationBad.Finite :=
    (List.finite_length_eq Bool t).subset (fun _ h => h.1)
  have hcard : bad.ncard ≤ restartBad.ncard + observationBad.ncard :=
    (Set.ncard_le_ncard hcover (hrfinite.union hofinite)).trans
      (Set.ncard_union_le restartBad observationBad)
  have hrmass := ConditionalRestartAbortMass.conditional_restart_abort_mass
    n r M₁ M₂ o₁ o₂ p hn hfull hr h₁ h₂ hpositive j hj pref hprefix
  have homass := ConditionalObservationAbortMass.conditional_observation_abort_mass
    n r M₁ M₂ o₁ o₂ p hn hfull hr h₁ h₂ hpositive j hj pref hprefix
  change (restartBad.ncard : ENNReal) * (1 / 2 : ENNReal) ^ t ≤ _ at hrmass
  change (observationBad.ncard : ENNReal) * (1 / 2 : ENNReal) ^ t ≤ _ at homass
  change (bad.ncard : ENNReal) * (1 / 2 : ENNReal) ^ t ≤ _
  calc
    _ ≤ ((restartBad.ncard + observationBad.ncard : ℕ) : ENNReal) *
        (1 / 2 : ENNReal) ^ t := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) bot_le
    _ = (restartBad.ncard : ENNReal) * (1 / 2 : ENNReal) ^ t +
        (observationBad.ncard : ENNReal) * (1 / 2 : ENNReal) ^ t := by
      rw [Nat.cast_add, add_mul]
    _ ≤ ENNReal.ofReal (((s.L : ℚ) / (100 * ((s.L : ℚ) + 1) ^ 2) +
        3 * (s.restartCap : ℚ) * (1 / 2 : ℚ) ^ s.drawTrials : ℚ) : ℝ) +
        ENNReal.ofReal ((3 * (s.observations : ℚ) *
          (1 / 2 : ℚ) ^ s.drawTrials : ℚ) : ℝ) := add_le_add hrmass homass
    _ = ENNReal.ofReal (((s.L : ℚ) / (100 * ((s.L : ℚ) + 1) ^ 2) +
        3 * (s.restartCap : ℚ) * (1 / 2 : ℚ) ^ s.drawTrials +
        3 * (s.observations : ℚ) * (1 / 2 : ℚ) ^ s.drawTrials : ℚ) : ℝ) := by
      conv_rhs => rw [Rat.cast_add]
      exact (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ((3 / (32 * ((s.L : ℚ) + 1)) : ℚ) : ℝ) := by
      apply ENNReal.ofReal_le_ofReal
      exact_mod_cast ScheduleAbortBudget.schedule_abort_budget n p hn
    _ = 3 / (32 * ((s.L : ENNReal) + 1)) := by
      push_cast
      rw [ENNReal.ofReal_div_of_pos (by positivity)]
      simp [ENNReal.ofReal_mul, ENNReal.ofReal_add]
