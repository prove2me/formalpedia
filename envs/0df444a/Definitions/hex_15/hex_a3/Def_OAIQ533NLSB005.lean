-- Prove2me | Definitions.hex_15.hex_a3.Def_OAIQ533NLSB005
-- name    : OAIQ533NLSB005
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T06:35:05.962709+00:00
-- url     : https://prove2.me/theorems/15a3ac8a-fdf9-5b9e-8f5f-3e22365af452
-- title:
--   Definitions bundle OAIQ533NLSB005 of the split of OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 694 declarations of OpenAI's Lean: 193 definitions, 9 instances and 492 theorems. The definitions and types are `OAI.DefocusingNLS.RadialSpectralMode.conjugate`, `OAI.DefocusingNLS.RadialSpectralMode.scale`, `OAI.DefocusingNLS.SeparatorArithmetic.backwardCoefficients`, `OAI.DefocusingNLS.SeparatorArithmetic.backwardStep`, `OAI.DefocusingNLS.SeparatorArithmetic.centeredCoefficient`, `OAI.DefocusingNLS.SeparatorArithmetic.diskBound`, `OAI.DefocusingNLS.SeparatorArithmetic.diskErrorBound`, `OAI.DefocusingNLS.SeparatorArithmetic.scaledSeparatorPolynomial`, `OAI.DefocusingNLS.SeparatorArithmetic.windingCoefficient`, `OAI.DefocusingNLS.SeparatorArithmetic.windingPolynomial`, `OAI.DefocusingNLS.SpectralHarmonicCore`, `OAI.DefocusingNLS.boundaryDeterminantPolynomial`, `OAI.DefocusingNLS.boundedCircularPolynomialComponent`, `OAI.DefocusingNLS.boundedCircularPolynomialJet`, `OAI.DefocusingNLS.circularCoefficientForcing`, `OAI.DefocusingNLS.circularOperatorNormed`, `OAI.DefocusingNLS.circularPointFieldCLM`, `OAI.DefocusingNLS.circularPointLeadingCLM`, `OAI.DefocusingNLS.circularPolynomialResidualJet`, `OAI.DefocusingNLS.circularTail`, `OAI.DefocusingNLS.circularTailCLM`, `OAI.DefocusingNLS.circularTailEvaluationCLM`, `OAI.DefocusingNLS.compactifiedSlowSolution`, `OAI.DefocusingNLS.cutoffProfileAnnulus`, `OAI.DefocusingNLS.cutoffResidual`, `OAI.DefocusingNLS.expandingCommutatorMoment`, `OAI.DefocusingNLS.expandingDiscreteRadius`, `OAI.DefocusingNLS.expandingDualDuhamelIntegrand`, `OAI.DefocusingNLS.expandingFreeMode`, `OAI.DefocusingNLS.expandingFreeSlab`, `OAI.DefocusingNLS.expandingJetBound`, `OAI.DefocusingNLS.expandingLinearizedPotential`, `OAI.DefocusingNLS.expandingModeRate`, `OAI.DefocusingNLS.expandingNearbyTransfer`, `OAI.DefocusingNLS.expandingOddFourierCommutator`, `OAI.DefocusingNLS.expandingOrderedCommutator`, `OAI.DefocusingNLS.expandingOrderedDifference`, `OAI.DefocusingNLS.expandingOrderedFactor`, `OAI.DefocusingNLS.expandingOrderedPhysicalEnergy`, `OAI.DefocusingNLS.expandingPhysicalAmplitude` and 153 more.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `DefocusingNLS_Certificates_BoundaryPolynomialDegree`, `DefocusingNLS_Certificates_CenteredPolynomial`, `DefocusingNLS_Certificates_FreeRadialEquation`, `DefocusingNLS_Certificates_HighAngularActualFlux`, `DefocusingNLS_Certificates_HighAngularRayFlux`, `DefocusingNLS_Certificates_HorizontalConeIdentity`, `DefocusingNLS_Certificates_HorizontalContinuity`, `DefocusingNLS_Certificates_HorizontalUniformPositivity`, `DefocusingNLS_Certificates_NormalizedForwardJet`, `DefocusingNLS_Certificates_RightMatchingExclusion`, `DefocusingNLS_Certificates_RootDiskArithmetic`, `DefocusingNLS_Certificates_SeparatorArithmetic`, `DefocusingNLS_Linear_ExpandingDuhamelDuality`, `DefocusingNLS_Linear_ExpandingFourierJetBound`, `DefocusingNLS_Linear_ExpandingModeDuhamel`, `DefocusingNLS_Linear_ExpandingModeEquation`, `DefocusingNLS_Linear_ExpandingNearbyTransfer`, `DefocusingNLS_Linear_ExpandingOddCommutator`, `DefocusingNLS_Linear_ExpandingOrderedCommutator`, `DefocusingNLS_Linear_ExpandingOrderedSymbol`, `DefocusingNLS_Linear_ExpandingPhysicalAmplitude`, `DefocusingNLS_Linear_ExpandingPhysicalClock`, `DefocusingNLS_Linear_ExpandingPhysicalPolynomial`, `DefocusingNLS_Linear_ExpandingPhysicalTrajectory`, `DefocusingNLS_Linear_ExpandingPicardContinuity`, `DefocusingNLS_Linear_ExpandingProductCommutator`, `DefocusingNLS_Linear_ExpandingProductCommutatorBound`, `DefocusingNLS_Linear_ExpandingQuadraticMultiplier`, `DefocusingNLS_Linear_ExpandingQuadraticWeight`, `DefocusingNLS_Linear_ExpandingStrongEquation`, `DefocusingNLS_Linear_HomogeneousAnnulusBounds`, `DefocusingNLS_Linear_HomogeneousCommutatorBound`, `DefocusingNLS_Linear_HomogeneousCommutatorFourier`, `DefocusingNLS_Linear_HomogeneousCommutatorRows`, `DefocusingNLS_Linear_HomogeneousCommutatorSymbol`, `DefocusingNLS_Linear_HomogeneousFreeDuality`, `DefocusingNLS_Linear_HomogeneousHarmonicTransport`, `DefocusingNLS_Linear_HomogeneousHarmonicWeakLaplacian`, `DefocusingNLS_Linear_HomogeneousLogCoefficients`, `DefocusingNLS_Linear_HomogeneousPhysicalFrame`, `DefocusingNLS_Linear_HomogeneousPolarL2`, `DefocusingNLS_Linear_HomogeneousPolarTesting`, `DefocusingNLS_Linear_HomogeneousPolynomialCalculus`, `DefocusingNLS_Linear_HomogeneousPolynomialHarmonic`, `DefocusingNLS_Linear_HomogeneousPolynomialLaplacian`, `DefocusingNLS_Linear_HomogeneousRadialCompletion`, `DefocusingNLS_Linear_HomogeneousRadialDefect`, `DefocusingNLS_Linear_HomogeneousRadialL2`, `DefocusingNLS_Linear_HomogeneousRadialMeasure`, `DefocusingNLS_Linear_HomogeneousRadialTestPairing`, `DefocusingNLS_Linear_HomogeneousRadialTesting`, `DefocusingNLS_Linear_HomogeneousSpectralGrowthEquation`, `DefocusingNLS_Linear_HomogeneousSphereHarmonicSpan`, `DefocusingNLS_Linear_HomogeneousSpherePolynomial`, `DefocusingNLS_Linear_SchwartzCutoffAnnulusSampling`, `DefocusingNLS_Linear_SchwartzPeriodizationFunction`, `DefocusingNLS_Linear_SchwartzPeriodizationIntegral`, `DefocusingNLS_Linear_SchwartzPoissonSummation`, `DefocusingNLS_Linear_SchwartzSampledNonlinearity`, `DefocusingNLS_Linear_SobolevDuhamelIntegral`, `DefocusingNLS_Linear_SobolevMultiplication`, `DefocusingNLS_Linear_TorusDiscreteRadius`, `DefocusingNLS_Linear_TorusFourierIsometry`, `DefocusingNLS_Linear_TorusOrderedEnergy`, `DefocusingNLS_Nonlinear_CutoffProfileModeDerivative`, `DefocusingNLS_Nonlinear_CutoffResidualScaling`, `DefocusingNLS_Nonlinear_CutoffTransport`, `DefocusingNLS_Nonlinear_FiniteSymmetryBackward`, `DefocusingNLS_Nonlinear_OddPowerMixedIncrement`, `DefocusingNLS_Nonlinear_OddPowerNonlinearity`, `DefocusingNLS_Nonlinear_PhysicalModeRateBound`, `DefocusingNLS_Nonlinear_PhysicalModulationParameters`, `DefocusingNLS_Nonlinear_StableGraphPointSources`, `DefocusingNLS_Nonlinear_StableGraphSlabGluing`, `DefocusingNLS_Nonlinear_UnitTorusCoefficients`, `DefocusingNLS_Profile_CartesianDirectionalCalculus`, `DefocusingNLS_Profile_CartesianTransportCalculus`, `DefocusingNLS_Profile_CompactifiedSlowContinuity`, `DefocusingNLS_Profile_CompactifiedSlowDerivative`, `DefocusingNLS_Profile_CompactifiedSlowSmoothness`, `DefocusingNLS_Profile_NormalizedSlowDerivative`, `DefocusingNLS_Profile_NormalizedSlowEquation`, `DefocusingNLS_Profile_RadialAngularDensity`, `DefocusingNLS_Profile_RadialAngularForms`, `DefocusingNLS_Profile_RadialAngularScalar`, `DefocusingNLS_Profile_RadialBoundaryContinuity`, `DefocusingNLS_Profile_RadialBoundaryMonotonicity`, `DefocusingNLS_Profile_RadialCartesianFirstRegularity`, `DefocusingNLS_Profile_RadialCartesianSmooth`, `DefocusingNLS_Profile_RadialClampedPhase`, `DefocusingNLS_Profile_RadialComplexAverage`, `DefocusingNLS_Profile_RadialComplexConvergence`, `DefocusingNLS_Profile_RadialComplexCoreConvergence`, `DefocusingNLS_Profile_RadialComplexFlux`, `DefocusingNLS_Profile_RadialComplexScalarAction`, `DefocusingNLS_Profile_RadialComplexVirial`, `DefocusingNLS_Profile_RadialCoreCompactness`, `DefocusingNLS_Profile_RadialCoreComplex`, `DefocusingNLS_Profile_RadialCoreConvergence`, `DefocusingNLS_Profile_RadialCoreFreeIntegral`, `DefocusingNLS_Profile_RadialCoreIdentification`, `DefocusingNLS_Profile_RadialCorePolarEquation`, `DefocusingNLS_Profile_RadialCorePolarIdentification`, `DefocusingNLS_Profile_RadialCoreRadius`, `DefocusingNLS_Profile_RadialCoreShape`, `DefocusingNLS_Profile_RadialCoupledComplexParameter`, `DefocusingNLS_Profile_RadialDirichletEquation`, `DefocusingNLS_Profile_RadialExpansionDifferentiation`, `DefocusingNLS_Profile_RadialExteriorAllOrders`, `DefocusingNLS_Profile_RadialExteriorBoundedExpansion`, `DefocusingNLS_Profile_RadialExteriorBoundedFamily`, `DefocusingNLS_Profile_RadialExteriorCanonical`, `DefocusingNLS_Profile_RadialExteriorCanonicalLimit`, `DefocusingNLS_Profile_RadialExteriorCoefficient`, `DefocusingNLS_Profile_RadialExteriorCommonTail`, `DefocusingNLS_Profile_RadialExteriorContinuousData`, `DefocusingNLS_Profile_RadialExteriorContinuousTail`, `DefocusingNLS_Profile_RadialExteriorCorrection`, `DefocusingNLS_Profile_RadialExteriorCutoff`, `DefocusingNLS_Profile_RadialExteriorErrorField`, `DefocusingNLS_Profile_RadialExteriorExpansion`, `DefocusingNLS_Profile_RadialExteriorExpansionCompatibility`, `DefocusingNLS_Profile_RadialExteriorExpansionEquation`, `DefocusingNLS_Profile_RadialExteriorExpansionLimit`, `DefocusingNLS_Profile_RadialExteriorFiniteContinuation`, `DefocusingNLS_Profile_RadialExteriorFiniteContinuity`, `DefocusingNLS_Profile_RadialExteriorFiniteField`, `DefocusingNLS_Profile_RadialExteriorFiniteLimit`, `DefocusingNLS_Profile_RadialExteriorFiniteParameter`, `DefocusingNLS_Profile_RadialExteriorFiniteRemoval`, `DefocusingNLS_Profile_RadialExteriorFreeCorrection`, `DefocusingNLS_Profile_RadialExteriorFreeUniqueness`, `DefocusingNLS_Profile_RadialExteriorHIdentification`, `DefocusingNLS_Profile_RadialExteriorJetLimit`, `DefocusingNLS_Profile_RadialExteriorLinearResidual`, `DefocusingNLS_Profile_RadialExteriorLocalFamily`, `DefocusingNLS_Profile_RadialExteriorNonlinearUniqueness`, `DefocusingNLS_Profile_RadialExteriorOutgoing`, `DefocusingNLS_Profile_RadialExteriorOutgoingContinuation`, `DefocusingNLS_Profile_RadialExteriorOutgoingLimit`, `DefocusingNLS_Profile_RadialExteriorOutgoingUniqueness`, `DefocusingNLS_Profile_RadialExteriorParameter`, `DefocusingNLS_Profile_RadialExteriorParameterContinuity`, `DefocusingNLS_Profile_RadialExteriorParameterLimit`, `DefocusingNLS_Profile_RadialExteriorPolynomial`, `DefocusingNLS_Profile_RadialExteriorProfileLimit`, `DefocusingNLS_Profile_RadialExteriorResidualLimit`, `DefocusingNLS_Profile_RadialExteriorShootingData`, `DefocusingNLS_Profile_RadialExteriorShootingFamily`, `DefocusingNLS_Profile_RadialExteriorSplice`, `DefocusingNLS_Profile_RadialExteriorTailFamily`, `DefocusingNLS_Profile_RadialExteriorTailLimit`, `DefocusingNLS_Profile_RadialExteriorTailRemoval`, `DefocusingNLS_Profile_RadialExteriorTerminal`, `DefocusingNLS_Profile_RadialExteriorUnweight`, `DefocusingNLS_Profile_RadialFreeAnnulus`, `DefocusingNLS_Profile_RadialFreeDifference`, `DefocusingNLS_Profile_RadialFreeEulerExpansion`, `DefocusingNLS_Profile_RadialFreeLinearTaylor`, `DefocusingNLS_Profile_RadialFreeMatchingWronskian`, `DefocusingNLS_Profile_RadialFreeModulus`, `DefocusingNLS_Profile_RadialFreeParameterBound`, `DefocusingNLS_Profile_RadialFreeParameterContinuity`, `DefocusingNLS_Profile_RadialFreeParameterStart`, `DefocusingNLS_Profile_RadialFreePhysicalEquation`, `DefocusingNLS_Profile_RadialFreePhysicalNormalization`, `DefocusingNLS_Profile_RadialFreePropagation`, `DefocusingNLS_Profile_RadialFreeRiccati`, `DefocusingNLS_Profile_RadialFreeShootingData`, `DefocusingNLS_Profile_RadialFreeSlowAsymptotic`, `DefocusingNLS_Profile_RadialFreeSlowEquation`, `DefocusingNLS_Profile_RadialFreeSlowJet`, `DefocusingNLS_Profile_RadialFreeSubunit`, `DefocusingNLS_Profile_RadialFreeUniqueness`, `DefocusingNLS_Profile_RadialGaugeNonlinearity`, `DefocusingNLS_Profile_RadialInnerCoreLimit`, `DefocusingNLS_Profile_RadialInnerDerivative`, `DefocusingNLS_Profile_RadialInnerLimit`, `DefocusingNLS_Profile_RadialInnerShootingFamily`, `DefocusingNLS_Profile_RadialInnerShootingLimit`, `DefocusingNLS_Profile_RadialInnerSlopeContinuity`, `DefocusingNLS_Profile_RadialIntegralRegularity`, `DefocusingNLS_Profile_RadialLimitFreeEquation`, `DefocusingNLS_Profile_RadialLogarithmicSymbol`, `DefocusingNLS_Profile_RadialMassDivergence`, `DefocusingNLS_Profile_RadialMatchedBoundary`, `DefocusingNLS_Profile_RadialMatchedEvenProfile`, `DefocusingNLS_Profile_RadialMatchedMultiplierLimit`, `DefocusingNLS_Profile_RadialMatchedProfileBounds`, `DefocusingNLS_Profile_RadialMatchedProfileLimit`, `DefocusingNLS_Profile_RadialMatchedSmooth`, `DefocusingNLS_Profile_RadialModeTrace`, `DefocusingNLS_Profile_RadialMovingDeformation`, `DefocusingNLS_Profile_RadialNoReturn`, `DefocusingNLS_Profile_RadialODEGrowthRegularity`, `DefocusingNLS_Profile_RadialODEJoin`, `DefocusingNLS_Profile_RadialOddPowerBound`, `DefocusingNLS_Profile_RadialOutgoingDerivativeBounds`, `DefocusingNLS_Profile_RadialOutgoingDerivativeExpansion`, `DefocusingNLS_Profile_RadialParameterSubsequence`, `DefocusingNLS_Profile_RadialPhase`, `DefocusingNLS_Profile_RadialPhaseConvergence`, `DefocusingNLS_Profile_RadialPhysicalJet`, `DefocusingNLS_Profile_RadialPhysicalScaling`, `DefocusingNLS_Profile_RadialPlateauPhase`, `DefocusingNLS_Profile_RadialPoissonRepresentation`, `DefocusingNLS_Profile_RadialPolarDerivative`, `DefocusingNLS_Profile_RadialPolarEquation`, `DefocusingNLS_Profile_RadialPolarJet`, `DefocusingNLS_Profile_RadialPolarRegularity`, `DefocusingNLS_Profile_RadialPolynomialCircleBound`, `DefocusingNLS_Profile_RadialPolynomialDerivatives`, `DefocusingNLS_Profile_RadialPolynomialPowerLimit`, `DefocusingNLS_Profile_RadialPolynomialSubunitLimit`, `DefocusingNLS_Profile_RadialPotentialContinuity`, `DefocusingNLS_Profile_RadialPotentialConvergence`, `DefocusingNLS_Profile_RadialPotentialLocalContinuity`, `DefocusingNLS_Profile_RadialPotentialParameter`, `DefocusingNLS_Profile_RadialPressureMeasure`, `DefocusingNLS_Profile_RadialProfileSplice`, `DefocusingNLS_Profile_RadialReconstructionConvergence`, `DefocusingNLS_Profile_RadialRectangleIntegral`, `DefocusingNLS_Profile_RadialScalarBoundary`, `DefocusingNLS_Profile_RadialScalarDerivativeBounds`, `DefocusingNLS_Profile_RadialScalarForms`, `DefocusingNLS_Profile_RadialShootingComplexLimit`, `DefocusingNLS_Profile_RadialShootingInnerAverage`, `DefocusingNLS_Profile_RadialShootingInnerEquation`, `DefocusingNLS_Profile_RadialShootingInnerJet`, `DefocusingNLS_Profile_RadialShootingPhysicalJet`, `DefocusingNLS_Profile_RadialSpectralConjugation`, `DefocusingNLS_Profile_RadialSpectralModeScaling`, `DefocusingNLS_Profile_RadialSpectralTesting`, `DefocusingNLS_Profile_RadialSquareEquation`, `DefocusingNLS_Profile_RadialSquareKernel`, `DefocusingNLS_Profile_RadialSquareRegularity`, `DefocusingNLS_Profile_RadialSquareSmooth`, `DefocusingNLS_Profile_RadialStationaryField`, `DefocusingNLS_Profile_RadialStationaryReconstruction`, `DefocusingNLS_Profile_RadialSymmetryConjugate`, `DefocusingNLS_Profile_RadialSymmetryPhase`, `DefocusingNLS_Profile_RadialTimeCalculus`, `DefocusingNLS_Profile_RadialTransition`, `DefocusingNLS_Profile_RadialVelocityConvergence`, `DefocusingNLS_Profile_RadialVelocityLocal`, `DefocusingNLS_Profile_RadialVirialEnergy`, `DefocusingNLS_Profile_RadialWeightedParameter`, `DefocusingNLS_Profile_SlowAllOrdersAsymptotic`, `DefocusingNLS_Profile_SlowGauge`, `DefocusingNLS_Profile_SlowLaguerreHolomorphy`, `DefocusingNLS_Profile_SlowParameterDomination`, `DefocusingNLS_Profile_SlowParameterHolomorphy`, `DefocusingNLS_Profile_SlowParameterKernel`, `DefocusingNLS_Spectrum_SpectralAnalyticTailData`, `DefocusingNLS_Spectrum_SpectralCircularField`, `DefocusingNLS_Spectrum_SpectralCircularFieldBound`, `DefocusingNLS_Spectrum_SpectralCircularTail`, `DefocusingNLS_Spectrum_SpectralCoefficientForcing`, `DefocusingNLS_Spectrum_SpectralCoerciveInverse`, `DefocusingNLS_Spectrum_SpectralCoercivePenalty`, `DefocusingNLS_Spectrum_SpectralCoerciveRestriction`, `DefocusingNLS_Spectrum_SpectralColumnRank`, `DefocusingNLS_Spectrum_SpectralComplexLinear`, `DefocusingNLS_Spectrum_SpectralContinuousWeight`, `DefocusingNLS_Spectrum_SpectralCountingBoundary`, `DefocusingNLS_Spectrum_SpectralEndpointMultiplicity`, `DefocusingNLS_Spectrum_SpectralFieldParameterLimit`, `DefocusingNLS_Spectrum_SpectralFreeBoundaryMultiplicity`, `DefocusingNLS_Spectrum_SpectralFreePhysicalBasis`, `DefocusingNLS_Spectrum_SpectralFreeSecondColumn`, `DefocusingNLS_Spectrum_SpectralFreeSlowIdentification`, `DefocusingNLS_Spectrum_SpectralFreeSlowJet`, `DefocusingNLS_Spectrum_SpectralHarmonicCoordinates`, `DefocusingNLS_Spectrum_SpectralHarmonicEnergy`, `DefocusingNLS_Spectrum_SpectralHarmonicObservation`, `DefocusingNLS_Spectrum_SpectralHarmonicRepresentative`, `DefocusingNLS_Spectrum_SpectralHarmonicSeparable`, `DefocusingNLS_Spectrum_SpectralHolomorphicOutgoing`, `DefocusingNLS_Spectrum_SpectralL2Multiplier`, `DefocusingNLS_Spectrum_SpectralL2WeightDifference`, `DefocusingNLS_Spectrum_SpectralNormalizedResidual`, `DefocusingNLS_Spectrum_SpectralNormalizedResidualLimit`, `DefocusingNLS_Spectrum_SpectralParameterSmoothness`, `DefocusingNLS_Spectrum_SpectralPhysicalCoupling`, `DefocusingNLS_Spectrum_SpectralPointFieldParameter`, `DefocusingNLS_Spectrum_SpectralPolynomialCorrection`, `DefocusingNLS_Spectrum_SpectralPolynomialJet`, `DefocusingNLS_Spectrum_SpectralPolynomialTailData`, `DefocusingNLS_Spectrum_SpectralPressureConstraint`, `DefocusingNLS_Spectrum_SpectralPressureConvergence`, `DefocusingNLS_Spectrum_SpectralPressureOperator`, `DefocusingNLS_Spectrum_SpectralRadialCollarDecay`, `DefocusingNLS_Spectrum_SpectralRadialCollarMeasure`, `DefocusingNLS_Spectrum_SpectralRadialCoreLocality`, `DefocusingNLS_Spectrum_SpectralRadialCoreSpace`, `DefocusingNLS_Spectrum_SpectralRadialCoreTrace`, `DefocusingNLS_Spectrum_SpectralRadialDominatingWeight`, `DefocusingNLS_Spectrum_SpectralRadialEnergySpace`, `DefocusingNLS_Spectrum_SpectralRadialIntervalKernel`, `DefocusingNLS_Spectrum_SpectralRadialLocalEnergy`, `DefocusingNLS_Spectrum_SpectralRadialObservation`, `DefocusingNLS_Spectrum_SpectralRadialPrimitiveEvaluation`, `DefocusingNLS_Spectrum_SpectralRadialPrimitiveIntegral`, `DefocusingNLS_Spectrum_SpectralRadialPrimitiveKernel`, `DefocusingNLS_Spectrum_SpectralRadialRepresentative`, `DefocusingNLS_Spectrum_SpectralRadialSmoothCompact`, `DefocusingNLS_Spectrum_SpectralRadialTraceEvaluation`, `DefocusingNLS_Spectrum_SpectralRadialTraceKernel`, `DefocusingNLS_Spectrum_SpectralRadialUniformEvaluation`, `DefocusingNLS_Spectrum_SpectralRadialVolumeCompact`, `DefocusingNLS_Spectrum_SpectralRadialVolumeWeak`, `DefocusingNLS_Spectrum_SpectralRadialWeightedIntegral`, `DefocusingNLS_Spectrum_SpectralResidualTailLimit`, `DefocusingNLS_Spectrum_SpectralShellMatchedCoupling`, `DefocusingNLS_Spectrum_SpectralTailLinear`, `apply_cubical_sperner`.
--
--   **Imports.** It imports the published bundle `Def_DefocusingNLSTorus`; the bundles `OAIQ533NLSB000`, `OAIQ533NLSB001` and `OAIQ533NLSB002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ533NLSB007` and `OAIQ533NLSB008`; the statements `OAI.DefocusingNLS.closedCountingHalfPlaneZeroCount_eq_open`, `OAI.DefocusingNLS.exists_spectral_counting_boundary`, `OAI_DefocusingNLS_radialFreePhysical_generalized_exclusion`, `OAI.DefocusingNLS.radialFree_spectral_order`, `OAI.DefocusingNLS.radialFree_spectral_zero_iff`, `OAI.DefocusingNLS.radialMatchedCanonicalValueDet_joint_tendsto` and `OAI_DefocusingNLS_radialMatchedPhysical_eventually_zero`; the proofs of `OAI.DefocusingNLS.closedCountingHalfPlaneZeroCount_eq_open`, `OAI.DefocusingNLS.cutoffProfile_continuous_coordinate_steps`, `OAI.DefocusingNLS.cutoffProfile_diagonal_coordinate_transfer`, `OAI.DefocusingNLS.exists_spectral_counting_boundary`, `OAI_DefocusingNLS_radialFreePhysical_generalized_exclusion`, `OAI.DefocusingNLS.radialFree_spectral_order`, `OAI.DefocusingNLS.radialFree_spectral_zero_iff`, `OAI_DefocusingNLS_radialMatchedMode_no_extra_limit`, `OAI_DefocusingNLS_radialMatchedPhysical_eventually_zero` and `OAI_DefocusingNLS_spectralMatched_caseII_boundary_energy`.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/MathematicalPhysics at commit 3344da5

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.UnionLift
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus
import Definitions.hex_01.hex_df.Def_OAIQ533NLSB000
import Definitions.hex_2b.hex_11.Def_OAIQ533NLSB001
import Definitions.hex_8f.hex_d0.Def_OAIQ533NLSB002

section
-- module Solutions.OAIQ533NLS.Compat
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
@[simp] theorem fin4_lit_2_1 : ((2 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_2_3 : ((2 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_3_0 : ((3 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_3_1 : ((3 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_3_2 : ((3 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_1 : ((0 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_0_2 : ((0 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_3 : ((0 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_0_4 : ((0 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_1_0 : ((1 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_1_2 : ((1 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_1_3 : ((1 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_1_4 : ((1 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_2_0 : ((2 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_2_1 : ((2 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_2_3 : ((2 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_2_4 : ((2 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_3_0 : ((3 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_3_1 : ((3 : Fin 5) = 1) ↔ False := by decide
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowParameterDomination
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform parameter bounds for the regularized kernel

The cancellation bound is uniform for bounded exponents. Cauchy's estimate
will then control parameter derivatives without a separate logarithmic
endpoint estimate.
-/

open MeasureTheory

namespace DefocusingNLS

theorem regularizingBracket_bounded_exponents (r x : ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hr : ‖r‖ ≤ M) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    ‖regularizingBracket r x u‖ ≤
      (M * Real.exp (Real.pi * M) / ‖x‖) * u * (1 + u / ‖x‖) ^ (M + 1) := by
  let C : ℝ := M * Real.exp (Real.pi * M) / ‖x‖ * (1 + u / ‖x‖) ^ (M + 1)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hd (v : ℝ) (hv : v ∈ Set.Icc 0 u) :=
    hasDerivAt_regularizingBracket_real r x hx hv.1
  have hb (v : ℝ) (hv : v ∈ Set.Ico 0 u) :
      ‖r * (1 + (v : ℂ) / x) ^ (r - 1) / x‖ ≤ C := by
    have hn := one_le_norm_one_add_real_div x hx hv.1
    have hup : ‖1 + (v : ℂ) / x‖ ≤ 1 + u / ‖x‖ := by
      calc
        _ ≤ 1 + v / ‖x‖ := by
          simpa only [norm_one, norm_div, Complex.norm_of_nonneg hv.1] using
            norm_add_le (1 : ℂ) ((v : ℂ) / x)
        _ ≤ _ := by gcongr; exact hv.2.le
    have he : max (r - 1).re 0 ≤ M + 1 := by
      have hre : r.re ≤ M := (Complex.re_le_norm r).trans hr
      simp only [Complex.sub_re, Complex.one_re]
      exact max_le (by linarith) (by linarith)
    have him : |(r - 1).im| ≤ M := by
      simpa using (Complex.abs_im_le_norm r).trans hr
    have hp : ‖(1 + (v : ℂ) / x) ^ (r - 1)‖ ≤
        Real.exp (Real.pi * M) * (1 + u / ‖x‖) ^ (M + 1) := by
      apply (norm_cpow_le_rpow_max _ _ hn).trans
      apply mul_le_mul
      · apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left him Real.pi_pos.le
      · exact (Real.rpow_le_rpow_of_exponent_le hn he).trans
          (Real.rpow_le_rpow (norm_nonneg _) hup (by linarith))
      · positivity
      · positivity
    calc
      _ = ‖r‖ * ‖(1 + (v : ℂ) / x) ^ (r - 1)‖ / ‖x‖ := by rw [norm_div, norm_mul]
      _ ≤ M * (Real.exp (Real.pi * M) * (1 + u / ‖x‖) ^ (M + 1)) / ‖x‖ := by
        gcongr
      _ = C := by dsimp [C] <;> ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun v hv => (hd v hv).hasDerivWithinAt) hb u ⟨hu, le_rfl⟩
  simp only [regularizingBracket, Complex.ofReal_zero, zero_div, add_zero,
    Complex.one_cpow, sub_self, sub_zero] at h
  calc
    _ ≤ C * u := h
    _ = _ := by dsimp [C] <;> ring

theorem regularizedSlowKernel_bounded_parameters (q : ℂ) (m : ℕ) (x : ℂ)
    (a b M : ℝ) (hM : 0 ≤ M) (hqa : a ≤ q.re) (hqb : q.re ≤ b)
    (hqm : ‖(m : ℂ) - 1 - q‖ ≤ M) (hx : 0 ≤ x.re) (hx0 : x ≠ 0)
    {u : ℝ} (hu : 0 < u) :
    ‖regularizedSlowKernel q m x u‖ ≤
      (M * Real.exp (Real.pi * M) / ‖x‖ * (1 + ‖x‖⁻¹) ^ (M + 1)) *
        (Real.exp (-u) * u ^ a + Real.exp (-u) * u ^ b +
          Real.exp (-u) * u ^ (a + (M + 1)) + Real.exp (-u) * u ^ (b + (M + 1))) := by
  let A : ℝ := M + 1
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hb := regularizingBracket_bounded_exponents ((m : ℂ) - 1 - q) x M hM hqm hx hx0 hu.le
  have hp : u ^ q.re ≤ u ^ a + u ^ b := by
    rcases le_total u 1 with hu1 | hu1
    · exact (Real.rpow_le_rpow_of_exponent_ge hu hu1 hqa).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hu.le b))
    · exact (Real.rpow_le_rpow_of_exponent_le hu1 hqb).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hu.le a))
  have hpow : u ^ (q.re - 1) * u = u ^ q.re := by
    calc
      _ = u ^ (q.re - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u ^ (q.re - 1 + 1) := (Real.rpow_add hu _ _).symm
      _ = _ := by congr 1; ring
  calc
    ‖regularizedSlowKernel q m x u‖ = Real.exp (-u) * u ^ (q.re - 1) *
        ‖regularizingBracket ((m : ℂ) - 1 - q) x u‖ := by
      simp only [regularizedSlowKernel, norm_mul, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.one_re]
    _ ≤ Real.exp (-u) * u ^ (q.re - 1) *
        ((M * Real.exp (Real.pi * M) / ‖x‖) * u * (1 + u / ‖x‖) ^ A) := by gcongr
    _ = (M * Real.exp (Real.pi * M) / ‖x‖) * Real.exp (-u) * u ^ q.re *
        (1 + u / ‖x‖) ^ A := by rw [← hpow]; ring
    _ ≤ (M * Real.exp (Real.pi * M) / ‖x‖) * Real.exp (-u) * (u ^ a + u ^ b) *
        ((1 + ‖x‖⁻¹) ^ A * (1 + u ^ A)) := by
      gcongr
      exact one_add_div_rpow_le ‖x‖ A u hxpos (by dsimp [A] <;> linarith) hu.le
    _ = _ := by
      dsimp [A]
      rw [Real.rpow_add hu a (M + 1), Real.rpow_add hu b (M + 1)]
      ring

theorem exists_regularizedSlowKernel_majorant (m : ℕ) (x : ℂ) (a b M : ℝ)
    (ha : -1 < a) (hM : 0 ≤ M) (hab : a ≤ b) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ q : ℂ, a ≤ q.re → q.re ≤ b → ‖(m : ℂ) - 1 - q‖ ≤ M →
        ∀ u : ℝ, 0 < u → ‖regularizedSlowKernel q m x u‖ ≤ bound u := by
  let C : ℝ := M * Real.exp (Real.pi * M) / ‖x‖ * (1 + ‖x‖⁻¹) ^ (M + 1)
  refine ⟨fun u => C * (Real.exp (-u) * u ^ a + Real.exp (-u) * u ^ b +
      Real.exp (-u) * u ^ (a + (M + 1)) + Real.exp (-u) * u ^ (b + (M + 1))), ?_, ?_⟩
  · apply Integrable.const_mul
    exact (((integrable_exp_neg_mul_rpow a ha).add
      (integrable_exp_neg_mul_rpow b (ha.trans_le hab))).add
        (integrable_exp_neg_mul_rpow (a + (M + 1)) (by linarith))).add
          (integrable_exp_neg_mul_rpow (b + (M + 1)) (by linarith))
  · intro q hqa hqb hqm u hu
    exact regularizedSlowKernel_bounded_parameters q m x a b M hM hqa hqb hqm hx hx0 hu

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowParameterKernel
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Pointwise differentiation of the regularized kernel in its parameter -/

namespace DefocusingNLS

noncomputable def slowKernelParameterDerivative (q : ℂ) (m : ℕ) (x : ℂ)
    (u : ℝ) : ℂ :=
  Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1) *
    (Complex.log (u : ℂ) * regularizingBracket ((m : ℂ) - 1 - q) x u -
      Complex.log (1 + (u : ℂ) / x) * (1 + (u : ℂ) / x) ^ ((m : ℂ) - 1 - q))

theorem hasDerivAt_regularizingBracket_parameter (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : 0 ≤ x.re) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun z : ℂ => regularizingBracket ((m : ℂ) - 1 - z) x u)
      (-(Complex.log (1 + (u : ℂ) / x) *
        (1 + (u : ℂ) / x) ^ ((m : ℂ) - 1 - q))) q := by
  have hbase : 1 + (u : ℂ) / x ≠ 0 :=
    Complex.slitPlane_ne_zero (one_add_real_div_mem_slitPlane x hx hu)
  have h := (((hasDerivAt_const q ((m : ℂ) - 1)).sub (hasDerivAt_id q)).const_cpow
    (c := 1 + (u : ℂ) / x) (Or.inl hbase)).sub_const 1
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  simp only [Pi.sub_apply, id_eq, zero_sub]
  ring

theorem hasDerivAt_regularizedSlowKernel_parameter (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : 0 ≤ x.re) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun z : ℂ => regularizedSlowKernel z m x u)
      (slowKernelParameterDerivative q m x u) q := by
  have hp := ((hasDerivAt_id q).sub_const 1).const_cpow (c := (u : ℂ))
    (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
  have hb := hasDerivAt_regularizingBracket_parameter q m x hx hu.le
  have h := (hp.fun_mul hb).const_mul (Complex.exp (-(u : ℂ)))
  convert! h using 1
  · funext z
    simp only [regularizedSlowKernel, id_eq]
    ring
  · simp only [slowKernelParameterDerivative, mul_one, id_eq]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowParameterHolomorphy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Parameter holomorphy up to the imaginary spatial boundary -/

open MeasureTheory Filter Topology

namespace DefocusingNLS

theorem continuousOn_slowKernelParameterDerivative (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : 0 ≤ x.re) :
    ContinuousOn (slowKernelParameterDerivative q m x) (Set.Ioi 0) := by
  have hu : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (q - 1)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.cpow_const fun u hu =>
      Complex.ofReal_mem_slitPlane.mpr hu
  have hb : Continuous (fun u : ℝ => 1 + (u : ℂ) / x) := by fun_prop
  have hp : ContinuousOn
      (fun u : ℝ => (1 + (u : ℂ) / x) ^ ((m : ℂ) - 1 - q)) (Set.Ioi 0) :=
    hb.continuousOn.cpow_const fun _ hu => one_add_real_div_mem_slitPlane x hx hu.le
  have hl : ContinuousOn (fun u : ℝ => Complex.log (u : ℂ)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.clog fun u hu =>
      Complex.ofReal_mem_slitPlane.mpr hu
  have hbl : ContinuousOn (fun u : ℝ => Complex.log (1 + (u : ℂ) / x)) (Set.Ioi 0) :=
    hb.continuousOn.clog fun _ hu => one_add_real_div_mem_slitPlane x hx hu.le
  exact ((show ContinuousOn (fun u : ℝ => Complex.exp (-(u : ℂ))) (Set.Ioi 0) by
    fun_prop).mul hu).mul ((hl.mul (hp.sub continuousOn_const)).sub (hbl.mul hp))

theorem hasDerivAt_integral_regularizedSlowKernel_parameter (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    HasDerivAt (fun z : ℂ => ∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel z m x u)
      (∫ u : ℝ in Set.Ioi 0, slowKernelParameterDerivative q m x u) q := by
  let ρ : ℝ := (q.re + 1) / 4
  let a : ℝ := q.re - 2 * ρ
  let b : ℝ := q.re + 2 * ρ
  let M : ℝ := ‖(m : ℂ) - 1 - q‖ + 2 * ρ
  have hρ : 0 < ρ := by dsimp [ρ] <;> linarith
  have ha : -1 < a := by dsimp [a, ρ] <;> linarith
  have hab : a ≤ b := by dsimp [a, b] <;> linarith
  have hM : 0 ≤ M := by dsimp [M] <;> positivity
  obtain ⟨bound, hbound, hle⟩ := exists_regularizedSlowKernel_majorant m x a b M ha hM hab hx hx0
  have hparams (z : ℂ) (hz : ‖z - q‖ ≤ 2 * ρ) :
      a ≤ z.re ∧ z.re ≤ b ∧ ‖(m : ℂ) - 1 - z‖ ≤ M := by
    have hu := (Complex.re_le_norm (z - q)).trans hz
    have hl : (q - z).re ≤ 2 * ρ := by
      apply (Complex.re_le_norm (q - z)).trans
      simpa only [norm_sub_rev] using hz
    have hr : ‖(m : ℂ) - 1 - z‖ ≤ ‖(m : ℂ) - 1 - q‖ + ‖z - q‖ := by
      calc
        _ = ‖((m : ℂ) - 1 - q) - (z - q)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    simp only [Complex.sub_re] at hu hl
    exact ⟨by dsimp [a] <;> linarith, by dsimp [b] <;> linarith, by dsimp [M] <;> linarith⟩
  have hderiv (z : ℂ) (hz : z ∈ Metric.ball q ρ) (u : ℝ) (hu : 0 < u) :
      ‖slowKernelParameterDerivative z m x u‖ ≤ bound u / ρ := by
    have hd : Differentiable ℂ (fun w : ℂ => regularizedSlowKernel w m x u) :=
      fun w => (hasDerivAt_regularizedSlowKernel_parameter w m x hx hu).differentiableAt
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd.diffContOnCl
      (C := bound u) (c := z) (by
        intro w hw
        have hwq : ‖w - q‖ ≤ 2 * ρ := by
          have htri := dist_triangle w z q
          have hwz : dist w z = ρ := Metric.mem_sphere.mp hw
          have hzq : dist z q < ρ := Metric.mem_ball.mp hz
          rw [dist_eq_norm] at htri
          linarith
        obtain ⟨hwa, hwb, hwm⟩ := hparams w hwq
        exact hle w hwa hwb hwm u hu)
    rwa [(hasDerivAt_regularizedSlowKernel_parameter z m x hx hu).deriv] at h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun z u => regularizedSlowKernel z m x u)
    (F' := fun z u => slowKernelParameterDerivative z m x u)
    (bound := fun u => bound u / ρ) (Metric.ball_mem_nhds q hρ)
    (Eventually.of_forall fun z => (measurable_regularizedSlowKernel z m x).aestronglyMeasurable.restrict)
    (integrable_regularizedSlowKernel q m x hq hx hx0)
    ((continuousOn_slowKernelParameterDerivative q m x hx).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      intro z hz
      exact hderiv z hz u hu)
    (hbound.div_const ρ)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      intro z _
      exact hasDerivAt_regularizedSlowKernel_parameter z m x hx hu)).2

/-- This includes the purely imaginary spatial arguments used in matching. -/
theorem differentiableAt_regularizedSlowSolution_parameter_closed (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    DifferentiableAt ℂ (fun z : ℂ => regularizedSlowSolution z m x) q := by
  have hp := ((hasDerivAt_id q).neg).const_cpow (c := x) (Or.inl hx0)
  have hi := (hasDerivAt_integral_regularizedSlowKernel_parameter q m x hq hx hx0).differentiableAt
  have h := hp.differentiableAt.mul
    (((Complex.differentiable_one_div_Gamma q).mul hi).const_add 1)
  convert! h using 1
  all_goals try with_reducible_and_instances rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowLaguerreHolomorphy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Parameter holomorphy of the actual Laguerre coefficients -/

open MeasureTheory Filter Topology Set

namespace DefocusingNLS

noncomputable def slowLaguerreParameterDerivative (q : ℂ) (m n : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  deriv (fun z => laguerreIntegrand (shiftedSlowDerivative 0 z m s) n t) q

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPolynomialDegree
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Structural cancellation in the boundary determinant

The proof holds for every coherent choice of constant terms. It never uses
cancellation observed at the certificate's central parameter values.
-/

open Polynomial Matrix

namespace DefocusingNLS

noncomputable def boundaryDeterminantPolynomial (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K : ℕ) : Polynomial ℂ :=
  let S := reflectedHermitianPolynomial M s (boundaryForwardProduct M s a K)
  S 0 0 * S 1 1 - S 0 1 * conjugatePolynomial (S 0 1)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_SeparatorArithmetic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Integer arithmetic for the low-angular separators

The polynomial recurrence and integer sign inequalities in Appendix
`cert:winding` use Gaussian integer coefficients in ascending order.
-/

namespace DefocusingNLS
namespace SeparatorArithmetic

/-- The exact backward recurrence, from `n = 7` down to `n = 0`. -/
def backwardStep (ℓ n : ℕ) (xy : List GaussianInt × List GaussianInt) :
    List GaussianInt × List GaussianInt :=
  let t : GaussianInt := ⟨scale * n + 50000000 * ℓ - 3125000, -centerB⟩
  let d : GaussianInt := t - ⟨scale * (ℓ + 5), centerZ⟩
  (addCoefficients (mulLinear d xy.1) (scaleCoefficients ⟨0, -centerZ⟩ xy.2),
    mulLinear t (addCoefficients xy.1 xy.2))

def backwardCoefficients (ℓ : ℕ) : List GaussianInt × List GaussianInt :=
  [7, 6, 5, 4, 3, 2, 1, 0].foldl (fun xy n => backwardStep ℓ n xy) ([], [1])

/-- The coefficient `Im ∑ xₖ conj(yⱼ₋ₖ)` of the degree-fifteen polynomial. -/
def windingCoefficient (ℓ j : ℕ) : ℤ :=
  let xy := backwardCoefficients ℓ
  ((List.range (j + 1)).map fun k =>
    (xy.1[k]?.getD 0 * star (xy.2[j - k]?.getD 0)).im).sum

end SeparatorArithmetic
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RootDiskArithmetic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Rational disk data for the degree-fifteen separator polynomials

Centers are Gaussian integers divided by one million; disk radius is
`100 / 1000000`. The coefficient bounds are exact integer inequalities.
-/

namespace DefocusingNLS.SeparatorArithmetic

/-- Coefficients of `D^15 P((c + X)/D)`; all denominators are cleared. -/
def centeredCoefficient (ℓ : ℕ) (c : GaussianInt) (i : ℕ) : GaussianInt :=
  ((List.range (16 - i)).map fun j =>
    ((windingCoefficient ℓ (j + i) * (Nat.choose (j + i) i : ℤ) *
      diskScale ^ (15 - (j + i)) : ℤ) : GaussianInt) * c ^ j).sum

def diskErrorBound (ℓ : ℕ) (c : GaussianInt) : ℤ :=
  coefficientUpper (centeredCoefficient ℓ c 0) +
    ((List.range 14).map fun j =>
      coefficientUpper (centeredCoefficient ℓ c (j + 2)) * diskRadius ^ (j + 2)).sum

def diskBound (ℓ : Fin 4) (j : Fin 15) : Prop :=
  diskErrorBound ℓ (diskCenters ℓ j) ≤
    coefficientLower (centeredCoefficient ℓ (diskCenters ℓ j) 1) * diskRadius

instance instDecidableDiskBound (ℓ : Fin 4) (j : Fin 15) : Decidable (diskBound ℓ j) := by
  unfold diskBound
  infer_instance

end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_CenteredPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Denominator-cleared Taylor coefficients for the disk certificates -/

open Polynomial

namespace DefocusingNLS.SeparatorArithmetic

noncomputable section

/-- The full unscaled winding polynomial, with integer coefficients. -/
def windingPolynomial (ℓ : ℕ) : Polynomial ℤ :=
  ∑ n ∈ Finset.range 16, monomial n (windingCoefficient ℓ n)

/-- Polynomial before translation, with the scaling denominator cleared. -/
def scaledSeparatorPolynomial (ℓ : ℕ) : Polynomial GaussianInt :=
  ∑ n ∈ Finset.range 16,
    monomial n ((windingCoefficient ℓ n * diskScale ^ (15 - n) : ℤ) : GaussianInt)

end
end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.apply_cubical_sperner
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowGauge
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The gauge used in the high-angular multiplier identity. -/

namespace DefocusingNLS

noncomputable def gaugedSlowSolution (q : ℂ) (M : ℕ) (x : ℂ) : ℂ :=
  slowGauge M x*regularizedSlowSolution q (M+1) x

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeRadialEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The free exterior profile satisfies the radial stationary equation. -/

namespace DefocusingNLS

theorem freeRadial_raw_equation (b r : ℝ) (hr : 0 < r) :
    let F := fun t => regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (freeRadialArgument t)
    deriv (deriv F) r + ((11 : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2)*deriv F r+
      (b : ℂ)*F r=0 := by
  intro F
  have hq : -1 < (-Complex.I*(b : ℂ)).re := by simp
  have hA := analyticOnNhd_regularizedSlowSolution_slit (-Complex.I*(b : ℂ)) 6 hq
    _ (freeRadialArgument_mem_slit hr)
  obtain ⟨h₁,h₂⟩ := analytic_path_derivatives
    (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6)
    freeRadialArgument freeRadialTangent r hA hasDerivAt_freeRadialArgument
    (-Complex.I/2) (hasDerivAt_freeRadialTangent r)
  have hx : 0 ≤ (freeRadialArgument r).re := by
    simp only [freeRadialArgument,neg_mul,Complex.neg_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_self,neg_zero,le_refl]
  have hx0 : freeRadialArgument r ≠ 0 := by
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hr.ne') (by norm_num)))
  have hK := regularizedSlowSolution_kummer_equation_closed
    (-Complex.I*(b : ℂ)) 6 (freeRadialArgument r) hq hx hx0
  change deriv (deriv (fun t => regularizedSlowSolution (-Complex.I*(b : ℂ)) 6
      (freeRadialArgument t))) r+_+_=0
  rw [h₁,h₂]
  let H := regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (freeRadialArgument r)
  let D := deriv (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6) (freeRadialArgument r)
  let DD := deriv (deriv (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6)) (freeRadialArgument r)
  change (-Complex.I/2)*D+(freeRadialTangent r)^2*DD+
    ((11 : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2)*(freeRadialTangent r*D)+(b : ℂ)*H=0
  change freeRadialArgument r*DD+((6 : ℂ)-freeRadialArgument r)*D-
    (-Complex.I*(b : ℂ))*H=0 at hK
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  calc
    _ = -Complex.I*(freeRadialArgument r*DD+((6 : ℂ)-freeRadialArgument r)*D-
        (-Complex.I*(b : ℂ))*H) := by
      dsimp only [freeRadialArgument,freeRadialTangent]
      push_cast
      field_simp [hr0]
      ring_nf
      simp only [Complex.I_sq]
      ring
    _ = 0 := by rw [hK,mul_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularActualFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive multiplier identity for the actual gauged outgoing solution. -/

namespace DefocusingNLS

noncomputable def highArcWave (q : ℂ) (M : ℕ) (Z h : ℝ) (t : ℝ) : ℂ :=
  gaugedSlowSolution q M (highArcPoint Z h t)

noncomputable def highArcActualFlux (q : ℂ) (M : ℕ) (Z h : ℝ) : ℝ → ℝ :=
  highAngularFlux (fun t => highArcPoint Z h t/(highArcTangent h t)^2)
    (highArcCorrection Z) (highArcWave q M Z h)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularRayFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual positive flux on the straight outgoing contour. -/

namespace DefocusingNLS

noncomputable def highRayWave (q : ℂ) (M : ℕ) (Z h : ℝ) (t : ℝ) : ℂ :=
  gaugedSlowSolution q M (highRayPoint Z h t)

noncomputable def highRayActualFlux (q : ℂ) (M : ℕ) (Z h : ℝ) : ℝ → ℝ :=
  highAngularFlux (fun t => highRayPoint Z h t/(highRayTangent h)^2)
    highRayCorrection (highRayWave q M Z h)


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_NormalizedForwardJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Forward jets and their Pochhammer divisors -/

open Matrix Polynomial

namespace DefocusingNLS

noncomputable def normalizedForwardJet (M s q : ℂ) (w : Fin 2 → ℂ) :
    ℕ → Fin 2 → ℂ
  | 0 => w
  | n + 1 => (q + n - M)⁻¹ • (forwardMatrix M s (q + n) *ᵥ
      normalizedForwardJet M s q w n)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HorizontalContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint continuity of the compactified finite recurrence -/

open Filter Topology

namespace DefocusingNLS

noncomputable def horizontalStateAt (ell : ℕ) (h : ℝ) (n : ℕ)
    (x : ℝ × HorizontalParameters) : ℂ × ℂ :=
  horizontalState ell h x.2.1 x.2.2.1 x.2.2.2.1 x.1 x.2.2.2.2.1 x.2.2.2.2.2 n

noncomputable def horizontalDifferenceAt (ell n : ℕ) (h : ℝ)
    (x : ℝ × HorizontalParameters) : ℂ :=
  horizontalDifference ell n h x.2.1 x.2.2.1 x.2.2.2.1 x.1
    (horizontalStateAt ell h n x).1 (horizontalStateAt ell h n x).2

noncomputable def horizontalFormAt (ell : ℕ) (x : ℝ × HorizontalParameters) : ℝ :=
  ((ell : ℝ) + 5) * Complex.normSq x.2.2.2.2.1 +
    horizontalIncrementSum ell 1 x.2.1 x.2.2.1 x.2.2.2.1 x.1 x.2.2.2.2.1 x.2.2.2.2.2 8 +
    horizontalIncrementSum ell (-1) x.2.1 x.2.2.1 x.2.2.2.1 x.1 x.2.2.2.2.1 x.2.2.2.2.2 8

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RightMatchingExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform exclusion to the right of the counting rectangle -/

open Matrix Polynomial

namespace DefocusingNLS

noncomputable def normalizedForwardMatrix (M s q : ℂ) (N : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((ascPochhammer ℂ N).eval (q - M))⁻¹ • forwardProduct M s q N

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HorizontalConeIdentity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Identification of the horizontal form with the two forward cones -/

open Matrix Polynomial

namespace DefocusingNLS

noncomputable def horizontalCone (ell : ℕ) (h σ b Z v : ℝ) (B C : ℂ) : ℝ :=
  matrixCone ((ell : ℝ) + 5) ((h : ℂ) * Complex.I * Z)
    (normalizedForwardMatrix (ell + 5) ((h : ℂ) * Complex.I * Z)
      (horizontalQ ell h σ b v) 8) ![B, (v : ℂ) * C]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HorizontalUniformPositivity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniform positive neighborhood at inverse frequency zero -/

open Filter Topology Set Metric

namespace DefocusingNLS

noncomputable def horizontalParameterBox (R b₀ b₁ Z₀ Z₁ : ℝ) : Set HorizontalParameters :=
  Icc (-(1 / 32 : ℝ)) R ×ˢ Icc b₀ b₁ ×ˢ Icc Z₀ Z₁ ×ˢ sphere (0 : ℂ × ℂ) 1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevMultiplication
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Sobolev multiplication agrees with pointwise multiplication on the torus -/

namespace DefocusingNLS

/-- The additive shear used to collect terms of a double Fourier series. -/
noncomputable def frequencySumEquiv : frequencyLattice × frequencyLattice ≃
    frequencyLattice × frequencyLattice where
  toFun p := (p.1 + p.2, p.1)
  invFun p := (p.2, p.1 - p.2)
  left_inv p := by rcases p with ⟨a,b⟩; ext <;> simp
  right_inv p := by rcases p with ⟨a,b⟩; ext <;> simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_OddPowerNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The odd-power defocusing nonlinearity

For an odd power `p = 2m + 1`, the scalar nonlinearity is a real polynomial
in a complex variable and its conjugate. Its real derivative has the two
circular components used in the linearized equation.
-/

namespace DefocusingNLS

noncomputable section

theorem oddPowerNonlinearity_eq (m : ℕ) (z : ℂ) :
    oddPowerNonlinearity m z = ((‖z‖ ^ (2 * m) : ℝ) : ℂ) * z := by
  calc
    oddPowerNonlinearity m z = (z * star z) ^ m * z := by
      rw [oddPowerNonlinearity, mul_pow, pow_succ]
      ring
    _ = ((‖z‖ ^ (2 * m) : ℝ) : ℂ) * z := by
      have hz : z * star z = (Complex.normSq z : ℂ) := by
        simpa only [starRingEnd_apply] using Complex.mul_conj z
      rw [hz, ← Complex.sq_norm, ← Complex.ofReal_pow, ← pow_mul]

theorem hasFDerivAt_oddPowerNonlinearity (m : ℕ) (z : ℂ) :
    HasFDerivAt (oddPowerNonlinearity m) (oddPowerDerivative m z) z := by
  have h := ((hasFDerivAt_id z (𝕜 := ℝ)).pow (m + 1)).mul
    (((hasFDerivAt_id z (𝕜 := ℝ)).star).pow m)
  apply h.congr_fderiv
  ext v : 1
  simp [oddPowerDerivative, nsmul_eq_mul, smul_eq_mul]
  ring

end
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingModeDuhamel
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Fourier-mode variation of constants on the moving torus

The normalized Hilbert-space Duhamel construction has the exact physical
Fourier integrating factor.  The Fourier modes refer to fixed `y/L_s`, as
in the manuscript's interpretation of the expanding-torus equation.
-/

open Set MeasureTheory

namespace DefocusingNLS

noncomputable def expandingFreeMode (a b L s : ℝ) (n : frequencyLattice) : ℂ :=
  expandingFreeAmplitude a b s * schrodingerMultiplier (expandingFreeTime L s) n

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingModeEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual Fourier-mode equation on an expanding torus

At fixed normalized torus position, each physical coefficient solves the
Schrödinger equation with the expected frequency factor `L_s⁻² |n|²`.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

noncomputable def expandingModeRate (a b L s : ℝ) (n : frequencyLattice) : ℂ :=
  (-(a : ℂ) + Complex.I * b) -
    Complex.I * ((L ^ (-2 : ℝ) * Real.exp (-s) * ‖n‖ ^ 2 : ℝ) : ℂ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeDuality
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact Fourier-test action of the free similarity group

Changing variables moves the dilation onto the test function. This
identity holds on the whole homogeneous space by its dense Schwartz
realization and provides the distributional generator calculation.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousFreeDualTest (a b t : ℝ) (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  homogeneousPhysicalAmplitude a b t •
    (SchwartzMap.smulLeftCLM ℂ (homogeneousSchrodingerPhase (1 - Real.exp (-t))))
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        ((Units.mk0 (Real.exp (-t / 2)) (Real.exp_ne_zero _)) •
          ContinuousLinearEquiv.refl ℝ E) φ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDuhamelDuality
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact Schwartz-tested variation-of-constants formula -/

open Set MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def expandingDualDuhamelIntegrand (a b k L t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (φ : 𝓢(E, ℂ)) (r : ℝ → FourierL2) (τ : ℝ) : ℂ :=
  if h : τ ∈ Icc 0 t then
    expandingFourierTest a k (expandingRadius L τ) ha ha1 hk
      (hL.trans (expandingRadius_ge L τ hL h.1))
      (homogeneousFreeDualTest a b (t - τ) φ) (r τ)
  else 0

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAnnulusBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform Schwartz estimates for normalized annular profile pieces -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousAnnulusPiece (a R : ℝ) (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    𝓢(E, ℂ) :=
  (hκ.mul_right (f' := normalizedPhysicalProfile a R Q)).toSchwartzMap
    (κ.smooth'.mul (normalizedPhysicalProfile_contDiff a R Q hQ))

@[simp] theorem homogeneousAnnulusPiece_apply (a R : ℝ) (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (x : E) :
    homogeneousAnnulusPiece a R κ hκ Q hQ x =
      κ x * ((R ^ (2 * a) : ℝ) • Q (R • x)) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzCutoffAnnulusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform samples of cutoff profile annuli

This combines actual symbol jets, a cutoff varying at scale L, and the exact
radius-R sampling law.  All constants are independent of 1 ≤ R ≤ L.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def cutoffProfileAnnulus (a R L : ℝ) (χ κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    𝓢(E, ℂ) :=
  schwartzScaledCutoff (R / L) χ (homogeneousAnnulusPiece a R κ hκ Q hQ)
    (hκ.mul_right (f' := normalizedPhysicalProfile a R Q))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # One frequency gain in the actual ordered derivative commutator

The difference of the two ordered Fourier symbols loses one power of the
large frequency. This is the algebraic input for the high-energy compact
commutator; no compactness or operator estimate is assumed here.
-/

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousOrderedSymbol_norm_le (N : ℕ) (j : Fin N → Fin 12) (ξ : E) :
    ‖homogeneousOrderedSymbol N j ξ‖ ≤ ‖ξ‖ ^ N := by
  unfold homogeneousOrderedSymbol
  rw [norm_prod]
  calc
    _ ≤ ∏ _i : Fin N, ‖ξ‖ := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => by
        simpa only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one] using
          PiLp.norm_apply_le ξ (j i))
    _ = _ := by simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationFunction
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.fourierTranslateVector_apply _root_.OAI.DefocusingNLS.fourierTranslation_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevProduct_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual continuous periodization in twelve dimensions

Schwartz decay gives local normal convergence of lattice translates.  The
resulting function descends to the genuine product torus.
-/

open Set Filter Topology TopologicalSpace
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartz_periodization_translate_bound (K : 𝓢(E, ℂ)) (M R : ℝ)
    (hM : ∀ x : E, (1 + ‖x‖) ^ 14 * ‖K x‖ ≤ M) (hR : 0 ≤ R)
    (x : E) (hx : ‖x‖ ≤ R) (n : frequencyLattice) :
    ‖K (x + n)‖ ≤ ((1 + R) ^ 14 * M) * ((1 + ‖n‖ ^ 2) ^ (7 : ℕ))⁻¹ := by
  have hn : ‖n‖ ≤ ‖x + (n : E)‖ + ‖x‖ := by
    have h := norm_sub_le (x + (n : E)) x
    simpa only [add_sub_cancel_left, Submodule.norm_coe] using h
  have hlin : 1 + ‖n‖ ≤ (1 + R) * (1 + ‖x + (n : E)‖) := by
    nlinarith [norm_nonneg (x + (n : E))]
  have hsquare : 1 + ‖n‖ ^ 2 ≤ (1 + ‖n‖) ^ 2 := by
    nlinarith [norm_nonneg n]
  have hp : (1 + ‖n‖ ^ 2) ^ (7 : ℕ) ≤
      (1 + R) ^ (14 : ℕ) * (1 + ‖x + (n : E)‖) ^ (14 : ℕ) := by
    calc
      _ ≤ ((1 + ‖n‖) ^ 2) ^ (7 : ℕ) := by gcongr
      _ = (1 + ‖n‖) ^ (14 : ℕ) := by ring
      _ ≤ ((1 + R) * (1 + ‖x + (n : E)‖)) ^ (14 : ℕ) := by gcongr
      _ = _ := by rw [mul_pow]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < (1 + ‖n‖ ^ 2) ^ (7 : ℕ))).mpr
  calc
    _ = (1 + ‖n‖ ^ 2) ^ (7 : ℕ) * ‖K (x + n)‖ := mul_comm _ _
    _ ≤ ((1 + R) ^ (14 : ℕ) * (1 + ‖x + (n : E)‖) ^ (14 : ℕ)) *
        ‖K (x + n)‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ = (1 + R) ^ (14 : ℕ) * ((1 + ‖x + (n : E)‖) ^ (14 : ℕ) *
        ‖K (x + n)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hM _) (by positivity)

noncomputable def schwartzLatticeTranslate (K : 𝓢(E, ℂ)) (n : frequencyLattice) : C(E, ℂ) :=
  K.toContinuousMap.comp (ContinuousMap.addRight (n : E))

theorem summable_schwartzLatticeTranslate_restrict (K : 𝓢(E, ℂ)) (S : Compacts E) :
    Summable (fun n : frequencyLattice => ‖(schwartzLatticeTranslate K n).restrict S‖) := by
  obtain ⟨M, hM, hdecay⟩ := schwartz_periodization_decay K
  obtain ⟨r, hr⟩ := S.isCompact.isBounded.subset_closedBall (0 : E)
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hs : Summable (fun n : frequencyLattice => ((1 + ‖n‖ ^ 2) ^ (7 : ℕ))⁻¹) := by
    have h := summable_sobolev_variances 0 7 (by norm_num)
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    ext n
    norm_num [Real.rpow_neg]
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (hs.mul_left ((1 + R) ^ (14 : ℕ) * M))
  intro n
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  apply schwartz_periodization_translate_bound K M R hdecay hR x.1
  have hx := hr x.2
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact hx.trans (le_max_left _ _)

theorem summable_schwartzLatticeTranslate (K : 𝓢(E, ℂ)) :
    Summable (schwartzLatticeTranslate K) :=
  ContinuousMap.summable_of_locally_summable_norm (summable_schwartzLatticeTranslate_restrict K)

noncomputable def schwartzPeriodization (K : 𝓢(E, ℂ)) : C(E, ℂ) :=
  ∑' n, schwartzLatticeTranslate K n

theorem schwartzPeriodization_apply (K : 𝓢(E, ℂ)) (x : E) :
    schwartzPeriodization K x = ∑' n : frequencyLattice, K (x + n) := by
  exact (ContinuousMap.tsum_apply (summable_schwartzLatticeTranslate K) x).symm

theorem schwartzPeriodization_add_lattice (K : 𝓢(E, ℂ)) (x : E) (n : frequencyLattice) :
    schwartzPeriodization K (x + n) = schwartzPeriodization K x := by
  simp only [schwartzPeriodization_apply]
  calc
    _ = ∑' m : frequencyLattice, K (x + ((m + n : frequencyLattice) : E)) := by
      apply tsum_congr
      intro m
      congr 1
      simp only [Submodule.coe_add]
      abel
    _ = _ := (Equiv.addRight n).tsum_eq (fun m : frequencyLattice => K (x + m))

theorem schwartzPeriodization_eq_of_projection_eq (K : 𝓢(E, ℂ)) {x y : E}
    (h : unitTorusProjection x = unitTorusProjection y) :
    schwartzPeriodization K x = schwartzPeriodization K y := by
  have hj (j : Fin 12) : ((x j - y j : ℝ) : UnitAddCircle) = 0 := by
    have hc := congrFun h j
    change (x j : UnitAddCircle) = (y j : UnitAddCircle) at hc
    rw [AddCircle.coe_sub, hc, sub_self]
  have hz (j : Fin 12) : ∃ n : ℤ, (n : ℝ) = x j - y j := by
    simpa only [zsmul_eq_mul, mul_one] using ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (hj j))
  choose z hz using hz
  let n := frequencyCoordinatesEquiv.symm z
  have hn (j : Fin 12) : ((n : frequencyLattice) : E) j = (z j : ℝ) := by
    rw [← frequencyCoordinates_coe]
    change (frequencyCoordinatesEquiv n j : ℝ) = _
    rw [LinearEquiv.apply_symm_apply]
  have hxy : x = y + (n : E) := by
    ext j
    change x j = y j + (n : E) j
    rw [hn, hz]
    ring
  rw [hxy, schwartzPeriodization_add_lattice]

noncomputable def schwartzPeriodizedTorus (K : 𝓢(E, ℂ)) : C(UnitAddTorus (Fin 12), ℂ) where
  toFun x := schwartzPeriodization K
    (Function.surjInv unitTorusProjection_isOpenQuotientMap.surjective x)
  continuous_toFun := by
    apply unitTorusProjection_isOpenQuotientMap.isQuotientMap.continuous_iff.mpr
    have he : (fun x : E => schwartzPeriodization K
        (Function.surjInv unitTorusProjection_isOpenQuotientMap.surjective
          (unitTorusProjection x))) = schwartzPeriodization K := by
      funext x
      apply schwartzPeriodization_eq_of_projection_eq
      exact Function.rightInverse_surjInv unitTorusProjection_isOpenQuotientMap.surjective _
    simpa only [Function.comp_def, he] using (schwartzPeriodization K).continuous

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integration of the genuine lattice periodization

The fundamental-cell integral of a periodized Schwartz function, twisted by
a periodic unit-modulus character, is its whole-space integral.
-/

open Set MeasureTheory TopologicalSpace
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

instance frequencyLattice_vaddInvariant_volume :
    VAddInvariantMeasure frequencyLattice E (volume : Measure E) where
  measure_preimage_vadd n s _ := by
    change volume ((fun x : E => (n : E) + x) ⁻¹' s) = volume s
    exact measure_preimage_add volume (n : E) s

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPoissonSummation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Poisson summation for the actual twelve-dimensional Fourier lattice

The periodic function is the locally normally convergent sum of Schwartz
translates.  Computing its Fourier coefficients on a fundamental cell and
using the existing multivariate Fourier basis identifies its Fourier series.
-/

open Set MeasureTheory
open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def integerFourierCharacter (n : frequencyLattice) : C(E, ℂ) :=
  (UnitAddTorus.mFourier (frequencyCoordinates n)).comp
    ⟨unitTorusProjection, unitTorusProjection_isOpenQuotientMap.continuous⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_UnitTorusCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Recovering the physical coefficients from the continuous Fourier series -/

open MeasureTheory
open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

attribute [local instance] OAI.DefocusingNLS.instIsProbabilityMeasureUnitAddCircleVolume_solutions
noncomputable def expandingUnitTorusTerm (a k L : ℝ) (f : FourierL2)
    (n : frequencyLattice) : C(T, ℂ) :=
  expandingFourierCoefficient a k L f n • UnitAddTorus.mFourier (frequencyCoordinates n)

noncomputable def expandingUnitTorusFunction (a k L : ℝ) (f : FourierL2) : C(T, ℂ) :=
  ∑' n, expandingUnitTorusTerm a k L f n

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusFourierIsometry
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical L² realization of the frequency lattice

Reindexing the existing torus Fourier Hilbert basis gives an exact isometry
from the Euclidean lattice model into physical torus L².
-/

open MeasureTheory Set

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

attribute [local instance] OAI.DefocusingNLS.torusFourierIsometryMeasureSpace
local instance torusFourierIsometryProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

noncomputable def torusFourierIsometry : FourierL2 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure T) :=
  torusLatticeBasis.repr.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingQuadraticWeight
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical Laplacian multiplier between adjacent expanding norms -/

namespace DefocusingNLS

theorem expandingSobolevWeight_quadratic (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (n : frequencyLattice) :
    (‖n‖ / L) ^ 2 * expandingSobolevWeight a k L n ≤
      Real.sqrt (2 ^ (6 - a) + 1) * expandingSobolevWeight a (k + 2) L n := by
  have hLp : 0 < L := by linarith
  have hx : 0 ≤ L ^ (-2 : ℝ) := Real.rpow_nonneg hLp.le _
  have hx1 : L ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have h := physical_quadratic_weight a k (L ^ (-2 : ℝ)) (‖n‖ / L) ha ha1 hk hx hx1
    (div_nonneg (norm_nonneg _) hLp.le)
  have hw (j : ℝ) : expandingSobolevWeight a j L n ^ 2 =
      (2 * Real.pi * L) ^ 12 * ((L ^ (-2 : ℝ) + (‖n‖ / L) ^ 2) ^ (6 - a) + (‖n‖ / L) ^ (2 * j)) := by
    rw [expandingSobolevWeight_sq a j L hL]
    exact (expandingSobolevWeightSq_original a j L hL n).symm
  have hsq : ((‖n‖ / L) ^ 2 * expandingSobolevWeight a k L n) ^ 2 ≤
      (Real.sqrt (2 ^ (6 - a) + 1) * expandingSobolevWeight a (k + 2) L n) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hw k, hw (k + 2)]
    have hd := mul_le_mul_of_nonneg_left h (show 0 ≤ (2 * Real.pi * L) ^ 12 by positivity)
    nlinarith
  have hl : 0 ≤ (‖n‖ / L) ^ 2 * expandingSobolevWeight a k L n := by
    exact mul_nonneg (sq_nonneg _) (expandingSobolevWeight_pos a k L hL n).le
  have hr : 0 ≤ Real.sqrt (2 ^ (6 - a) + 1) * expandingSobolevWeight a (k + 2) L n :=
    mul_nonneg (Real.sqrt_nonneg _) (expandingSobolevWeight_pos a (k + 2) L hL n).le
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingQuadraticMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniformly bounded multiplier representing two physical derivatives -/

open scoped ENNReal

namespace DefocusingNLS

noncomputable def expandingQuadraticRatio (a k L : ℝ) (n : frequencyLattice) : ℝ :=
  (‖n‖ / L) ^ 2 * expandingSobolevWeight a k L n / expandingSobolevWeight a (k + 2) L n

theorem expandingQuadraticRatio_bounds (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (n : frequencyLattice) :
    0 ≤ expandingQuadraticRatio a k L n ∧
      expandingQuadraticRatio a k L n ≤ Real.sqrt (2 ^ (6 - a) + 1) := by
  constructor
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (expandingSobolevWeight_pos a k L hL n).le)
      (expandingSobolevWeight_pos a (k + 2) L hL n).le
  · exact (div_le_iff₀ (expandingSobolevWeight_pos a (k + 2) L hL n)).mpr
      (expandingSobolevWeight_quadratic a k L ha ha1 hk hL n)

noncomputable def expandingQuadraticVector (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) : FourierL2 :=
  ⟨fun n => (expandingQuadraticRatio a k L n : ℂ) * f n, by
    apply (lp.memℓp ((Real.sqrt (2 ^ (6 - a) + 1) : ℝ) • f)).mono'
    intro n
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, norm_mul,
      Complex.norm_real, abs_of_nonneg (expandingQuadraticRatio_bounds a k L ha ha1 hk hL n).1,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (expandingQuadraticRatio_bounds a k L ha ha1 hk hL n).2
      (norm_nonneg _)⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFourierJetBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform bounds for the physical Fourier jet through order two -/

namespace DefocusingNLS

noncomputable def expandingJetBound (a k : ℝ) : ℝ :=
  expandingEmbeddingBound a (k + 2) + expandingEmbeddingBound a k * Real.sqrt (2 ^ (6 - a) + 1)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingNearbyTransfer
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform transfer between nearby expanding radii -/

open scoped ENNReal

namespace DefocusingNLS

noncomputable def expandingNearbyTransfer (a k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (L M : {R : ℝ // 1 ≤ R}) : FourierL2 →L[ℂ] FourierL2 :=
  (expandingScaleTransfer a k 1 M.1 ha hk le_rfl M.2).comp
    (expandingInverseTransfer a k L.1 ha hk L.2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingOrderedSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Scale-uniform frequency gain for the ordered torus commutator -/

namespace DefocusingNLS

noncomputable def expandingOrderedFactor (a L : ℝ) (N : ℕ) (n : frequencyLattice) : ℝ :=
  (2 * Real.pi) ^ 6 * L ^ (6 - (N : ℝ)) / expandingSobolevWeight a N L n

noncomputable def expandingOrderedDifference (a L : ℝ) (N : ℕ)
    (j : Fin N → Fin 12) (m n : frequencyLattice) : ℂ :=
  (expandingOrderedFactor a L N n : ℂ) *
    (homogeneousOrderedSymbol N j (n + m) - homogeneousOrderedSymbol N j n)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusOrderedEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical ordered components and their principal potential energy

The sum of the squared physical component norms is exactly the high term
of Y_L.  The leading odd-power action has one bound for every derivative
order, using only the profile's pointwise size.
-/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

attribute [local instance] OAI.DefocusingNLS.torusOrderedEnergyMeasureSpace
local instance torusOrderedEnergyProbability_r24fe07_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def expandingOrderedPhysicalEnergy (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) : FourierL2 →L[ℂ] Lp ℂ 2 (volume : Measure T) :=
  torusFourierIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (expandingOrderedFourierEnergy a L N hL j)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProductCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact Fourier kernel of the physical product commutator -/

namespace DefocusingNLS

noncomputable def expandingProductCommutator (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (q f : FourierL2) : FourierL2 :=
  expandingOrderedFourierEnergy a L N hL j (expandingProduct a N L ha ha1 hN hL q f) -
    fourierConvolution (expandingFourierCoefficient a N L q)
      (expandingOrderedFourierEnergy a L N hL j f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProductCommutatorBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniform high-frequency estimate for the actual product commutator -/

open scoped ENNReal

namespace DefocusingNLS

noncomputable def expandingCommutatorMoment (L : ℝ) (N : ℕ)
    (c : frequencyLattice → ℂ) (m : frequencyLattice) : ℝ :=
  ‖c m‖ * (‖m‖ / L) * (2 + ‖m‖ / L) ^ N

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingOrderedCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact principal and commutator splitting of the torus linearization

The remainder below is formed from the actual odd-power derivative and
the actual physical Fourier derivative components.  Its definition adds
no spectral or compactness assumption.
-/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

attribute [local instance] OAI.DefocusingNLS.expandingOrderedCommutatorMeasureSpace
local instance expandingOrderedCommutatorProbability_r24fe07_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def expandingLinearizedPotential (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ) (q : FourierL2) :
    FourierL2 →L[ℝ] FourierL2 :=
  (-Complex.I) • fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) q

noncomputable def expandingOrderedCommutator (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (m : ℕ) (q : FourierL2) (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x : T, ‖expandingUnitTorusFunction a N L q x‖ ^ (2 * m) ≤ M)
    (j : Fin N → Fin 12) : FourierL2 →L[ℝ] Lp ℂ 2 (volume : Measure T) :=
  ((expandingOrderedPhysicalEnergy a L N hL j).restrictScalars ℝ).comp
      (expandingLinearizedPotential a N L ha ha1 hN hL m q) -
    (torusPrincipalPotential m (expandingUnitTorusFunction a N L q)
      (expandingUnitTorusFunction a N L q).continuous M hM hQB).comp
        ((expandingOrderedPhysicalEnergy a L N hL j).restrictScalars ℝ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingOddCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The full scalar odd-power commutator in Fourier coordinates -/

namespace DefocusingNLS

attribute [local irreducible] expandingCircularCoefficient expandingAnticircularCoefficient
  expandingProduct expandingFourierCoefficient expandingOrderedFourierEnergy

noncomputable def expandingOddFourierCommutator (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (m : ℕ) (q f : FourierL2) (j : Fin N → Fin 12) : FourierL2 :=
  expandingOrderedFourierEnergy a L N hL j (expandingLinearizedPotential a N L ha ha1 hN hL m q f) -
    (-Complex.I) •
      (fourierConvolution (expandingFourierCoefficient a N L
        (expandingCircularCoefficient a N L ha ha1 hN hL m q))
          (expandingOrderedFourierEnergy a L N hL j f) +
       fourierConvolution (expandingFourierCoefficient a N L
        (expandingAnticircularCoefficient a N L ha ha1 hN hL m q))
          (fourierConjugate (expandingOrderedFourierEnergy a L N hL j f)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalAmplitude
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The amplitude restoring physical Schrödinger time

For `2 a m = 1`, the factor below has precisely the nonlinear scaling
required by the clock `L⁻² (1 - exp(-s))`.
-/

namespace DefocusingNLS

noncomputable def expandingPhysicalAmplitude (a b L s : ℝ) : ℂ :=
  (L ^ (2 * a) : ℝ) * expandingFreeAmplitude (-a) (-b) s

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalClock
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The inverse clock for the physical Schrödinger solution -/

namespace DefocusingNLS

theorem expandingFreeTime_inverseClock (L t : ℝ) (hL : 0 < L)
    (ht : 0 < 1 - L ^ 2 * t) :
    expandingFreeTime L (expandingInverseClock L t) = t := by
  rw [expandingFreeTime, exp_neg_expandingInverseClock L t ht]
  have hc : L ^ (-2 : ℝ) * L ^ 2 = 1 := by
    rw [mul_comm]
    exact radius_clock_cancel L hL
  calc
    _ = (L ^ (-2 : ℝ) * L ^ 2) * t := by ring
    _ = t := by rw [hc, one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalModeRateBound
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A physical-space bound for the transport and Schrödinger mode rate -/

open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def physicalModeRate (a b R : ℝ) (n : frequencyLattice) (y : E) : ℂ :=
  (-(a : ℂ) + Complex.I * b) - Complex.I * (((‖n‖ / R) ^ 2 : ℝ) : ℂ) +
    ((-R⁻¹ / 2 * ⟪y, (n : E)⟫ : ℝ) : ℂ) * Complex.I

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite physical Fourier sums along a continuous expanding trajectory -/

open Set Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def expandingPhysicalPolynomial (a k L T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (S : Finset frequencyLattice) (y : E) (τ : ℝ) : ℂ :=
  let s := projIcc 0 T hT τ
  ∑ n ∈ S, expandingFourierCoefficient a k (expandingRadius L s) (u s) n *
    spatialFourierCharacter n ((expandingRadius L s)⁻¹ • y)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingStrongEquation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong derivatives for the moving-torus equation

The time-dependent Laplacian loses two Sobolev orders.  After this loss,
continuity of the candidate derivative upgrades the Fourier-mode equation
to a strong Hilbert-space equation.
-/

open Set Filter Topology

namespace DefocusingNLS

noncomputable def expandingReducedField (a b L : ℝ) (u r : ℝ → FourierL2) (t : ℝ) : FourierL2 :=
  (-(a : ℂ) + Complex.I * b) • lowerSobolevInclusion (u t) +
    (L ^ (-2 : ℝ) * Real.exp (-t)) • lowerSobolevGenerator (u t) +
    lowerSobolevInclusion (r t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevDuhamelIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Bochner Duhamel identity and uniqueness of strong Sobolev solutions -/

open Filter Topology Set MeasureTheory

namespace DefocusingNLS

noncomputable def inverseSchrodingerCurve (u : ℝ → FourierL2) (t : ℝ) : FourierL2 :=
  schrodingerFlow (-t) (u t)

noncomputable def physicalSchrodingerForcing (k : ℝ) (hk : 6 < k) (m : ℕ)
    (u : ℝ → FourierL2) (t : ℝ) : FourierL2 :=
  (-Complex.I) • schrodingerFlow (-t) (sobolevOddPower k hk m (u t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalTrajectory
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The constructed moving-scale solution belongs to the maximal physical flow -/

open Set Filter Topology

namespace DefocusingNLS

theorem strictMono_expandingFreeTime (L : ℝ) (hL : 0 < L) :
    StrictMono (expandingFreeTime L) := by
  intro s t hst
  unfold expandingFreeTime
  apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos hL _)
  have he := Real.exp_lt_exp.mpr (neg_lt_neg hst)
  linarith

theorem expanding_clock_denominator_pos (L S t : ℝ) (hL : 0 < L)
    (ht : t ≤ expandingFreeTime L S) : 0 < 1 - L ^ 2 * t := by
  have hc : L ^ 2 * L ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_two, ← Real.rpow_add hL]
    norm_num
  have he : 1 - L ^ 2 * expandingFreeTime L S = Real.exp (-S) := by
    unfold expandingFreeTime
    rw [← mul_assoc, hc]
    ring
  have hle := mul_le_mul_of_nonneg_left ht (sq_nonneg L)
  linarith [Real.exp_pos (-S)]

theorem expandingInverseClock_mem_Icc (L S t : ℝ) (hL : 0 < L)
    (ht : t ∈ Icc 0 (expandingFreeTime L S)) : expandingInverseClock L t ∈ Icc 0 S := by
  have hd := expanding_clock_denominator_pos L S t hL ht.2
  have he := expandingFreeTime_inverseClock L t hL hd
  have hm := strictMono_expandingFreeTime L hL
  constructor
  · apply hm.le_iff_le.mp
    rw [he]
    simpa only [expandingFreeTime, neg_zero, Real.exp_zero, sub_self, mul_zero] using ht.1
  · apply hm.le_iff_le.mp
    simpa only [he] using ht.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPicardContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint continuity of the actual moving-scale Picard operator

The reaction is allowed to vary with the parameter in the topology of joint
point evaluation.  Compactness of the time slab turns this into continuity
of its forcing history.  Together with the strongly continuous free family
and the uniformly bounded Duhamel operator this gives the required path
continuity without an operator-norm assertion for Schrödinger evolution.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

noncomputable def expandingReactionSlab (T : ℝ)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (u : C(Icc (0 : ℝ) T, FourierL2)) : C(Icc (0 : ℝ) T, FourierL2) :=
  ⟨fun t => F (t, u t), F.continuous.comp (continuous_id.prodMk u.continuous)⟩

noncomputable def expandingFreeSlab (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (u₀ : FourierL2) :
    C(Icc (0 : ℝ) T, FourierL2) :=
  ⟨fun t => expandingFreeStep a b k L t ha hk hL t.2.1 u₀, by
    let p : Icc (0 : ℝ) T → ExpandingFreeParameters :=
      fun t => (⟨L, hL⟩, ⟨t.1, t.2.1⟩)
    have hp : Continuous p :=
      continuous_const.prodMk (continuous_subtype_val.subtype_mk _)
    exact (continuous_expandingFreeFamily a b k ha hk u₀).comp hp⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorFourier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual ordered derivative commutator in Fourier variables

The kernel contains the difference of the two ordered symbols. Its derivative
gain is therefore the proved symbol gain, rather than an assumed commutator
estimate.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousOrderedCommutator (N : ℕ) (j : Fin N → Fin 12)
    (V f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  homogeneousOrderedDerivative N j (SchwartzMap.smulLeftCLM ℂ V f) -
    SchwartzMap.smulLeftCLM ℂ V (homogeneousOrderedDerivative N j f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The high-frequency gain for the physical derivative commutator

For a Schwartz input with frequencies above R, the actual commutator costs
only R⁻¹ times its top homogeneous energy. The coefficient is an explicit
integrable Fourier moment of the fixed Schwartz potential.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousCommutatorMoment (N : ℕ) (V : 𝓢(E, ℂ)) (ξ : E) : ℝ :=
  (N + 1 : ℕ) * (3 : ℝ) ^ N * (‖ξ‖ + ‖ξ‖ ^ (N + 1)) * ‖radianFourierKernel V ξ‖

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorRows
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded rows of the frequency-localized commutator

Each row of the actual commutator kernel, after a fixed Schwartz frequency
cutoff, is a bounded functional on the faithful homogeneous space. This
gives pointwise convergence from weak convergence without assuming an
unproved compact operator.
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousCommutatorRowKernel (N : ℕ) (j : Fin N → Fin 12)
    (V χ : 𝓢(E, ℂ)) (ξ η : E) : ℂ :=
  (homogeneousOrderedSymbol N j ξ - homogeneousOrderedSymbol N j η) *
    radianFourierKernel V (ξ - η) * χ η

noncomputable def homogeneousCommutatorRowBound (N : ℕ) (j : Fin N → Fin 12)
    (V χ : 𝓢(E, ℂ)) (ξ : E) : ℝ :=
  (‖homogeneousOrderedSymbol N j ξ‖ * SchwartzMap.seminorm ℝ 0 0 χ +
    SchwartzMap.seminorm ℝ N 0 χ) * SchwartzMap.seminorm ℝ 0 0 (radianFourierKernel V)

theorem homogeneousCommutatorRowKernel_continuous (N : ℕ) (j : Fin N → Fin 12)
    (V χ : 𝓢(E, ℂ)) (ξ : E) : Continuous (homogeneousCommutatorRowKernel N j V χ ξ) := by
  unfold homogeneousCommutatorRowKernel homogeneousOrderedSymbol
  fun_prop

theorem homogeneousCommutatorRowBound_nonneg (N : ℕ) (j : Fin N → Fin 12)
    (V χ : 𝓢(E, ℂ)) (ξ : E) : 0 ≤ homogeneousCommutatorRowBound N j V χ ξ := by
  unfold homogeneousCommutatorRowBound
  positivity

theorem homogeneousCommutatorRowKernel_norm_le (N : ℕ) (j : Fin N → Fin 12)
    (V χ : 𝓢(E, ℂ)) (ξ η : E) :
    ‖homogeneousCommutatorRowKernel N j V χ ξ η‖ ≤
      homogeneousCommutatorRowBound N j V χ ξ := by
  have hχ := SchwartzMap.norm_le_seminorm ℝ χ η
  have hd : ‖homogeneousOrderedSymbol N j η‖ * ‖χ η‖ ≤
      SchwartzMap.seminorm ℝ N 0 χ :=
    (mul_le_mul_of_nonneg_right (homogeneousOrderedSymbol_norm_le N j η) (norm_nonneg _)).trans
      (SchwartzMap.norm_pow_mul_le_seminorm ℝ χ N η)
  have hV := SchwartzMap.norm_le_seminorm ℝ (radianFourierKernel V) (ξ - η)
  calc
    _ = ‖homogeneousOrderedSymbol N j ξ - homogeneousOrderedSymbol N j η‖ *
        ‖χ η‖ * ‖radianFourierKernel V (ξ - η)‖ := by
      simp only [homogeneousCommutatorRowKernel, norm_mul]
      ring
    _ ≤ (‖homogeneousOrderedSymbol N j ξ‖ * ‖χ η‖ +
        ‖homogeneousOrderedSymbol N j η‖ * ‖χ η‖) *
        ‖radianFourierKernel V (ξ - η)‖ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ _ := mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hχ (norm_nonneg _)) hd)
      hV (norm_nonneg _) (by positivity)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolarL2
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact twelve-dimensional polar L² realization

The surface measure is the Haar-induced (unnormalized) sphere measure, and
its radial partner is r^11 dr.  This transfers the already constructed
physical derivatives, without making an additional regularity assumption.
-/

open MeasureTheory Set

namespace DefocusingNLS

noncomputable def physicalSphereMeasure : Measure PhysicalUnitSphere :=
  (volume : Measure (EuclideanSpace ℝ (Fin 12))).toSphere

noncomputable def physicalRadiusMeasure : Measure PhysicalPositiveRadius :=
  Measure.volumeIoiPow 11

instance instIsFiniteMeasureElemEuclideanSpaceRealFinOfNatNatPhysicalUnitSpherePhysicalSphereMeasure : IsFiniteMeasure physicalSphereMeasure := by
  unfold physicalSphereMeasure
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

instance instSigmaFiniteElemRealPhysicalPositiveRadiusPhysicalRadiusMeasure : SigmaFinite physicalRadiusMeasure := by
  unfold physicalRadiusMeasure
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

noncomputable def physicalPolarMeasure : Measure (PhysicalUnitSphere × PhysicalPositiveRadius) :=
  physicalSphereMeasure.prod physicalRadiusMeasure

noncomputable def physicalPolarPoint (p : PhysicalUnitSphere × PhysicalPositiveRadius) :
    EuclideanSpace ℝ (Fin 12) := p.2.1 • p.1.1

/-- Polar coordinates preserve precisely the Cartesian volume measure. -/
theorem measurePreserving_physicalPolarPoint :
    MeasurePreserving physicalPolarPoint physicalPolarMeasure volume := by
  dsimp only [physicalPolarPoint, physicalPolarMeasure, physicalSphereMeasure, physicalRadiusMeasure]
  let E := EuclideanSpace ℝ (Fin 12)
  have hp := MeasurePreserving.symm (homeomorphUnitSphereProd E).toMeasurableEquiv
    (volume.measurePreserving_homeomorphUnitSphereProd (E := E))
  have hs := measurePreserving_subtype_coe
    (μa := (volume : Measure E)) (measurableSet_singleton (0 : E)).compl
  have h := hs.comp hp
  have hdim : Module.finrank ℝ E = 12 := by simp [E]
  change MeasurePreserving (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) =>
    p.2.1 • p.1.1) (volume.toSphere.prod (Measure.volumeIoiPow
      (Module.finrank ℝ E - 1))) (volume.restrict {0}ᶜ) at h
  rw [hdim] at h
  simp only [Nat.reduceSub, restrict_compl_singleton] at h
  exact h

/-- The pullback is a genuine L² isometry, including for nonsmooth completed data. -/
noncomputable def physicalPolarL2 :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 12))) →ₗᵢ[ℂ]
      Lp ℂ 2 physicalPolarMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ physicalPolarPoint measurePreserving_physicalPolarPoint

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffResidualScaling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact normalization of the cutoff residual

The residual has three terms. When
`p = 2m+1` and `2am = 1`, all three have the common physical factor L^(-2-2a).
-/

open scoped SchwartzMap Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def cutoffResidual (m : ℕ) (L : ℝ) (χ : E → ℝ) (Q : E → ℂ)
    (y : E) : ℂ :=
  2 * (L⁻¹ : ℝ) * (∑ j : Fin 12,
    (fderiv ℝ χ (L⁻¹ • y) ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) *
      fderiv ℝ Q y ((EuclideanSpace.basisFun (Fin 12) ℝ) j)) +
    (L⁻¹ ^ (2 : ℕ) : ℝ) * (Δ χ (L⁻¹ • y) : ℂ) * Q y +
    ((χ (L⁻¹ • y) - χ (L⁻¹ • y) ^ (2 * m + 1) : ℝ) : ℂ) * oddPowerNonlinearity m (Q y)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialODEJoin
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Joining two actual ODE solutions at a regular positive radius. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_ode_join {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : ℝ → E) (V : ℝ → E → E) (b : ℝ) (hb : 0 < b)
    (hFc : ContinuousOn F (Icc 0 b))
    (hF : ∀ r ∈ Ioo 0 b, HasDerivAt F (V r (F r)) r)
    (hG : ∀ r, b ≤ r → HasDerivAt G (V r (G r)) r)
    (hmatch : F b=G b) (hV : ContinuousAt (Function.uncurry V) (b,F b)) :
    ∀ r, 0 < r →
      HasDerivAt (fun t => if t ≤ b then F t else G t)
        (V r (if r ≤ b then F r else G r)) r := by
  intro r hr
  rcases lt_trichotomy r b with hlt | heq | hgt
  · rw [ite_eq_left hlt.le]
    apply (hF r ⟨hr,hlt⟩).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hlt] with t ht
    exact ite_eq_left ht.le
  · subst r
    rw [ite_eq_left le_rfl]
    have hFc' : ContinuousWithinAt F (Iio b) b :=
      (hFc b ⟨hb.le,le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hb)
    have hlim : Tendsto (fun t => V t (F t)) (nhdsWithin b (Iio b)) (nhds (V b (F b))) :=
      hV.tendsto.comp (continuousWithinAt_id.prodMk hFc')
    have hlim' : Tendsto (deriv F) (nhdsWithin b (Iio b)) (nhds (V b (F b))) := by
      apply hlim.congr'
      filter_upwards [Ioo_mem_nhdsLT hb] with t ht
      exact (hF t ht).deriv.symm
    have hleft := hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun t ht => (hF t ht).differentiableAt.differentiableWithinAt)
      (hFc'.mono Ioo_subset_Iio_self) (Ioo_mem_nhdsLT hb) hlim'
    have hleft' : HasDerivWithinAt (fun t => if t ≤ b then F t else G t)
        (V b (F b)) (Iic b) b := by
      apply hleft.congr
      · intro t ht
        exact ite_eq_left ht
      · exact ite_eq_left le_rfl
    have hright := hG b le_rfl
    rw [← hmatch] at hright
    have hright' : HasDerivWithinAt (fun t => if t ≤ b then F t else G t)
        (V b (F b)) (Ici b) b := by
      apply hright.hasDerivWithinAt.congr
      · intro t ht
        rcases (show b ≤ t from ht).eq_or_lt with rfl | hlt
        · simpa only [ite_eq_left le_rfl] using hmatch
        · exact ite_eq_right hlt.not_ge
      · simpa only [ite_eq_left le_rfl] using hmatch
    have hh := hleft'.union hright'
    rw [Iic_union_Ici] at hh
    exact hh.hasDerivAt (by simp)
  · rw [ite_eq_right hgt.not_ge]
    apply (hG r hgt.le).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hgt] with t ht
    exact ite_eq_right ht.not_ge

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialOddPowerBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Small polynomial nonlinearities on the subunit annulus used on the exterior. -/

namespace DefocusingNLS

open Filter

theorem radial_oddPower_norm (m : ℕ) (z : ℂ) :
    ‖oddPowerNonlinearity m z‖ = ‖z‖^(2*m+1) := by
  rw [oddPowerNonlinearity_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _),pow_succ]

theorem radial_oddPower_succ (m : ℕ) (z : ℂ) :
    oddPowerNonlinearity (m+1) z=oddPowerNonlinearity m z*star z*z := by
  simp only [oddPowerNonlinearity,pow_succ]
  ring

theorem radial_oddPower_difference (m : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (z w : ℂ) (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖oddPowerNonlinearity m z-oddPowerNonlinearity m w‖ ≤
      (2*(m : ℝ)+1)*ρ^(2*m)*‖z-w‖ := by
  induction m with
  | zero => simp [oddPowerNonlinearity]
  | succ m ih =>
    have hNw : ‖oddPowerNonlinearity m w‖ ≤ ρ^(2*m+1) := by
      rw [radial_oddPower_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) hw _
    have he : oddPowerNonlinearity (m+1) z-oddPowerNonlinearity (m+1) w =
        (oddPowerNonlinearity m z-oddPowerNonlinearity m w)*star z*z+
        oddPowerNonlinearity m w*(star z-star w)*z+
        oddPowerNonlinearity m w*star w*(z-w) := by
      rw [radial_oddPower_succ,radial_oddPower_succ]
      ring
    rw [he]
    calc
      _ ≤ ‖(oddPowerNonlinearity m z-oddPowerNonlinearity m w)*star z*z‖+
          ‖oddPowerNonlinearity m w*(star z-star w)*z‖+
          ‖oddPowerNonlinearity m w*star w*(z-w)‖ := @norm_add₃_le ℂ _ _ _ _
      _ = ‖oddPowerNonlinearity m z-oddPowerNonlinearity m w‖*‖z‖*‖z‖+
          ‖oddPowerNonlinearity m w‖*‖z-w‖*‖z‖+
          ‖oddPowerNonlinearity m w‖*‖w‖*‖z-w‖ := by
        simp only [norm_mul,norm_star,← star_sub]
      _ ≤ ((2*(m : ℝ)+1)*ρ^(2*m)*‖z-w‖)*ρ*ρ+
          ρ^(2*m+1)*‖z-w‖*ρ+ρ^(2*m+1)*ρ*‖z-w‖ := by
        gcongr
      _ = _ := by
        simp only [Nat.mul_add,Nat.mul_one,pow_succ,Nat.cast_add,Nat.cast_one]
        ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDirichletEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial Green kernel solves the twelve-dimensional Poisson equation. -/

open MeasureTheory Set Filter Topology intervalIntegral
namespace DefocusingNLS

theorem radialDirichletKernel_poisson (R : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (r : ℝ) (hr : r ≠ 0) :
    -deriv (deriv (radialDirichletKernel R f)) r-
      11/r*deriv (radialDirichletKernel R f) r=f r := by
  have he : deriv (radialDirichletKernel R f) = fun t => -t*radialAverage f t := by
    funext t
    exact (hasDerivAt_radialDirichletKernel R f hf t).deriv
  have hd := ((hasDerivAt_id r).neg.mul (hasDerivAt_radialAverage f hf r hr)).deriv
  change deriv (fun t : ℝ => -t*radialAverage f t) r = _ at hd
  simp only [Pi.neg_apply,id_eq] at hd
  rw [he,hd]
  dsimp only
  field_simp [hr]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A global Lipschitz extension which agrees with the exterior polynomial near its limiting value. -/

open Set
namespace DefocusingNLS

noncomputable def radialComplexClamp (m : ℂ) (δ : ℝ) (z : ℂ) : ℂ :=
  m + (radialAmplitudeClamp (-δ) δ (z-m).re : ℂ) +
    Complex.I*(radialAmplitudeClamp (-δ) δ (z-m).im : ℂ)

theorem radialComplexClamp_continuous (m : ℂ) (δ : ℝ) :
    Continuous (radialComplexClamp m δ) := by
  unfold radialComplexClamp radialAmplitudeClamp
  fun_prop

theorem radialComplexClamp_eq (m : ℂ) (δ : ℝ) (z : ℂ) (hz : ‖z-m‖ ≤ δ) :
    radialComplexClamp m δ z=z := by
  have hr := (abs_le.mp ((Complex.abs_re_le_norm (z-m)).trans hz))
  have hi := (abs_le.mp ((Complex.abs_im_le_norm (z-m)).trans hz))
  rw [radialComplexClamp,radialAmplitudeClamp_eq _ _ _ hr,
    radialAmplitudeClamp_eq _ _ _ hi]
  have hparts := Complex.re_add_im (z-m)
  linear_combination hparts

theorem radialComplexClamp_bound (m : ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (z : ℂ) :
    ‖radialComplexClamp m δ z‖ ≤ ‖m‖+2*δ := by
  have hcl (x : ℝ) : ‖radialAmplitudeClamp (-δ) δ x‖ ≤ δ := by
    rw [Real.norm_eq_abs,abs_le]
    exact radialAmplitudeClamp_mem _ _ _ (by linarith)
  unfold radialComplexClamp
  calc
    _ ≤ ‖m+(radialAmplitudeClamp (-δ) δ (z-m).re : ℂ)‖+
        ‖Complex.I*(radialAmplitudeClamp (-δ) δ (z-m).im : ℂ)‖ := norm_add_le _ _
    _ ≤ (‖m‖+‖(radialAmplitudeClamp (-δ) δ (z-m).re : ℂ)‖)+
        ‖Complex.I*(radialAmplitudeClamp (-δ) δ (z-m).im : ℂ)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖m‖+2*δ := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
      linarith [hcl (z-m).re,hcl (z-m).im]

theorem radialComplexClamp_difference (m : ℂ) (δ : ℝ) (z w : ℂ) :
    ‖radialComplexClamp m δ z-radialComplexClamp m δ w‖ ≤ 2*‖z-w‖ := by
  have hcl (x y : ℝ) :
      ‖radialAmplitudeClamp (-δ) δ x-radialAmplitudeClamp (-δ) δ y‖ ≤ ‖x-y‖ := by
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using
      (radialAmplitudeClamp_lipschitz (-δ) δ).dist_le_mul x y
  have he : radialComplexClamp m δ z-radialComplexClamp m δ w =
      ((radialAmplitudeClamp (-δ) δ (z-m).re-
        radialAmplitudeClamp (-δ) δ (w-m).re : ℝ) : ℂ)+
      Complex.I*((radialAmplitudeClamp (-δ) δ (z-m).im-
        radialAmplitudeClamp (-δ) δ (w-m).im : ℝ) : ℂ) := by
    unfold radialComplexClamp
    push_cast
    ring
  rw [he]
  calc
    _ ≤ ‖((radialAmplitudeClamp (-δ) δ (z-m).re-
        radialAmplitudeClamp (-δ) δ (w-m).re : ℝ) : ℂ)‖+
      ‖Complex.I*((radialAmplitudeClamp (-δ) δ (z-m).im-
        radialAmplitudeClamp (-δ) δ (w-m).im : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖(z-m).re-(w-m).re‖+‖(z-m).im-(w-m).im‖ := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
      exact add_le_add (hcl _ _) (hcl _ _)
    _ ≤ 2*‖z-w‖ := by
      have hr := Complex.abs_re_le_norm (z-w)
      have hi := Complex.abs_im_le_norm (z-w)
      simp only [Complex.sub_re,Complex.sub_im,sub_sub_sub_cancel_right,Real.norm_eq_abs]
      simpa only [two_mul,Complex.sub_re,Complex.sub_im] using! add_le_add hr hi

noncomputable def radialExteriorCutoffPower (n : ℕ) (m : ℂ) (δ : ℝ) (z : ℂ) : ℂ :=
  oddPowerNonlinearity n (radialComplexClamp m δ z)

theorem radialExteriorCutoffPower_continuous (n : ℕ) (m : ℂ) (δ : ℝ) :
    Continuous (radialExteriorCutoffPower n m δ) :=
  (contDiff_oddPowerNonlinearity n).continuous.comp (radialComplexClamp_continuous m δ)

theorem radialExteriorCutoffPower_eq (n : ℕ) (m : ℂ) (δ : ℝ) (z : ℂ)
    (hz : ‖z-m‖ ≤ δ) :
    radialExteriorCutoffPower n m δ z=oddPowerNonlinearity n z := by
  rw [radialExteriorCutoffPower,radialComplexClamp_eq m δ z hz]

theorem radialExteriorCutoffPower_difference (n : ℕ) (m : ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (z w : ℂ) :
    ‖radialExteriorCutoffPower n m δ z-radialExteriorCutoffPower n m δ w‖ ≤
      (2*(2*(n : ℝ)+1)*(‖m‖+2*δ)^(2*n))*‖z-w‖ := by
  have hp := radial_oddPower_difference n (‖m‖+2*δ) (by positivity)
    (radialComplexClamp m δ z) (radialComplexClamp m δ w)
    (radialComplexClamp_bound m δ hδ z) (radialComplexClamp_bound m δ hδ w)
  calc
    _ ≤ (2*(n : ℝ)+1)*(‖m‖+2*δ)^(2*n)*
        ‖radialComplexClamp m δ z-radialComplexClamp m δ w‖ := hp
    _ ≤ (2*(n : ℝ)+1)*(‖m‖+2*δ)^(2*n)*(2*‖z-w‖) := by
      gcongr
      exact radialComplexClamp_difference m δ z w
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorErrorField
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The precise constant matrix and normalized nonlinear increment in the exterior error equation. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExteriorErrorMatrix_norm (ν : ℂ) (v : ℂ × ℂ) :
    ‖radialExteriorErrorMatrix ν v‖ ≤ radialExteriorMatrixBound ν*‖v‖ := by
  change max ‖v.2‖ ‖-((2*ν+10)*v.2+(ν*(ν+10))*v.1)‖ ≤ _
  apply max_le
  · calc
      _ ≤ ‖v‖ := norm_snd_le v
      _ ≤ radialExteriorMatrixBound ν*‖v‖ := by
        unfold radialExteriorMatrixBound
        nlinarith [norm_nonneg (2*ν+10),norm_nonneg (ν*(ν+10)),norm_nonneg v]
  · rw [norm_neg]
    calc
      _ ≤ ‖(2*ν+10)*v.2‖+‖(ν*(ν+10))*v.1‖ := norm_add_le _ _
      _ = ‖2*ν+10‖*‖v.2‖+‖ν*(ν+10)‖*‖v.1‖ := by rw [norm_mul,norm_mul]
      _ ≤ ‖2*ν+10‖*‖v‖+‖ν*(ν+10)‖*‖v‖ := by
        gcongr
        · exact norm_snd_le v
        · exact norm_fst_le v
      _ ≤ radialExteriorMatrixBound ν*‖v‖ := by
        unfold radialExteriorMatrixBound
        nlinarith [norm_nonneg v]

theorem radialExteriorErrorField_difference (κ L : ℝ) (hL : 0 ≤ L) (ν : ℂ)
    (N : ℂ → ℂ) (hLip : ∀ z w, ‖N z-N w‖ ≤ L*‖z-w‖)
    (f : ℝ → ℂ) (r : ℝ →ᵇ ℂ × ℂ) (t : ℝ) (z w : ℂ × ℂ) :
    ‖radialExteriorErrorField κ ν N f r t z-radialExteriorErrorField κ ν N f r t w‖ ≤
      (radialExteriorMatrixBound ν+L)*‖z-w‖ := by
  have he : radialExteriorErrorField κ ν N f r t z-radialExteriorErrorField κ ν N f r t w =
      radialExteriorErrorMatrix ν (z-w) +
        (0,radialExteriorWeightedIncrement κ N f t z.1-
          radialExteriorWeightedIncrement κ N f t w.1) := by
    simp only [radialExteriorErrorField,map_sub]
    rw [show ((0 : ℂ),radialExteriorWeightedIncrement κ N f t z.1-
        radialExteriorWeightedIncrement κ N f t w.1) =
      (0,radialExteriorWeightedIncrement κ N f t z.1)-
        (0,radialExteriorWeightedIncrement κ N f t w.1) by simp]
    abel
  rw [he]
  calc
    _ ≤ ‖radialExteriorErrorMatrix ν (z-w)‖+
        ‖(0,radialExteriorWeightedIncrement κ N f t z.1-
          radialExteriorWeightedIncrement κ N f t w.1)‖ := norm_add_le _ _
    _ ≤ radialExteriorMatrixBound ν*‖z-w‖+L*‖z-w‖ := by
      apply add_le_add (radialExteriorErrorMatrix_norm ν (z-w))
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
      exact (radialExteriorWeightedIncrement_difference κ L N hLip f t z.1 w.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (z-w)) hL)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorFiniteField
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A global clipped vector field around the free exterior path on a finite interval. -/

namespace DefocusingNLS

noncomputable def radialExteriorFiniteField (ν : ℂ) (n : ℕ) (m : ℝ → ℂ) (δ : ℝ)
    (t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*z.2)+radialExteriorErrorMatrix ν z+
    (0,radialExteriorCutoffPower n (m t) δ z.1)

theorem radialExteriorFiniteField_continuous (ν : ℂ) (n : ℕ) (m : ℝ → ℂ)
    (hm : Continuous m) (δ : ℝ) :
    Continuous (Function.uncurry (radialExteriorFiniteField ν n m δ)) := by
  unfold radialExteriorFiniteField radialExteriorCutoffPower oddPowerNonlinearity
    radialComplexClamp radialAmplitudeClamp Function.uncurry
  fun_prop

theorem radialExteriorFiniteField_eq (ν : ℂ) (n : ℕ) (m : ℝ → ℂ) (δ t : ℝ)
    (z : ℂ × ℂ) (hz : ‖z.1-m t‖ ≤ δ) :
    radialExteriorFiniteField ν n m δ t z=
      (z.2,-(2*ν+10+Complex.I*(Real.exp (2*t)/2 : ℝ))*z.2-
        ν*(ν+10)*z.1+oddPowerNonlinearity n z.1) := by
  rw [radialExteriorFiniteField,radialExteriorCutoffPower_eq n (m t) δ z.1 hz]
  apply Prod.ext
  all_goals simp [radialExteriorErrorMatrix]
  ring

theorem radialExteriorFiniteField_difference (ν : ℂ) (n : ℕ) (m : ℝ → ℂ)
    (δ ρ t : ℝ) (hδ : 0 ≤ δ) (hρ : ‖m t‖+2*δ ≤ ρ) (z w : ℂ × ℂ) :
    ‖radialExteriorFiniteField ν n m δ t z-radialExteriorFiniteField ν n m δ t w‖ ≤
      (radialExteriorMatrixBound ν+Real.exp (2*t)/2+
        2*(2*(n : ℝ)+1)*ρ^(2*n))*‖z-w‖ := by
  have hρ0 : 0 ≤ ρ := (by positivity : 0 ≤ ‖m t‖+2*δ).trans hρ
  have hsplit : radialExteriorFiniteField ν n m δ t z-radialExteriorFiniteField ν n m δ t w=
      radialExteriorErrorMatrix ν (z-w)+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(z-w).2)+
        (0,radialExteriorCutoffPower n (m t) δ z.1-radialExteriorCutoffPower n (m t) δ w.1) := by
    rw [map_sub]
    apply Prod.ext
    all_goals simp [radialExteriorFiniteField]
    ring
  have hd : ‖((0 : ℂ),-Complex.I*(Real.exp (2*t)/2 : ℝ)*(z-w).2)‖ ≤
      Real.exp (2*t)/2*‖z-w‖ := by
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    simp only [norm_mul,norm_neg,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_snd_le (z-w)) (by positivity)
  have hn : ‖((0 : ℂ),radialExteriorCutoffPower n (m t) δ z.1-
      radialExteriorCutoffPower n (m t) δ w.1)‖ ≤ 2*(2*(n : ℝ)+1)*ρ^(2*n)*‖z-w‖ := by
    simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    apply (radialExteriorCutoffPower_difference n (m t) δ hδ z.1 w.1).trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ _) (by positivity)
    · exact norm_fst_le (z-w)
    · positivity
    · positivity
  rw [hsplit]
  calc
    _ ≤ ‖radialExteriorErrorMatrix ν (z-w)‖+
        ‖((0 : ℂ),-Complex.I*(Real.exp (2*t)/2 : ℝ)*(z-w).2)‖+
        ‖((0 : ℂ),radialExteriorCutoffPower n (m t) δ z.1-radialExteriorCutoffPower n (m t) δ w.1)‖ :=
      @norm_add₃_le (ℂ × ℂ) _ _ _ _
    _ ≤ radialExteriorMatrixBound ν*‖z-w‖+Real.exp (2*t)/2*‖z-w‖+
        2*(2*(n : ℝ)+1)*ρ^(2*n)*‖z-w‖ := add_le_add (add_le_add (radialExteriorErrorMatrix_norm ν (z-w)) hd) hn
    _ = _ := by ring


theorem radialExteriorFiniteField_linear_difference (ν μ : ℂ) (n : ℕ) (m : ℝ → ℂ)
    (δ ρ t : ℝ) (hδ : 0 ≤ δ) (hρ : ‖m t‖+2*δ ≤ ρ) (z : ℂ × ℂ) :
    ‖radialExteriorFiniteField ν n m δ t z-
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*z.2)+radialExteriorErrorMatrix μ z)‖ ≤
        radialExteriorMatrixDifference ν μ*‖z‖+ρ^(2*n+1) := by
  have he : radialExteriorFiniteField ν n m δ t z-
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*z.2)+radialExteriorErrorMatrix μ z)=
      (radialExteriorErrorMatrix ν z-radialExteriorErrorMatrix μ z)+
        (0,radialExteriorCutoffPower n (m t) δ z.1) := by
    unfold radialExteriorFiniteField
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add (radialExteriorErrorMatrix_difference ν μ z)
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  simp only [radialExteriorCutoffPower,radial_oddPower_norm]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((radialComplexClamp_bound (m t) δ hδ z.1).trans hρ) _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorFiniteContinuation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Backward finite-interval continuation of the actual clipped exterior equation. -/

open Set
namespace DefocusingNLS

noncomputable def radialExteriorReverseField (ν : ℂ) (n : ℕ) (m : ℝ → ℂ)
    (hm : Continuous m) (δ u T : ℝ) : C((Icc (0 : ℝ) T) × (ℂ × ℂ),ℂ × ℂ) where
  toFun x := -radialExteriorFiniteField ν n m δ (u-(x.1 : ℝ)) x.2
  continuous_toFun := ((radialExteriorFiniteField_continuous ν n m hm δ).comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)).neg

@[simp] theorem radialExteriorReverseField_apply (ν : ℂ) (n : ℕ) (m : ℝ → ℂ)
    (hm : Continuous m) (δ u T : ℝ) (s : Icc (0 : ℝ) T) (z : ℂ × ℂ) :
    radialExteriorReverseField ν n m hm δ u T (s,z)=
      -radialExteriorFiniteField ν n m δ (u-(s : ℝ)) z := rfl

theorem radialExteriorReverseField_lipschitz (ν : ℂ) (n : ℕ) (m : ℝ → ℂ)
    (hm : Continuous m) (δ ρ u T : ℝ) (hδ : 0 ≤ δ)
    (hb : ∀ t ∈ Icc (u-T) u, ‖m t‖+2*δ ≤ ρ)
    (s : Icc (0 : ℝ) T) (z w : ℂ × ℂ) :
    ‖radialExteriorReverseField ν n m hm δ u T (s,z)-
      radialExteriorReverseField ν n m hm δ u T (s,w)‖ ≤
      (radialExteriorMatrixBound ν+Real.exp (2*u)/2+2*(2*(n : ℝ)+1)*ρ^(2*n))*‖z-w‖ := by
  have hs : u-(s : ℝ) ∈ Icc (u-T) u := by constructor <;> linarith [s.2.1,s.2.2]
  have h := radialExteriorFiniteField_difference ν n m δ ρ (u-s) hδ (hb _ hs) z w
  change ‖-radialExteriorFiniteField ν n m δ (u-s) z-
    -radialExteriorFiniteField ν n m δ (u-s) w‖ ≤ _
  rw [neg_sub_neg,norm_sub_rev]
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have he : Real.exp (2*(u-(s : ℝ))) ≤ Real.exp (2*u) := Real.exp_le_exp.mpr (by linarith [s.2.1])
  linarith

theorem exists_radialExterior_clipped_finite (ν : ℂ) (n : ℕ) (m : ℝ → ℂ)
    (hm : Continuous m) (δ ρ u T : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (hb : ∀ t ∈ Icc (u-T) u, ‖m t‖+2*δ ≤ ρ) (x : ℂ × ℂ) :
    ∃ Z : ℝ → ℂ × ℂ, Continuous Z ∧ Z u=x ∧
      ∀ t ∈ Icc (u-T) u, HasDerivAt Z (radialExteriorFiniteField ν n m δ t (Z t)) t := by
  have hρ : 0 ≤ ρ := by
    have h := hb u ⟨by linarith,le_rfl⟩
    exact (add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hδ)).trans h
  let K := radialExteriorMatrixBound ν+Real.exp (2*u)/2+2*(2*(n : ℝ)+1)*ρ^(2*n)
  have hK : 0 ≤ K := by
    dsimp [K]
    have hB := (radialExteriorMatrixBound_pos ν).le
    positivity
  obtain ⟨α,hα,hinit,hd⟩ := exists_radial_finite_solution T hT
    (radialExteriorReverseField ν n m hm δ u T) K hK
    (radialExteriorReverseField_lipschitz ν n m hm δ ρ u T hδ hb) x
  let Z : ℝ → ℂ × ℂ := fun t => α (u-t)
  refine ⟨Z,hα.comp (continuous_const.sub continuous_id),?_,?_⟩
  · simpa only [Z,sub_self] using hinit
  · intro t ht
    have hr : u-t ∈ Icc (0 : ℝ) T := by constructor <;> linarith [ht.1,ht.2]
    have h := (hd (u-t) hr).scomp t ((hasDerivAt_id t).const_sub u)
    refine (h.congr_deriv ?_ : _)
    erw [neg_one_smul ℝ,radialExteriorReverseField_apply,neg_neg]
    simp only [sub_sub_cancel,Z]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorFiniteLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the finite-interval continuation to its free reference. -/

open Set Filter
namespace DefocusingNLS

theorem exists_radialExterior_clipped_limit (ν : ℕ → ℂ) (μ : ℂ)
    (hν : Tendsto ν atTop (nhds μ)) (g : ℝ → ℂ × ℂ) (hg : Continuous g)
    (δ ρ u T : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hρ1 : ρ < 1)
    (hb : ∀ t ∈ Icc (u-T) u, ‖(g t).1‖+2*δ ≤ ρ)
    (hgd : ∀ t ∈ Icc (u-T) u, HasDerivAt g
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(g t).2)+radialExteriorErrorMatrix μ (g t)) t)
    (x : ℕ → ℂ × ℂ) (hx : Tendsto x atTop (nhds (g u))) :
    ∃ Z : ℕ → ℝ → ℂ × ℂ,
      (∀ n, Continuous (Z n) ∧ Z n u=x n ∧ ∀ t ∈ Icc (u-T) u,
        HasDerivAt (Z n) (radialExteriorFiniteField (ν n) n (fun r => (g r).1) δ t (Z n t)) t) ∧
      TendstoUniformlyOn Z g atTop (Icc (u-T) u) := by
  have hgc : Continuous (fun t => (g t).1) := continuous_fst.comp hg
  have hρ : 0 ≤ ρ := (by positivity : 0 ≤ ‖(g u).1‖+2*δ).trans (hb u ⟨by linarith,le_rfl⟩)
  choose Z hZ using (fun n => exists_radialExterior_clipped_finite (ν n) n
    (fun t => (g t).1) hgc δ ρ u T hδ hT hb (x n))
  refine ⟨Z,hZ,?_⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (u-T) u)).exists_bound_of_continuousOn hg.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (g u)).trans (hC u ⟨by linarith,le_rfl⟩)
  let L : ℕ → ℝ := fun n => radialExteriorMatrixBound (ν n)+Real.exp (2*u)/2+
    2*(2*(n : ℝ)+1)*ρ^(2*n)
  let K := radialExteriorMatrixBound μ+Real.exp (2*u)/2+1
  have hK : 0 < K := by dsimp [K]; have := radialExteriorMatrixBound_pos μ; positivity
  have hB : Tendsto (fun n => radialExteriorMatrixBound (ν n)) atTop (nhds (radialExteriorMatrixBound μ)) :=
    (show Continuous radialExteriorMatrixBound by unfold radialExteriorMatrixBound; fun_prop).continuousAt.tendsto.comp hν
  have hL : Tendsto L atTop (nhds (radialExteriorMatrixBound μ+Real.exp (2*u)/2)) := by
    convert (hB.add_const (Real.exp (2*u)/2)).add
      ((radial_oddPower_lipschitz_tendsto ρ hρ hρ1).const_mul 2) using 1
    · funext n; dsimp [L] <;> ring
    · ring_nf
  have hLK : ∀ᶠ n in atTop, L n ≤ K :=
    (hL.eventually (gt_mem_nhds (by dsimp [K] <;> linarith))).mono (fun _ h => h.le)
  let ε : ℕ → ℝ := fun n => radialExteriorMatrixDifference (ν n) μ*C+ρ^(2*n+1)
  have hM : Tendsto (fun n => radialExteriorMatrixDifference (ν n) μ) atTop (nhds 0) := by
    have hc : Continuous (fun v => radialExteriorMatrixDifference v μ) := by
      unfold radialExteriorMatrixDifference
      fun_prop
    have ht : Tendsto (fun n => radialExteriorMatrixDifference (ν n) μ) atTop
        (nhds (radialExteriorMatrixDifference μ μ)) := hc.continuousAt.tendsto.comp hν
    simpa only [radialExteriorMatrixDifference,sub_self,norm_zero,zero_add] using ht

  have hpow : Tendsto (fun n : ℕ => ρ^(2*n+1)) atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ)
      (pow_lt_one₀ hρ hρ1 (by decide : 2 ≠ 0))).mul_const ρ
    convert h using 1
    · funext n; rw [pow_succ,← pow_mul]
    · simp
  have hε : Tendsto ε atTop (nhds 0) := by
    simpa only [ε,zero_mul,zero_add] using (hM.mul_const C).add hpow
  let f : ℕ → ℝ → ℂ × ℂ := fun n s => Z n (u-s)
  let f' : ℕ → ℝ → ℂ × ℂ := fun n s =>
    -radialExteriorFiniteField (ν n) n (fun r => (g r).1) δ (u-s) (Z n (u-s))
  let G : ℝ → ℂ × ℂ := fun s => g (u-s)
  let G' : ℝ → ℂ × ℂ := fun s =>
    -((0,-Complex.I*(Real.exp (2*(u-s))/2 : ℝ)*(g (u-s)).2)+radialExteriorErrorMatrix μ (g (u-s)))
  have htime (s : ℝ) (hs : s ∈ Icc 0 T) : u-s ∈ Icc (u-T) u := by
    constructor <;> linarith [hs.1,hs.2]
  have hfd : ∀ n s, s ∈ Icc 0 T → HasDerivAt (f n) (f' n s) s := by
    intro n s hs
    simpa only [f,f',neg_one_smul] using!
      ((hZ n).2.2 (u-s) (htime s hs)).scomp s ((hasDerivAt_id s).const_sub u)
  have hGd : ∀ s, s ∈ Icc 0 T → HasDerivAt G (G' s) s := by
    intro s hs
    simpa only [G,G',neg_one_smul] using!
      (hgd (u-s) (htime s hs)).scomp s ((hasDerivAt_id s).const_sub u)
  have hinit : Tendsto (fun n => f n 0) atTop (nhds (G 0)) := by
    simpa only [f,G,sub_zero,(hZ _).2.1] using hx
  have hbound : ∀ᶠ n in atTop, 0 ≤ ε n ∧
      ∀ s ∈ Icc 0 T, ‖f' n s-G' s‖ ≤ K*‖f n s-G s‖+ε n := by
    filter_upwards [hLK] with n hn
    refine ⟨by dsimp [ε,radialExteriorMatrixDifference] <;> positivity,?_⟩
    intro s hs
    have hr := htime s hs
    have hlin := radialExteriorFiniteField_linear_difference (ν n) μ n (fun r => (g r).1)
      δ ρ (u-s) hδ (hb _ hr) (g (u-s))
    have hlip := radialExteriorReverseField_lipschitz (ν n) n (fun r => (g r).1) hgc
      δ ρ u T hδ hb ⟨s,hs⟩ (Z n (u-s)) (g (u-s))
    change ‖-radialExteriorFiniteField (ν n) n (fun r => (g r).1) δ (u-s) (Z n (u-s))-
      -((0,-Complex.I*(Real.exp (2*(u-s))/2 : ℝ)*(g (u-s)).2)+radialExteriorErrorMatrix μ (g (u-s)))‖ ≤ _
    rw [neg_sub_neg,norm_sub_rev]
    have hlip' : ‖radialExteriorFiniteField (ν n) n (fun r => (g r).1) δ (u-s) (Z n (u-s))-
        radialExteriorFiniteField (ν n) n (fun r => (g r).1) δ (u-s) (g (u-s))‖ ≤
        L n*‖Z n (u-s)-g (u-s)‖ := by
      simpa only [radialExteriorReverseField_apply,neg_sub_neg,norm_sub_rev,L] using hlip
    let A : (ℂ × ℂ) → ℂ × ℂ := radialExteriorFiniteField (ν n) n (fun r => (g r).1) δ (u-s)
    let v : ℂ × ℂ := (0,-Complex.I*(Real.exp (2*(u-s))/2 : ℝ)*(g (u-s)).2)+
      radialExteriorErrorMatrix μ (g (u-s))
    calc
      _ ≤ ‖A (Z n (u-s))-A (g (u-s))‖+‖A (g (u-s))-v‖ := by
        simpa only [dist_eq_norm] using dist_triangle (A (Z n (u-s))) (A (g (u-s))) v
      _ ≤ L n*‖Z n (u-s)-g (u-s)‖+
          (radialExteriorMatrixDifference (ν n) μ*‖g (u-s)‖+ρ^(2*n+1)) :=
        add_le_add hlip' hlin
      _ ≤ _ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
        · dsimp [ε]
          have hM0 : 0 ≤ radialExteriorMatrixDifference (ν n) μ := by
            unfold radialExteriorMatrixDifference
            positivity
          exact add_le_add (mul_le_mul_of_nonneg_left (hC _ hr) hM0) le_rfl

  have hu := radial_finite_uniform_limit T K hK f f' G G' ε hε hinit
    (fun n => ((hZ n).1.comp (continuous_const.sub continuous_id)).continuousOn)
    (hg.comp (continuous_const.sub continuous_id)).continuousOn hfd hGd hbound
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro r hr
  filter_upwards [hu r hr] with n hn t ht
  have hs : u-t ∈ Icc (0 : ℝ) T := by constructor <;> linarith [ht.1,ht.2]
  simpa only [f,G,sub_sub_cancel] using hn (u-t) hs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorFiniteParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Parameter perturbations of the actual fixed-power finite exterior equation. -/

namespace DefocusingNLS

theorem radialExteriorFiniteField_parameter_difference (ν μ : ℂ) (n : ℕ)
    (m : ℝ → ℂ) (δ t : ℝ) (z : ℂ × ℂ) :
    ‖radialExteriorFiniteField ν n m δ t z-radialExteriorFiniteField μ n m δ t z‖ ≤
      radialExteriorMatrixDifference ν μ*‖z‖ := by
  have he : radialExteriorFiniteField ν n m δ t z-radialExteriorFiniteField μ n m δ t z =
      radialExteriorErrorMatrix ν z-radialExteriorErrorMatrix μ z := by
    unfold radialExteriorFiniteField
    abel
  rw [he]
  exact radialExteriorErrorMatrix_difference ν μ z

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorFiniteContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed-power continuity persists when the outgoing solution is continued backwards. -/

open Set Filter
namespace DefocusingNLS

theorem radialExterior_finite_parameter_limit (n : ℕ) (ν : ℕ → ℂ) (μ : ℂ)
    (hν : Tendsto ν atTop (nhds μ)) (m : ℝ → ℂ) (hm : Continuous m)
    (δ ρ u T : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (hb : ∀ t ∈ Icc (u-T) u, ‖m t‖+2*δ ≤ ρ)
    (Z : ℕ → ℝ → ℂ × ℂ) (g : ℝ → ℂ × ℂ)
    (hZc : ∀ i, Continuous (Z i)) (hgc : Continuous g)
    (hZd : ∀ i t, t ∈ Icc (u-T) u →
      HasDerivAt (Z i) (radialExteriorFiniteField (ν i) n m δ t (Z i t)) t)
    (hgd : ∀ t ∈ Icc (u-T) u,
      HasDerivAt g (radialExteriorFiniteField μ n m δ t (g t)) t)
    (hx : Tendsto (fun i => Z i u) atTop (nhds (g u))) :
    TendstoUniformlyOn Z g atTop (Icc (u-T) u) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (u-T) u)).exists_bound_of_continuousOn
    hgc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (g u)).trans (hC u ⟨by linarith,le_rfl⟩)
  have hρ0 : 0 ≤ ρ := (by positivity : 0 ≤ ‖m u‖+2*δ).trans (hb u ⟨by linarith,le_rfl⟩)
  let L : ℕ → ℝ := fun i => radialExteriorMatrixBound (ν i)+Real.exp (2*u)/2+
    2*(2*(n : ℝ)+1)*ρ^(2*n)
  let K := radialExteriorMatrixBound μ+Real.exp (2*u)/2+2*(2*(n : ℝ)+1)*ρ^(2*n)+1
  have hK : 0 < K := by dsimp [K]; have := radialExteriorMatrixBound_pos μ; positivity
  have hB : Tendsto (fun i => radialExteriorMatrixBound (ν i)) atTop
      (nhds (radialExteriorMatrixBound μ)) :=
    (show Continuous radialExteriorMatrixBound by unfold radialExteriorMatrixBound; fun_prop).continuousAt.tendsto.comp hν
  have hLK : ∀ᶠ i in atTop, L i ≤ K := by
    have he := ((hB.add_const (Real.exp (2*u)/2)).add_const
      (2*(2*(n : ℝ)+1)*ρ^(2*n))).eventually (gt_mem_nhds (show
        radialExteriorMatrixBound μ+Real.exp (2*u)/2+2*(2*(n : ℝ)+1)*ρ^(2*n) < K by
          dsimp [K] <;> linarith))
    exact he.mono (fun i hi => hi.le)
  let ε := fun i => radialExteriorMatrixDifference (ν i) μ*C
  have hε : Tendsto ε atTop (nhds 0) := by
    have hc : Continuous (fun v => radialExteriorMatrixDifference v μ) := by
      unfold radialExteriorMatrixDifference
      fun_prop
    have hh := (hc.continuousAt.tendsto.comp hν).mul_const C
    simpa only [ε,radialExteriorMatrixDifference,sub_self,norm_zero,zero_add,zero_mul] using! hh
  let F := fun i s => Z i (u-s)
  let F' := fun i s => -radialExteriorFiniteField (ν i) n m δ (u-s) (Z i (u-s))
  let G := fun s => g (u-s)
  let G' := fun s => -radialExteriorFiniteField μ n m δ (u-s) (g (u-s))
  have htime (s : ℝ) (hs : s ∈ Icc 0 T) : u-s ∈ Icc (u-T) u := by
    constructor <;> linarith [hs.1,hs.2]
  have hFd : ∀ i s, s ∈ Icc 0 T → HasDerivAt (F i) (F' i s) s := by
    intro i s hs
    simpa only [F,F',neg_one_smul] using!
      (hZd i (u-s) (htime s hs)).scomp s ((hasDerivAt_id s).const_sub u)
  have hGd : ∀ s, s ∈ Icc 0 T → HasDerivAt G (G' s) s := by
    intro s hs
    simpa only [G,G',neg_one_smul] using!
      (hgd (u-s) (htime s hs)).scomp s ((hasDerivAt_id s).const_sub u)
  have hbound : ∀ᶠ i in atTop, 0 ≤ ε i ∧
      ∀ s ∈ Icc 0 T, ‖F' i s-G' s‖ ≤ K*‖F i s-G s‖+ε i := by
    filter_upwards [hLK] with i hi
    refine ⟨by dsimp [ε,radialExteriorMatrixDifference] <;> positivity,?_⟩
    intro s hs
    have hr := htime s hs
    have hpar := radialExteriorFiniteField_parameter_difference (ν i) μ n m δ (u-s) (g (u-s))
    have hlip := radialExteriorReverseField_lipschitz (ν i) n m hm δ ρ u T hδ hb
      ⟨s,hs⟩ (Z i (u-s)) (g (u-s))
    have hlip' : ‖radialExteriorFiniteField (ν i) n m δ (u-s) (Z i (u-s))-
        radialExteriorFiniteField (ν i) n m δ (u-s) (g (u-s))‖ ≤
        L i*‖Z i (u-s)-g (u-s)‖ := by
      simpa only [radialExteriorReverseField_apply,neg_sub_neg,norm_sub_rev,L] using hlip
    change ‖-radialExteriorFiniteField (ν i) n m δ (u-s) (Z i (u-s))-
      -radialExteriorFiniteField μ n m δ (u-s) (g (u-s))‖ ≤ _
    rw [neg_sub_neg,norm_sub_rev]
    calc
      _ ≤ ‖radialExteriorFiniteField (ν i) n m δ (u-s) (Z i (u-s))-
          radialExteriorFiniteField (ν i) n m δ (u-s) (g (u-s))‖+
          ‖radialExteriorFiniteField (ν i) n m δ (u-s) (g (u-s))-
          radialExteriorFiniteField μ n m δ (u-s) (g (u-s))‖ := by
        simpa only [dist_eq_norm] using dist_triangle
          (radialExteriorFiniteField (ν i) n m δ (u-s) (Z i (u-s)))
          (radialExteriorFiniteField (ν i) n m δ (u-s) (g (u-s)))
          (radialExteriorFiniteField μ n m δ (u-s) (g (u-s)))
      _ ≤ L i*‖Z i (u-s)-g (u-s)‖+radialExteriorMatrixDifference (ν i) μ*‖g (u-s)‖ :=
        add_le_add hlip' hpar
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hC _ hr) (by unfold radialExteriorMatrixDifference; positivity))
  have hu := radial_finite_uniform_limit T K hK F F' G G' ε hε
    (by simpa only [F,G,sub_zero] using hx)
    (fun i => ((hZc i).comp (continuous_const.sub continuous_id)).continuousOn)
    (hgc.comp (continuous_const.sub continuous_id)).continuousOn hFd hGd hbound
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro η hη
  filter_upwards [hu η hη] with i hi t ht
  have hs : u-t ∈ Icc (0 : ℝ) T := by constructor <;> linarith [ht.1,ht.2]
  simpa only [F,G,sub_sub_cancel] using hi (u-t) hs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Polynomial residuals for the exterior expansion in x = r⁻². -/

open Polynomial
namespace DefocusingNLS

theorem radialPolynomialPower_difference_dvd (n k : ℕ) (P Q : ℂ[X])
    (h : X^k ∣ Q-P) : X^k ∣ radialPolynomialPower n Q-radialPolynomialPower n P := by
  have hs : X^k ∣ Polynomial.mapRingHom (starRingEnd ℂ) Q-
      Polynomial.mapRingHom (starRingEnd ℂ) P := by
    have hs := map_dvd (Polynomial.mapRingHom (starRingEnd ℂ)) h
    simpa only [map_sub,map_pow,Polynomial.coe_mapRingHom,Polynomial.map_X] using hs
  have hp := h.trans (sub_dvd_pow_sub_pow Q P (n+1))
  have hsp := hs.trans (sub_dvd_pow_sub_pow
    (Polynomial.mapRingHom (starRingEnd ℂ) Q) (Polynomial.mapRingHom (starRingEnd ℂ) P) n)
  unfold radialPolynomialPower
  rw [show Q^(n+1)*(Polynomial.mapRingHom (starRingEnd ℂ) Q)^n-
      P^(n+1)*(Polynomial.mapRingHom (starRingEnd ℂ) P)^n =
      (Q^(n+1)-P^(n+1))*(Polynomial.mapRingHom (starRingEnd ℂ) Q)^n+
      P^(n+1)*((Polynomial.mapRingHom (starRingEnd ℂ) Q)^n-
        (Polynomial.mapRingHom (starRingEnd ℂ) P)^n) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hsp _)

theorem radialExteriorPolynomialResidual_low_difference (ν : ℂ) (n k : ℕ) (P Q : ℂ[X])
    (h : X^(k+1) ∣ Q-P) :
    (radialExteriorPolynomialResidual ν n Q).coeff k-
      (radialExteriorPolynomialResidual ν n P).coeff k =
      -Complex.I*((Q-P).coeff (k+1)*(k+1 : ℕ)) := by
  have he : Q.coeff k=P.coeff k := by
    have he := (X_pow_dvd_iff.mp h) k (Nat.lt_succ_self k)
    rw [coeff_sub] at he
    exact sub_eq_zero.mp he
  have hn : (radialPolynomialPower n Q).coeff k=(radialPolynomialPower n P).coeff k := by
    have hn := X_pow_dvd_iff.mp (radialPolynomialPower_difference_dvd n (k+1) P Q h)
      k (Nat.lt_succ_self k)
    rw [coeff_sub] at hn
    exact sub_eq_zero.mp hn
  simp only [radialExteriorPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative,he,hn]
  push_cast
  ring

theorem radialExteriorPolynomialResidual_update (ν : ℂ) (n j k : ℕ) (P : ℂ[X]) (c : ℂ)
    (hk : k ≤ j) :
    (radialExteriorPolynomialResidual ν n (P+monomial (j+1) c)).coeff k =
      (radialExteriorPolynomialResidual ν n P).coeff k-
        if k=j then Complex.I*((j+1 : ℕ)*c) else 0 := by
  have hd : X^(k+1) ∣ P+monomial (j+1) c-P := by
    apply X_pow_dvd_iff.mpr
    intro d hdk
    have hne : j+1 ≠ d := by omega
    simp [coeff_monomial,hne]
  have he := radialExteriorPolynomialResidual_low_difference ν n k P
    (P+monomial (j+1) c) hd
  by_cases hkj : k=j
  · subst k
    simp only [coeff_monomial,ite_true, if_true,add_sub_cancel_left] at he ⊢
    linear_combination he
  · have hne : j+1 ≠ k+1 := by omega
    simp only [coeff_monomial,hne,ite_false, if_false,add_sub_cancel_left,zero_mul,mul_zero] at he
    simp only [hkj,ite_false, if_false,sub_zero]
    exact sub_eq_zero.mp he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorExpansion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The triangular exterior coefficient construction and its exact residual order. -/

open Polynomial
namespace DefocusingNLS

theorem radialExteriorExpansion_degree (ν : ℂ) (n : ℕ) (m : ℂ) (j : ℕ) :
    (radialExteriorExpansion ν n m j).natDegree ≤ j := by
  induction j with
  | zero => simp [radialExteriorExpansion]
  | succ j ih =>
    exact (natDegree_add_le _ _).trans (max_le (ih.trans (Nat.le_succ j))
      (natDegree_monomial_le _))

theorem radialExteriorExpansion_residual (ν : ℂ) (n : ℕ) (m : ℂ) (j : ℕ) :
    X^j ∣ radialExteriorPolynomialResidual ν n (radialExteriorExpansion ν n m j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    apply X_pow_dvd_iff.mpr
    intro k hk
    have hkj : k ≤ j := by omega
    rw [radialExteriorExpansion,radialExteriorPolynomialResidual_update ν n j k _ _ hkj]
    by_cases he : k=j
    · subst k
      simp only [ite_true, if_true]
      have hj : (j+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have hi : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp
      ring
    · simp only [he,ite_false, if_false,sub_zero]
      exact X_pow_dvd_iff.mp ih k (by omega)

theorem radialExteriorExpansion_coeff_stable (ν : ℂ) (n : ℕ) (m : ℂ) (j k : ℕ)
    (hk : k ≤ j) :
    (radialExteriorExpansion ν n m (j+1)).coeff k=(radialExteriorExpansion ν n m j).coeff k := by
  have hne : j+1 ≠ k := by omega
  simp [radialExteriorExpansion,coeff_add,coeff_monomial,hne]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorExpansionEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The finite exterior expansion has the precise differential residual required by the tail equation. -/

open Polynomial
namespace DefocusingNLS

theorem radialExteriorPolynomialFunction_hasDerivAt (P : ℂ[X]) (t : ℝ) :
    HasDerivAt (radialExteriorPolynomialFunction P)
      (radialExteriorPolynomialFunction (radialPolynomialEuler P) t) t := by
  have hx : HasDerivAt (fun s : ℝ => Real.exp (-2*s)) (-2*Real.exp (-2*t)) t := by
    convert ((hasDerivAt_id t).const_mul (-2)).exp using 1 <;> first | (with_reducible_and_instances rfl) | (simp [mul_comm])
  have hp : HasDerivAt (fun x : ℝ => P.eval (x : ℂ))
      (P.derivative.eval (Real.exp (-2*t) : ℂ)) (Real.exp (-2*t)) := by
    simpa only using! (P.hasDerivAt (Real.exp (-2*t) : ℂ)).comp_ofReal
  have h := hp.scomp t hx
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  simp only [radialExteriorPolynomialFunction,radialPolynomialEuler,eval_mul,eval_C,eval_X,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
  ring

theorem radialPolynomialPower_eval (n : ℕ) (P : ℂ[X]) (x : ℝ) :
    (radialPolynomialPower n P).eval (x : ℂ)=oddPowerNonlinearity n (P.eval (x : ℂ)) := by
  have hc : (Polynomial.mapRingHom (starRingEnd ℂ) P).eval (x : ℂ) =
      star (P.eval (x : ℂ)) := by
    simpa only [Polynomial.coe_mapRingHom,Complex.star_def,Complex.conj_ofReal] using
      (Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (x : ℂ))
  simp only [radialPolynomialPower,eval_mul,eval_pow,hc,oddPowerNonlinearity]

theorem radialExteriorPolynomialResidual_equation (ν : ℂ) (n : ℕ) (P : ℂ[X]) (t : ℝ) :
    radialExteriorPolynomialFunction (radialPolynomialEuler (radialPolynomialEuler P)) t+
      (2*ν+10)*radialExteriorPolynomialFunction (radialPolynomialEuler P) t+
      ν*(ν+10)*radialExteriorPolynomialFunction P t+
      Complex.I*(Real.exp (2*t)/2 : ℝ)*radialExteriorPolynomialFunction (radialPolynomialEuler P) t-
      oddPowerNonlinearity n (radialExteriorPolynomialFunction P t) =
      radialExteriorPolynomialFunction (radialExteriorPolynomialResidual ν n P) t := by
  have he : Real.exp (2*t)*Real.exp (-2*t)=1 := by
    rw [← Real.exp_add]
    simp
  have hei : (Real.exp (2*t) : ℂ)*(Real.exp (-2*t) : ℂ)=1 := by exact_mod_cast he
  simp only [radialExteriorPolynomialFunction,radialExteriorPolynomialResidual,eval_add,eval_sub,
    eval_mul,eval_C,radialPolynomialPower_eval]
  simp only [radialPolynomialEuler,eval_mul,eval_C,eval_X]
  simp only [Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination -Complex.I*P.derivative.eval (Real.exp (-2*t) : ℂ)*hei

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorBoundedExpansion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded extensions of the finite exterior expansion and its normalized residual. -/

open Set Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem boundedRadialPolynomial_nonneg (P : ℂ[X]) (t : ℝ) (ht : 0 ≤ t) :
    boundedRadialPolynomial P t=radialExteriorPolynomialFunction P t := by
  simp only [boundedRadialPolynomial_apply,radialExteriorClampedVariable,max_eq_left ht,
    radialExteriorPolynomialFunction]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorCoefficient
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The explicit triangular recurrence for the exterior coefficients. -/

open Polynomial
namespace DefocusingNLS

theorem radialExteriorPolynomialResidual_top (ν : ℂ) (n j : ℕ) (P : ℂ[X])
    (hP : P.natDegree ≤ j) :
    (radialExteriorPolynomialResidual ν n P).coeff j =
      (ν-2*(j : ℂ))*(ν+10-2*(j : ℂ))*P.coeff j-
        (radialPolynomialPower n P).coeff j := by
  have hz : P.coeff (j+1)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [radialExteriorPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative,hz,zero_mul,mul_zero,sub_zero]
  ring

theorem radialExteriorExpansion_step (ν : ℂ) (n : ℕ) (m : ℂ) (j : ℕ) :
    radialExteriorExpansion ν n m (j+1) =
      radialExteriorExpansion ν n m j+monomial (j+1)
        (((ν-2*(j : ℂ))*(ν+10-2*(j : ℂ))*(radialExteriorExpansion ν n m j).coeff j-
          (radialPolynomialPower n (radialExteriorExpansion ν n m j)).coeff j) /
          (Complex.I*(j+1 : ℕ))) := by
  rw [radialExteriorExpansion,radialExteriorPolynomialResidual_top ν n j _
    (radialExteriorExpansion_degree ν n m j)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolynomialCircleBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coefficient bounds for the nonlinear expansion from a fixed small circle. -/

open Polynomial Set Filter
namespace DefocusingNLS

theorem radialPolynomialPower_circle_bound (P : ℂ[X]) (n : ℕ) (ε ρ : ℝ)
    (hρ : 0 ≤ ρ) (hP : ∀ z : ℂ, ‖z‖=ε → ‖P.eval z‖ ≤ ρ)
    (z : ℂ) (hz : ‖z‖=ε) : ‖(radialPolynomialPower n P).eval z‖ ≤ ρ^(2*n+1) := by
  have hc : (Polynomial.mapRingHom (starRingEnd ℂ) P).eval z=star (P.eval (star z)) := by
    simpa using (Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (star z))
  have hp := hP z hz
  have hpc := hP (star z) (by simpa only [norm_star] using hz)
  simp only [radialPolynomialPower,eval_mul,eval_pow,hc,norm_mul,norm_pow,norm_star]
  calc
    _ ≤ ρ^(n+1)*ρ^n := by gcongr
    _ = ρ^(2*n+1) := by rw [← pow_add]; congr 1; omega

theorem radialPolynomialPower_coefficient_bound (P : ℂ[X]) (n k : ℕ) (ε ρ : ℝ)
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) (hP : ∀ z : ℂ, ‖z‖=ε → ‖P.eval z‖ ≤ ρ) :
    ‖(radialPolynomialPower n P).coeff k‖*ε^k ≤ ρ^(2*n+1) :=
  radialPolynomial_coefficient_scaled_bound _ ε _ hε (pow_nonneg hρ _)
    (radialPolynomialPower_circle_bound P n ε ρ hρ hP) k

theorem radialPolynomialPower_coefficient_tendsto (P : ℕ → ℂ[X]) (k : ℕ) (ε ρ : ℝ)
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hP : ∀ᶠ n : ℕ in atTop, ∀ z, ‖z‖=ε → ‖(P n).eval z‖ ≤ ρ) :
    Tendsto (fun n => (radialPolynomialPower n (P n)).coeff k) atTop (nhds 0) := by
  have hq : ρ^2 < 1 := pow_lt_one₀ hρ hρ1 (by decide : 2 ≠ 0)
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) hq).const_mul (ρ/ε^k)
  simp only [mul_zero] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [hP] with n hn
  have hb := radialPolynomialPower_coefficient_bound (P n) n k ε ρ hε.le hρ hn
  have hb' := (le_div_iff₀ (pow_pos hε k)).mpr hb
  calc
    _ ≤ ρ^(2*n+1)/ε^k := hb'
    _ = (ρ/ε^k)*(ρ^2)^n := by rw [pow_add,pow_one,pow_mul]; ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolynomialPowerLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed coefficients of the odd power vanish for subunit polynomial limits. -/

open Polynomial Set Filter
namespace DefocusingNLS

theorem radialPolynomialPower_coefficient_limit (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d k : ℕ)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ d)
    (hP : ∀ j, j ≤ d → Tendsto (fun n => (P n).coeff j) atTop (nhds (Q.coeff j)))
    (hzero : ‖Q.coeff 0‖ < 1) :
    Tendsto (fun n => (radialPolynomialPower n (P n)).coeff k) atTop (nhds 0) := by
  obtain ⟨B,hB,hbound⟩ := radialPolynomial_coefficients_eventually_bounded P Q d hP
  let ρ₀ : ℝ := (‖Q.coeff 0‖+1)/2
  let ρ₁ : ℝ := (ρ₀+1)/2
  have h01 : ρ₀ < ρ₁ := by dsimp [ρ₀,ρ₁] <;> linarith
  have h1 : ρ₁ < 1 := by dsimp [ρ₀,ρ₁] <;> linarith
  have hpos : 0 ≤ ρ₁ := by dsimp [ρ₀,ρ₁] <;> positivity
  have h0 : ‖Q.coeff 0‖ < ρ₀ := by dsimp [ρ₀] <;> linarith
  have he0 : ∀ᶠ n in atTop, ‖(P n).coeff 0‖ ≤ ρ₀ :=
    ((hP 0 (Nat.zero_le _)).norm.eventually (gt_mem_nhds h0)).mono (fun _ h => h.le)
  obtain ⟨ε,hε,_,hcircle⟩ := exists_radialPolynomial_subunit_circle d B ρ₀ ρ₁ hB h01
  apply radialPolynomialPower_coefficient_tendsto P k ε ρ₁ hε hpos h1
  filter_upwards [hdeg,hbound,he0] with n hn hb hz z he
  exact hcircle (P n) hn hz hb z he.le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorExpansionLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Large-power convergence of every fixed exterior expansion coefficient. -/

open Polynomial Filter
namespace DefocusingNLS

theorem radialExteriorExpansion_coefficient_limit (ν m : ℕ → ℂ) (ν₀ m₀ : ℂ)
    (hν : Tendsto ν atTop (nhds ν₀)) (hm : Tendsto m atTop (nhds m₀)) (hm₀ : ‖m₀‖ < 1)
    (j k : ℕ) :
    Tendsto (fun n => (radialExteriorExpansion (ν n) n (m n) j).coeff k) atTop
      (nhds ((radialFreeExpansion ν₀ m₀ j).coeff k)) := by
  induction j generalizing k with
  | zero =>
    simpa only [radialExteriorExpansion,radialFreeExpansion,coeff_C] using
      (show Tendsto (fun n => if k=0 then m n else 0) atTop
        (nhds (if k=0 then m₀ else 0)) from by split_ifs; exact hm; exact tendsto_const_nhds)
  | succ j ih =>
    have hp : Tendsto (fun n =>
        (radialPolynomialPower n (radialExteriorExpansion (ν n) n (m n) j)).coeff j)
        atTop (nhds 0) := by
      apply radialPolynomialPower_coefficient_limit _ (radialFreeExpansion ν₀ m₀ j) j j
      · exact Eventually.of_forall (fun n => radialExteriorExpansion_degree _ _ _ _)
      · exact fun k _ => ih k
      · simpa only [radialFreeExpansion_constant] using hm₀
    have hc := (((hν.sub_const (2*(j : ℂ))).mul
      ((hν.add_const 10).sub_const (2*(j : ℂ)))).mul (ih j)).sub hp
    have hdiv := hc.div_const (Complex.I*(j+1 : ℕ))
    simp only [sub_zero] at hdiv
    simp only [radialExteriorExpansion_step,radialFreeExpansion,coeff_add,coeff_monomial]
    by_cases hk : j+1=k
    · simp only [hk,ite_true, if_true]
      simpa only [hk] using (ih k).add hdiv
    · simp only [hk,ite_false, if_false,add_zero]
      exact ih k

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorLinearResidual
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The linear part of the formal residual and its large-power limit. -/

open Polynomial Filter
namespace DefocusingNLS

noncomputable def radialExteriorLinearResidual (ν : ℂ) (P : ℂ[X]) : ℂ[X] :=
  radialPolynomialEuler (radialPolynomialEuler P)+C (2*ν+10)*radialPolynomialEuler P+
    C (ν*(ν+10))*P-C Complex.I*P.derivative

theorem radialExteriorLinearResidual_coeff (ν : ℂ) (P : ℂ[X]) (k : ℕ) :
    (radialExteriorLinearResidual ν P).coeff k =
      (ν-2*(k : ℂ))*(ν+10-2*(k : ℂ))*P.coeff k-
        Complex.I*(P.coeff (k+1)*(k+1 : ℕ)) := by
  simp only [radialExteriorLinearResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative]
  push_cast
  ring

theorem radialExteriorLinearResidual_degree (ν : ℂ) (P : ℂ[X]) (d : ℕ)
    (hd : P.natDegree ≤ d) : (radialExteriorLinearResidual ν P).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have h0 : P.coeff k=0 := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk)
  have h1 : P.coeff (k+1)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [radialExteriorLinearResidual_coeff,h0,h1,mul_zero,zero_mul,sub_zero]

theorem radialExteriorLinearResidual_coefficient_limit
    (ν : ℕ → ℂ) (ν₀ : ℂ) (hν : Tendsto ν atTop (nhds ν₀))
    (P : ℕ → ℂ[X]) (Q : ℂ[X])
    (hP : ∀ k, Tendsto (fun n => (P n).coeff k) atTop (nhds (Q.coeff k))) (k : ℕ) :
    Tendsto (fun n => (radialExteriorLinearResidual (ν n) (P n)).coeff k) atTop
      (nhds ((radialExteriorLinearResidual ν₀ Q).coeff k)) := by
  simp only [radialExteriorLinearResidual_coeff]
  exact (((hν.sub_const (2*(k : ℂ))).mul ((hν.add_const 10).sub_const (2*(k : ℂ)))).mul
    (hP k)).sub (((hP (k+1)).mul_const ((k+1 : ℕ) : ℂ)).const_mul Complex.I)

theorem radialExteriorLinearResidual_uniform_limit (ν m : ℕ → ℂ) (ν₀ m₀ : ℂ)
    (hν : Tendsto ν atTop (nhds ν₀)) (hm : Tendsto m atTop (nhds m₀))
    (hm₀ : ‖m₀‖ < 1) (j : ℕ) :
    TendstoUniformlyOn (fun n z =>
        (radialExteriorLinearResidual (ν n) (radialExteriorExpansion (ν n) n (m n) j)).eval z)
      (fun z => (radialExteriorLinearResidual ν₀ (radialFreeExpansion ν₀ m₀ j)).eval z)
      atTop (Metric.closedBall (0 : ℂ) 1) := by
  apply radialPolynomial_eval_tendstoUniformly _ _ j
  · exact Eventually.of_forall (fun n => radialExteriorLinearResidual_degree _ _ _
      (radialExteriorExpansion_degree _ _ _ _))
  · exact radialExteriorLinearResidual_degree _ _ _ (radialFreeExpansion_degree _ _ _)
  · intro k _
    exact radialExteriorLinearResidual_coefficient_limit ν ν₀ hν _ _
      (radialExteriorExpansion_coefficient_limit ν m ν₀ m₀ hν hm hm₀ j) k

theorem radialExteriorLinearResidual_free_divisible (ν m : ℂ) (hm : ‖m‖ < 1) (j : ℕ) :
    X^j ∣ radialExteriorLinearResidual ν (radialFreeExpansion ν m j) := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  let P : ℕ → ℂ[X] := fun n => radialExteriorExpansion ν n m j
  have hc : ∀ k, Tendsto (fun n => (P n).coeff k) atTop
      (nhds ((radialFreeExpansion ν m j).coeff k)) :=
    radialExteriorExpansion_coefficient_limit _ _ ν m tendsto_const_nhds tendsto_const_nhds hm j
  have hL := radialExteriorLinearResidual_coefficient_limit (fun _ : ℕ => ν) ν
    tendsto_const_nhds P _ hc k
  have hN := radialPolynomialPower_coefficient_limit P (radialFreeExpansion ν m j) j k
    (Eventually.of_forall (fun n => radialExteriorExpansion_degree ν n m j))
    (fun k _ => hc k) (by simpa only [radialFreeExpansion_constant] using hm)
  have hlim := hL.sub hN
  simp only [sub_zero] at hlim
  have he : (fun n => (radialExteriorLinearResidual ν (P n)).coeff k-
      (radialPolynomialPower n (P n)).coeff k)=fun _ => (0 : ℂ) := by
    funext n
    exact X_pow_dvd_iff.mp (radialExteriorExpansion_residual ν n m j) k hk
  rw [he] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolynomialSubunitLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform disappearance of the polynomial odd power near a subunit constant term. -/

open Polynomial Set Filter
namespace DefocusingNLS

theorem radialPolynomialPower_uniform_limit (P : ℕ → ℂ[X]) (ε ρ : ℝ)
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hP : ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ ε → ‖(P n).eval z‖ ≤ ρ) :
    TendstoUniformlyOn (fun n z => (radialPolynomialPower n (P n)).eval z)
      (fun _ => 0) atTop (Metric.closedBall (0 : ℂ) ε) := by
  have hq : ρ^2 < 1 := pow_lt_one₀ hρ hρ1 (by decide : 2 ≠ 0)
  have hh : Tendsto (fun n : ℕ => ρ^(2*n+1)) atTop (nhds 0) := by
    convert (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) hq).const_mul ρ using 1
    · funext n
      rw [pow_add,pow_one,pow_mul]
      ring
    · simp
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [hP,hh.eventually (gt_mem_nhds hη)] with n hn hb z hz
  rw [dist_comm,dist_eq_norm,sub_zero]
  have hcircle : ∀ w : ℂ, ‖w‖=ε → ‖(radialPolynomialPower n (P n)).eval w‖ ≤ ρ^(2*n+1) :=
    radialPolynomialPower_circle_bound (P n) n ε ρ hρ (fun w hw => hn w hw.le)
  exact (radialPolynomial_eval_le_of_circle _ ε _ hε hcircle z
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)).trans_lt hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorResidualLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform normalized residuals for the actual exterior expansions as the power grows. -/

open Polynomial Set Filter
namespace DefocusingNLS

theorem radialExteriorPolynomialResidual_eq (ν : ℂ) (n : ℕ) (P : ℂ[X]) :
    radialExteriorPolynomialResidual ν n P=
      radialExteriorLinearResidual ν P-radialPolynomialPower n P := rfl

theorem radialExterior_normalized_residual_limit (ν m : ℕ → ℂ) (ν₀ m₀ : ℂ)
    (hν : Tendsto ν atTop (nhds ν₀)) (hm : Tendsto m atTop (nhds m₀))
    (hm₀ : ‖m₀‖ < 1) (j : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ R : ℕ → ℂ[X], ∃ R₀ : ℂ[X],
      (∀ n, radialExteriorPolynomialResidual (ν n) n (radialExteriorExpansion (ν n) n (m n) j)=X^j*R n) ∧
      radialExteriorLinearResidual ν₀ (radialFreeExpansion ν₀ m₀ j)=X^j*R₀ ∧
      TendstoUniformlyOn (fun n z => (R n).eval z) (fun z => R₀.eval z)
        atTop (Metric.closedBall (0 : ℂ) ε) := by
  classical
  let P : ℕ → ℂ[X] := fun n => radialExteriorExpansion (ν n) n (m n) j
  let Q : ℂ[X] := radialFreeExpansion ν₀ m₀ j
  have hP : ∀ k, Tendsto (fun n => (P n).coeff k) atTop (nhds (Q.coeff k)) :=
    radialExteriorExpansion_coefficient_limit ν m ν₀ m₀ hν hm hm₀ j
  obtain ⟨ε,ρ,hε,hε1,hρ,hρ1,hcircle⟩ := radialPolynomial_eventually_subunit_circle P Q j
    (Eventually.of_forall (fun n => radialExteriorExpansion_degree _ _ _ _))
    (fun k _ => hP k) (by simpa only [Q,radialFreeExpansion_constant] using hm₀)
  have hL := (radialExteriorLinearResidual_uniform_limit ν m ν₀ m₀ hν hm hm₀ j).mono
    (show Metric.closedBall (0 : ℂ) ε ⊆ Metric.closedBall 0 1 from
      fun z hz => Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hz).trans hε1))
  have hN := radialPolynomialPower_uniform_limit P ε ρ hε hρ hρ1 hcircle
  have hres : TendstoUniformlyOn
      (fun n z => (radialExteriorPolynomialResidual (ν n) n (P n)).eval z)
      (fun z => (radialExteriorLinearResidual ν₀ Q).eval z)
      atTop (Metric.closedBall (0 : ℂ) ε) := by
    have hs := hL.sub hN
    change TendstoUniformlyOn
      (fun n z => (radialExteriorLinearResidual (ν n) (P n)).eval z-
        (radialPolynomialPower n (P n)).eval z)
      (fun z => (radialExteriorLinearResidual ν₀ Q).eval z-0)
      atTop (Metric.closedBall (0 : ℂ) ε) at hs
    simpa only [radialExteriorPolynomialResidual_eq,eval_sub,sub_zero] using hs
  have hd : ∀ n, ∃ R : ℂ[X],
      radialExteriorPolynomialResidual (ν n) n (P n)=X^j*R :=
    fun n => radialExteriorExpansion_residual (ν n) n (m n) j
  choose R hR using hd
  obtain ⟨R₀,hR₀⟩ := radialExteriorLinearResidual_free_divisible ν₀ m₀ hm₀ j
  refine ⟨ε,hε,hε1,R,R₀,hR,hR₀,?_⟩
  exact radialPolynomial_quotient_uniform_limit _ R _ R₀ j ε hε hR hR₀ hres

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorBoundedFamily
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Common real-tail extensions of the uniformly convergent polynomial families. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem boundedRadialPolynomialAfter_eq (T : ℝ) (P : ℂ[X]) (t : ℝ) (ht : T ≤ t) :
    boundedRadialPolynomialAfter T P t=radialExteriorPolynomialFunction P t := by
  simp only [boundedRadialPolynomialAfter_apply,radialExteriorTailVariable,max_eq_left ht,
    radialExteriorPolynomialFunction]

theorem boundedRadialResidualAfter_factor (T : ℝ) (P R : ℂ[X]) (j : ℕ)
    (hPR : P=X^j*R) (t : ℝ) (ht : T ≤ t) :
    Real.exp (-(2*(j : ℝ))*t) • boundedRadialResidualAfter T R t =
      (0,-radialExteriorPolynomialFunction P t) := by
  have he : radialExteriorPolynomialFunction P t=
      (Real.exp (-(2*(j : ℝ))*t) : ℂ)*radialExteriorPolynomialFunction R t := by
    simp only [radialExteriorPolynomialFunction,hPR,eval_mul,eval_pow,eval_X]
    congr 1
    rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
    congr 2
    ring
  rw [he,boundedRadialResidualAfter_apply,boundedRadialPolynomialAfter_eq T R t ht]
  apply Prod.ext
  · simp
  · simp [Complex.real_smul]

theorem exists_radialExterior_bounded_residual_family (ν m : ℕ → ℂ) (ν₀ m₀ : ℂ)
    (hν : Tendsto ν atTop (nhds ν₀)) (hm : Tendsto m atTop (nhds m₀))
    (hm₀ : ‖m₀‖ < 1) (j : ℕ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ R : ℕ → ℂ[X], ∃ R₀ : ℂ[X],
      (∀ n, radialExteriorPolynomialResidual (ν n) n (radialExteriorExpansion (ν n) n (m n) j)=X^j*R n) ∧
      radialExteriorLinearResidual ν₀ (radialFreeExpansion ν₀ m₀ j)=X^j*R₀ ∧
      Tendsto (fun n => boundedRadialResidualAfter T (R n)) atTop
        (nhds (boundedRadialResidualAfter T R₀)) := by
  obtain ⟨ε,hε,_,R,R₀,hR,hR₀,hlim⟩ := radialExterior_normalized_residual_limit ν m ν₀ m₀ hν hm hm₀ j
  have hx : Tendsto (fun t : ℝ => Real.exp (-2*t)) atTop (nhds 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)) using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    simp [neg_mul]
  obtain ⟨T,hT,hTe⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hx.eventually (gt_mem_nhds hε))).exists
  exact ⟨T,hT,R,R₀,hR,hR₀,boundedRadialResidualAfter_limit T ε hTe.le R R₀ hlim⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorUnweight
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Removing the exponential weight from the nonlinear exterior error equation. -/

namespace DefocusingNLS

theorem radialExteriorUnweight_hasDerivAt (κ t : ℝ) (ν : ℂ) (N : ℂ → ℂ)
    (f : ℝ → ℂ) (r : ℝ → ℂ × ℂ) (v : ℝ → ℂ × ℂ)
    (hv : HasDerivAt v
      (κ • v t+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v t).2)+
        radialExteriorErrorMatrix ν (v t)+
        (0,radialExteriorWeightedIncrement κ N f t (v t).1)+r t) t) :
    HasDerivAt (radialExteriorUnweight κ v)
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(radialExteriorUnweight κ v t).2)+
        radialExteriorErrorMatrix ν (radialExteriorUnweight κ v t)+
        (0,N (f t+(radialExteriorUnweight κ v t).1)-N (f t))+
        Real.exp (-κ*t) • r t) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-κ*s)) (-κ*Real.exp (-κ*t)) t := by
    convert ((hasDerivAt_id t).const_mul (-κ)).exp using 1 <;> first | (with_reducible_and_instances rfl) | (simp [mul_comm])
  have h := he.smul hv
  apply h.congr_deriv
  have hc : Complex.exp (-((κ : ℂ)*(t : ℂ)))*Complex.exp ((κ : ℂ)*(t : ℂ))=1 := by
    rw [← Complex.exp_add]
    simp
  apply Prod.ext
  · simp [radialExteriorUnweight,radialExteriorErrorMatrix,Complex.real_smul]
    ring
  · simp [radialExteriorUnweight,radialExteriorErrorMatrix,radialExteriorWeightedIncrement,
      Complex.real_smul]
    linear_combination (N (f t+Complex.exp (-((κ : ℂ)*(t : ℂ)))*(v t).1)-N (f t))*hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorJetLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the actual exterior value/derivative jets on a fixed tail. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialPolynomialFunction_uniform_limit (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d : ℕ)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hP : ∀ k, k ≤ d → Tendsto (fun n => (P n).coeff k) atTop (nhds (Q.coeff k))) :
    TendstoUniformlyOn (fun n t => radialExteriorPolynomialFunction (P n) t)
      (radialExteriorPolynomialFunction Q) atTop (Ici (0 : ℝ)) := by
  have hu := radialPolynomial_eval_tendstoUniformly P Q d hdeg hQ hP
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) ε hε] with n hn t ht
  apply hn
  simp only [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  have ht0 : 0 ≤ t := ht
  nlinarith

theorem radialPolynomialEuler_degree (P : ℂ[X]) (d : ℕ) (hd : P.natDegree ≤ d) :
    (radialPolynomialEuler P).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [radialPolynomialEuler_coeff,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk),mul_zero]

theorem radialExteriorUnweight_uniform_limit (κ : ℝ) (hκ : 0 ≤ κ)
    (v : ℕ → ℝ →ᵇ ℂ × ℂ) (w : ℝ →ᵇ ℂ × ℂ) (hv : Tendsto v atTop (nhds w)) :
    TendstoUniformlyOn (fun n => radialExteriorUnweight κ (v n))
      (radialExteriorUnweight κ w) atTop (Ici (0 : ℝ)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hv).eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm,dist_eq_norm]
  change ‖Real.exp (-κ*t) • v n t-Real.exp (-κ*t) • w t‖ < ε
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-κ*t) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have ht0 : 0 ≤ t := ht
    nlinarith)
  have hb := (v n-w).norm_coe_le_norm t
  change ‖v n t-w t‖ ≤ ‖v n-w‖ at hb
  calc
    _ ≤ 1*‖v n t-w t‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ ≤ ‖v n-w‖ := by simpa only [one_mul] using hb
    _ < ε := hn

theorem radialPolynomialJet_uniform_limit (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d : ℕ)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hP : ∀ k, k ≤ d → Tendsto (fun n => (P n).coeff k) atTop (nhds (Q.coeff k))) :
    TendstoUniformlyOn (fun n => radialPolynomialJet (P n)) (radialPolynomialJet Q)
      atTop (Ici (0 : ℝ)) := by
  have h0 := radialPolynomialFunction_uniform_limit P Q d hdeg hQ hP
  have h1 := radialPolynomialFunction_uniform_limit
    (fun n => radialPolynomialEuler (P n)) (radialPolynomialEuler Q) d
    (hdeg.mono (fun n hn => radialPolynomialEuler_degree (P n) d hn))
    (radialPolynomialEuler_degree Q d hQ)
    (fun k hk => by simpa only [radialPolynomialEuler_coeff] using (hP k hk).const_mul (-2*(k : ℂ)))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h0) ε hε,
    (Metric.tendstoUniformlyOn_iff.mp h1) ε hε] with n hn0 hn1 t ht
  exact max_lt (hn0 t ht) (hn1 t ht)

theorem radialExterior_corrected_jet_uniform_limit (κ : ℝ) (hκ : 0 ≤ κ)
    (ν m : ℕ → ℂ) (ν₀ m₀ : ℂ)
    (hν : Tendsto ν atTop (nhds ν₀)) (hm : Tendsto m atTop (nhds m₀)) (hm₀ : ‖m₀‖ < 1)
    (j : ℕ) (v : ℕ → ℝ →ᵇ ℂ × ℂ) (w : ℝ →ᵇ ℂ × ℂ) (hv : Tendsto v atTop (nhds w)) :
    TendstoUniformlyOn
      (fun n t => radialPolynomialJet (radialExteriorExpansion (ν n) n (m n) j) t+
        radialExteriorUnweight κ (v n) t)
      (fun t => radialPolynomialJet (radialFreeExpansion ν₀ m₀ j) t+
        radialExteriorUnweight κ w t) atTop (Ici (0 : ℝ)) := by
  have hP := radialPolynomialJet_uniform_limit
    (fun n => radialExteriorExpansion (ν n) n (m n) j) (radialFreeExpansion ν₀ m₀ j) j
    (Eventually.of_forall (fun n => radialExteriorExpansion_degree _ _ _ _))
    (radialFreeExpansion_degree _ _ _)
    (fun k _ => radialExteriorExpansion_coefficient_limit ν m ν₀ m₀ hν hm hm₀ j k)
  exact hP.add (radialExteriorUnweight_uniform_limit κ hκ v w hv)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed-power continuity of the actual exterior expansion and residual coefficients. -/

open Polynomial Set Filter
namespace DefocusingNLS

theorem continuous_radialPolynomialPower_coeff (P : ℂ × ℂ → ℂ[X])
    (hP : ∀ k, Continuous (fun z => (P z).coeff k)) (n k : ℕ) :
    Continuous (fun z => (radialPolynomialPower n (P z)).coeff k) := by
  apply continuous_radialPolynomial_mul_coeff
    (fun z => (P z)^(n+1))
    (fun z => (Polynomial.mapRingHom (starRingEnd ℂ) (P z))^n)
    (fun j => continuous_radialPolynomial_pow_coeff P hP (n+1) j)
    (fun j => continuous_radialPolynomial_pow_coeff _ ?_ n j) k
  intro j
  simpa only [Polynomial.coe_mapRingHom,coeff_map] using! (hP j).star

theorem continuous_radialExteriorExpansion_coeff (n j k : ℕ) :
    Continuous (fun z : ℂ × ℂ => (radialExteriorExpansion z.1 n z.2 j).coeff k) := by
  induction j generalizing k with
  | zero =>
    simp only [radialExteriorExpansion,coeff_C]
    split_ifs <;> fun_prop
  | succ j ih =>
    simp only [radialExteriorExpansion_step,coeff_add,coeff_monomial]
    apply Continuous.add (ih k)
    split_ifs
    · exact (((continuous_fst.sub continuous_const).mul
        (continuous_fst.add continuous_const |>.sub continuous_const)).mul (ih j) |>.sub
        (continuous_radialPolynomialPower_coeff _ ih n j)).div_const _
    · exact continuous_const

theorem continuous_radialExteriorResidual_coeff (n j k : ℕ) :
    Continuous (fun z : ℂ × ℂ =>
      (radialExteriorPolynomialResidual z.1 n (radialExteriorExpansion z.1 n z.2 j)).coeff k) := by
  simp only [radialExteriorPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative]
  apply Continuous.sub
  · have h₀ := continuous_radialExteriorExpansion_coeff n j k
    have h₁ := continuous_radialExteriorExpansion_coeff n j (k+1)
    fun_prop
  · exact continuous_radialPolynomialPower_coeff _ (continuous_radialExteriorExpansion_coeff n j) n k

theorem radialExteriorExpansion_fixed_power_limit (n j : ℕ)
    (z : ℕ → ℂ × ℂ) (z₀ : ℂ × ℂ) (hz : Tendsto z atTop (nhds z₀)) :
    TendstoUniformlyOn
      (fun i x => (radialExteriorExpansion (z i).1 n (z i).2 j).eval x)
      (fun x => (radialExteriorExpansion z₀.1 n z₀.2 j).eval x)
      atTop (Metric.closedBall (0 : ℂ) 1) := by
  apply radialPolynomial_eval_tendstoUniformly _ _ j
    (Eventually.of_forall (fun i => radialExteriorExpansion_degree _ _ _ _))
    (radialExteriorExpansion_degree _ _ _ _)
  intro k _
  exact (continuous_radialExteriorExpansion_coeff n j k).continuousAt.tendsto.comp hz

theorem radialExteriorBase_fixed_power_limit (n j : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (z : ℕ → ℂ × ℂ) (z₀ : ℂ × ℂ) (hz : Tendsto z atTop (nhds z₀)) :
    Tendsto (fun i => boundedRadialPolynomialAfter T
      (radialExteriorExpansion (z i).1 n (z i).2 j)) atTop
      (nhds (boundedRadialPolynomialAfter T (radialExteriorExpansion z₀.1 n z₀.2 j))) := by
  exact boundedRadialPolynomialAfter_limit T 1
    (Real.exp_le_one_iff.mpr (by nlinarith)) _ _
    (radialExteriorExpansion_fixed_power_limit n j z z₀ hz)

theorem radialExteriorResidual_degree (ν m : ℂ) (n j : ℕ) :
    (radialExteriorPolynomialResidual ν n (radialExteriorExpansion ν n m j)).natDegree ≤
      (2*n+1)*j := by
  let P := radialExteriorExpansion ν n m j
  have hP : P.natDegree ≤ j := radialExteriorExpansion_degree _ _ _ _
  have hE := radialPolynomialEuler_degree P j hP
  have hEE := radialPolynomialEuler_degree (radialPolynomialEuler P) j hE
  have hN : (radialPolynomialPower n P).natDegree ≤ (2*n+1)*j := by
    unfold radialPolynomialPower
    apply natDegree_mul_le.trans
    have hmap : (Polynomial.mapRingHom (starRingEnd ℂ) P).natDegree ≤ j :=
      natDegree_map_le.trans hP
    calc
      _ ≤ (n+1)*j+n*j := add_le_add (natDegree_pow_le_of_le _ hP)
        (natDegree_pow_le_of_le _ hmap)
      _ = _ := by ring
  have hlin : (radialPolynomialEuler (radialPolynomialEuler P)+
      C (2*ν+10)*radialPolynomialEuler P+C (ν*(ν+10))*P-
      C Complex.I*P.derivative).natDegree ≤ j := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · exact (natDegree_add_le _ _).trans
          (max_le hEE ((natDegree_C_mul_le _ _).trans hE))
      · exact (natDegree_C_mul_le _ _).trans hP
    · exact (natDegree_C_mul_le _ _).trans
        ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hP))
  exact (natDegree_sub_le _ _).trans
    (max_le (hlin.trans (by nlinarith [Nat.zero_le (n*j)])) hN)

theorem radialExteriorResidual_fixed_power_limit (n j : ℕ)
    (z : ℕ → ℂ × ℂ) (z₀ : ℂ × ℂ) (hz : Tendsto z atTop (nhds z₀)) :
    TendstoUniformlyOn
      (fun i x => (radialExteriorPolynomialResidual (z i).1 n
        (radialExteriorExpansion (z i).1 n (z i).2 j)).eval x)
      (fun x => (radialExteriorPolynomialResidual z₀.1 n
        (radialExteriorExpansion z₀.1 n z₀.2 j)).eval x)
      atTop (Metric.closedBall (0 : ℂ) 1) := by
  apply radialPolynomial_eval_tendstoUniformly _ _ ((2*n+1)*j)
    (Eventually.of_forall (fun i => radialExteriorResidual_degree _ _ _ _))
    (radialExteriorResidual_degree _ _ _ _)
  intro k _
  exact (continuous_radialExteriorResidual_coeff n j k).continuousAt.tendsto.comp hz

theorem radialExteriorSource_fixed_power_limit (n j : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (z : ℕ → ℂ × ℂ) (z₀ : ℂ × ℂ) (hz : Tendsto z atTop (nhds z₀))
    (R : ℕ → ℂ[X]) (R₀ : ℂ[X])
    (hR : ∀ i, radialExteriorPolynomialResidual (z i).1 n
      (radialExteriorExpansion (z i).1 n (z i).2 j)=X^j*R i)
    (hR₀ : radialExteriorPolynomialResidual z₀.1 n
      (radialExteriorExpansion z₀.1 n z₀.2 j)=X^j*R₀) :
    Tendsto (fun i => boundedRadialResidualAfter T (R i)) atTop
      (nhds (boundedRadialResidualAfter T R₀)) := by
  apply boundedRadialResidualAfter_limit T 1
    (Real.exp_le_one_iff.mpr (by nlinarith)) _ _
  exact radialPolynomial_quotient_uniform_limit _ _ _ _ j 1 (by norm_num) hR hR₀
    (radialExteriorResidual_fixed_power_limit n j z z₀ hz)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorContinuousData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuous bounded data for the fixed-power exterior contraction. -/

open Polynomial Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def radialExteriorResidualQuotient (ν : ℂ) (n : ℕ) (m : ℂ) (j : ℕ) : ℂ[X] :=
  Classical.choose (radialExteriorExpansion_residual ν n m j)

theorem radialExteriorResidualQuotient_spec (ν : ℂ) (n : ℕ) (m : ℂ) (j : ℕ) :
    radialExteriorPolynomialResidual ν n (radialExteriorExpansion ν n m j)=
      X^j*radialExteriorResidualQuotient ν n m j :=
  Classical.choose_spec (radialExteriorExpansion_residual ν n m j)

theorem continuous_radialExteriorBase (n j : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    Continuous (fun z : ℂ × ℂ =>
      boundedRadialPolynomialAfter T (radialExteriorExpansion z.1 n z.2 j)) := by
  apply SeqContinuous.continuous
  intro z z₀ hz
  exact radialExteriorBase_fixed_power_limit n j T hT z z₀ hz

theorem continuous_radialExteriorSource (n j : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    Continuous (fun z : ℂ × ℂ =>
      boundedRadialResidualAfter T (radialExteriorResidualQuotient z.1 n z.2 j)) := by
  apply SeqContinuous.continuous
  intro z z₀ hz
  exact radialExteriorSource_fixed_power_limit n j T hT z z₀ hz _ _
    (fun i => radialExteriorResidualQuotient_spec _ _ _ _)
    (radialExteriorResidualQuotient_spec _ _ _ _)

theorem continuous_radialExteriorPolynomialJet (n j : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Continuous (fun z : ℂ × ℂ => radialPolynomialJet (radialExteriorExpansion z.1 n z.2 j) t) := by
  apply SeqContinuous.continuous
  intro z z₀ hz
  apply (radialPolynomialJet_uniform_limit
    (fun i => radialExteriorExpansion (z i).1 n (z i).2 j)
    (radialExteriorExpansion z₀.1 n z₀.2 j) j
    (Eventually.of_forall (fun _ => radialExteriorExpansion_degree _ _ _ _))
    (radialExteriorExpansion_degree _ _ _ _) ?_).tendsto_at ht
  intro k _
  exact (continuous_radialExteriorExpansion_coeff n j k).continuousAt.tendsto.comp hz

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_OddPowerMixedIncrement
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Mixed increments of the scalar odd-power nonlinearity

The extra factor of the increment preserves the decaying tail weight when
the background profile varies at a fixed power.
-/

open Set Metric

namespace DefocusingNLS

theorem exists_oddPower_derivative_lipschitz (m : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z w : ℂ, ‖z‖ ≤ R → ‖w‖ ≤ R →
      ‖fderiv ℝ (oddPowerNonlinearity m) z -
        fderiv ℝ (oddPowerNonlinearity m) w‖ ≤ C * ‖z - w‖ := by
  have hN := contDiff_oddPowerNonlinearity m
  have hD := (contDiff_infty_iff_fderiv.mp (hN.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).2
  have hDD : Continuous (fderiv ℝ (fderiv ℝ (oddPowerNonlinearity m))) :=
    (contDiff_infty_iff_fderiv.mp hD).2.continuous
  have hnorm : Continuous (fun x : ℂ => ‖fderiv ℝ (fderiv ℝ (oddPowerNonlinearity m)) x‖) := by
    let V := ℂ →L[ℝ] ℂ →L[ℝ] ℂ
    let G : SeminormedAddGroup V := inferInstance
    have hd : @Continuous ℂ V inferInstance G.toUniformSpace.toTopologicalSpace
        (fderiv ℝ (fderiv ℝ (oddPowerNonlinearity m))) := by
      convert! hDD using 1
      all_goals try with_reducible_and_instances rfl
    have hn := (@continuous_norm V G).comp hd
    convert! hn using 1
    all_goals try with_reducible_and_instances rfl
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hnorm.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro z w hz hw
  apply (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hD.differentiable (by simp) x)
  · intro x hx
    have hcx : ‖fderiv ℝ (fderiv ℝ (oddPowerNonlinearity m)) x‖ ≤ C := by
      apply (Real.le_norm_self _).trans
      convert! hC x hx using 1
      all_goals try with_reducible_and_instances rfl
    exact hcx.trans (le_max_left _ _)
  · simpa using hw
  · simpa using hz

/-- For fixed power and a fixed bounded ball, varying the background changes
the nonlinear increment by at most `C * ‖f-g‖ * ‖h‖`. -/
theorem exists_oddPower_mixed_increment_bound (m : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g h : ℂ, ‖f‖ ≤ M → ‖g‖ ≤ M → ‖h‖ ≤ M →
      ‖(oddPowerNonlinearity m (f + h) - oddPowerNonlinearity m f) -
        (oddPowerNonlinearity m (g + h) - oddPowerNonlinearity m g)‖ ≤
        C * ‖f - g‖ * ‖h‖ := by
  obtain ⟨C, hC, hb⟩ := exists_oddPower_derivative_lipschitz m (2 * M)
  refine ⟨C, hC, ?_⟩
  intro f g h hf hg hh
  let F : ℂ → ℂ := fun x => oddPowerNonlinearity m (x + h) - oddPowerNonlinearity m x
  have hF (x : ℂ) : HasFDerivAt F
      (fderiv ℝ (oddPowerNonlinearity m) (x + h) -
        fderiv ℝ (oddPowerNonlinearity m) x) x := by
    have hshift : HasFDerivAt (fun y : ℂ => y + h) (ContinuousLinearMap.id ℝ ℂ) x :=
      (hasFDerivAt_id x).add_const h
    have hN := (contDiff_oddPowerNonlinearity m).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    convert! ((hN (x + h)).hasFDerivAt.comp x hshift).sub (hN x).hasFDerivAt using 1
    all_goals try with_reducible_and_instances rfl
  have hdb : ∀ x ∈ closedBall (0 : ℂ) M,
      ‖fderiv ℝ (oddPowerNonlinearity m) (x + h) -
        fderiv ℝ (oddPowerNonlinearity m) x‖ ≤ C * ‖h‖ := by
    intro x hx
    have hxM : ‖x‖ ≤ M := by simpa using hx
    have hx2 : ‖x‖ ≤ 2 * M := by linarith
    have hxh : ‖x + h‖ ≤ 2 * M := (norm_add_le x h).trans (by linarith)
    simpa only [add_sub_cancel_left] using hb (x + h) x hxh hx2
  have hbound := (convex_closedBall (0 : ℂ) M).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hF x).hasFDerivWithinAt) hdb
    (show g ∈ closedBall (0 : ℂ) M by simpa using hg)
    (show f ∈ closedBall (0 : ℂ) M by simpa using hf)
  change ‖F f - F g‖ ≤ _
  exact hbound.trans_eq (by ring)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Sup-norm convergence of the actual nonlinear tail fixed points to the free one. -/

open Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExterior_tail_fixedPoint_limit
    (κ : ℝ) (ν : ℕ → ℂ) (ν₀ m : ℂ) (δ : ℝ)
    (hν : Tendsto ν atTop (nhds ν₀)) (hδ : 0 ≤ δ) (hsmall : ‖m‖+2*δ < 1)
    (hκ : radialExteriorMatrixBound ν₀ < κ)
    (f : ℕ → ℝ → ℂ) (hf : ∀ n, Continuous (f n))
    (r : ℕ → ℝ →ᵇ ℂ × ℂ) (r₀ : ℝ →ᵇ ℂ × ℂ) (hr : Tendsto r atTop (nhds r₀))
    (v : ℕ → ℝ →ᵇ ℂ × ℂ) (w : ℝ →ᵇ ℂ × ℂ)
    (hv : ∀ᶠ n in atTop, ∀ t, v n t=radialExteriorTailIntegral κ
      (fun s => radialExteriorErrorField κ (ν n) (radialExteriorCutoffPower n m δ) (f n) (r n) s (v n s)) t)
    (hw : ∀ t, w t=radialExteriorTailIntegral κ
      (fun s => radialExteriorErrorMatrix ν₀ (w s)+r₀ s) t) :
    Tendsto v atTop (nhds w) := by
  have hκpos : 0 < κ := (radialExteriorMatrixBound_pos ν₀).trans hκ
  let L : ℕ → ℝ := fun n => radialExteriorMatrixBound (ν n)+radialExteriorCutoffRate n m δ
  let E : ℕ → ℝ := fun n =>
    (radialExteriorMatrixDifference (ν n) ν₀+radialExteriorCutoffRate n m δ)*‖w‖+‖r n-r₀‖
  have hB : Tendsto (fun n => radialExteriorMatrixBound (ν n)) atTop
      (nhds (radialExteriorMatrixBound ν₀)) := by
    have hc : Continuous radialExteriorMatrixBound := by unfold radialExteriorMatrixBound; fun_prop
    exact hc.continuousAt.tendsto.comp hν
  have hD : Tendsto (fun n => radialExteriorMatrixDifference (ν n) ν₀) atTop (nhds 0) := by
    have hc : Continuous (fun z => radialExteriorMatrixDifference z ν₀) := by
      unfold radialExteriorMatrixDifference
      fun_prop
    simpa only [Function.comp_def,radialExteriorMatrixDifference,sub_self,norm_zero,add_zero] using
      hc.continuousAt.tendsto.comp hν
  have hRate := radialExteriorCutoffRate_tendsto m δ hδ hsmall
  have hL : Tendsto L atTop (nhds (radialExteriorMatrixBound ν₀)) := by
    simpa only [L,add_zero] using hB.add hRate
  have hE : Tendsto E atTop (nhds 0) := by
    simpa only [E,add_zero,zero_mul] using
      ((hD.add hRate).mul_const ‖w‖).add (tendsto_iff_norm_sub_tendsto_zero.mp hr)
  have hbound : Tendsto (fun n => E n/(κ-L n)) atTop (nhds 0) := by
    have hb := hE.div (tendsto_const_nhds.sub hL) (sub_pos.mpr hκ).ne'
    change Tendsto (fun n => E n/(κ-L n)) atTop
      (nhds (0/(κ-radialExteriorMatrixBound ν₀))) at hb
    simpa only [zero_div] using hb
  have hLevent : ∀ᶠ n in atTop, L n < κ := hL.eventually (gt_mem_nhds hκ)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hbound
  filter_upwards [hLevent,hv] with n hn hvn
  have hRate0 := radialExteriorCutoffRate_nonneg n m δ
  have hLn : 0 ≤ L n := add_nonneg (radialExteriorMatrixBound_pos (ν n)).le hRate0
  have hEn : 0 ≤ E n := by
    dsimp [E,radialExteriorMatrixDifference]
    positivity
  let N := radialExteriorErrorField κ (ν n) (radialExteriorCutoffPower n m δ) (f n) (r n)
  let M := radialExteriorErrorField κ ν₀ (fun _ => 0) (fun _ => 0) r₀
  have hM : ∀ t z, M t z=radialExteriorErrorMatrix ν₀ z+r₀ t := by
    intro t z
    simp [M,radialExteriorErrorField,radialExteriorWeightedIncrement]
  have hzeroLip : ∀ z u : ℂ, ‖(0 : ℂ)-0‖ ≤ (0 : ℝ)*‖z-u‖ := by simp
  have hcutLip := radialExteriorCutoffPower_difference n m δ hδ
  have hw' : ∀ t, w t=radialExteriorTailIntegral κ (fun s => M s (w s)) t := by
    simpa only [M,radialExteriorErrorField,radialExteriorWeightedIncrement,sub_self,mul_zero,
      Prod.mk_zero_zero,add_zero] using hw
  apply radialExterior_fixedPoint_difference κ (L n) (radialExteriorMatrixBound ν₀)
    ‖r n‖ ‖r₀‖ (E n) hκpos hLn (radialExteriorMatrixBound_pos ν₀).le hn hEn N M
    (radialExteriorErrorField_continuous κ (ν n) _ (radialExteriorCutoffPower_continuous n m δ)
      (f n) (hf n) (r n))
    (radialExteriorErrorField_continuous κ ν₀ _ continuous_const _ continuous_const r₀)
    (fun t => by simpa only [N,radialExteriorErrorField_zero] using (r n).norm_coe_le_norm t)
    (fun t => by simpa only [M,radialExteriorErrorField_zero] using r₀.norm_coe_le_norm t)
    (radialExteriorErrorField_difference κ _ hRate0 (ν n) _ hcutLip (f n) (r n))
    (by simpa only [add_zero] using
      radialExteriorErrorField_difference κ 0 (by norm_num) ν₀ _ hzeroLip (fun _ => 0) r₀)
    (v n) w hvn hw'
  intro t
  rw [hM]
  calc
    _ ≤ (radialExteriorMatrixDifference (ν n) ν₀+radialExteriorCutoffRate n m δ)*‖w t‖+
        ‖r n-r₀‖ := radialExteriorErrorField_linear_difference κ _ (ν n) ν₀ _ hcutLip (f n) (r n) r₀ t (w t)
    _ ≤ E n := by
      apply (add_le_add_iff_right ‖r n-r₀‖).mpr
      exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm t)
        (add_nonneg (by unfold radialExteriorMatrixDifference; positivity) hRate0)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWeightedParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Parameter perturbations of the weighted nonlinear tail increment. -/

namespace DefocusingNLS

theorem radialWeightedIncrement_base_lipschitz
    (n : ℕ) (m : ℂ) (δ κ T W C M : ℝ)
    (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hM : ‖m‖+δ ≤ M) (hsmall : Real.exp (-κ*T)*W ≤ δ/2)
    (hmixed : ∀ a b h : ℂ, ‖a‖ ≤ M → ‖b‖ ≤ M → ‖h‖ ≤ M →
      ‖(oddPowerNonlinearity n (a+h)-oddPowerNonlinearity n a)-
        (oddPowerNonlinearity n (b+h)-oddPowerNonlinearity n b)‖ ≤
          C*‖a-b‖*‖h‖)
    (f g : ℝ → ℂ) (t : ℝ) (z : ℂ)
    (hf : ‖f t-m‖ ≤ δ/2) (hg : ‖g t-m‖ ≤ δ/2) (hz : ‖z‖ ≤ W) :
    ‖radialExteriorWeightedIncrement κ (radialExteriorCutoffPower n m δ) f t z-
      radialExteriorWeightedIncrement κ (radialExteriorCutoffPower n m δ) g t z‖ ≤
      (2*radialExteriorCutoffRate n m δ*Real.exp (κ*T)+C*W)*‖f t-g t‖ := by
  let L := radialExteriorCutoffRate n m δ
  have hL : 0 ≤ L := radialExteriorCutoffRate_nonneg n m δ
  have hLip := radialExteriorCutoffPower_difference n m δ hδ
  let h : ℂ := (Real.exp (-κ*t) : ℂ)*z
  have hn : ‖h‖=Real.exp (-κ*t)*‖z‖ := by
    simp only [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (κ*t)*Real.exp (-κ*t)=1 := by
    rw [← Real.exp_add]
    simp
  have heq : radialExteriorWeightedIncrement κ (radialExteriorCutoffPower n m δ) f t z-
      radialExteriorWeightedIncrement κ (radialExteriorCutoffPower n m δ) g t z =
      (Real.exp (κ*t) : ℂ)*
        ((radialExteriorCutoffPower n m δ (f t+h)-radialExteriorCutoffPower n m δ (f t))-
          (radialExteriorCutoffPower n m δ (g t+h)-radialExteriorCutoffPower n m δ (g t))) := by
    unfold radialExteriorWeightedIncrement
    dsimp [h]
    ring
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  by_cases ht : T ≤ t
  · have hh : ‖h‖ ≤ δ/2 := calc
      _ = Real.exp (-κ*t)*‖z‖ := hn
      _ ≤ Real.exp (-κ*T)*W := mul_le_mul
        (Real.exp_le_exp.mpr (by nlinarith)) hz (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := hsmall
    have hfh : ‖f t+h-m‖ ≤ δ := calc
      _ = ‖(f t-m)+h‖ := by congr 1; ring
      _ ≤ ‖f t-m‖+‖h‖ := norm_add_le _ _
      _ ≤ _ := by linarith
    have hgh : ‖g t+h-m‖ ≤ δ := calc
      _ = ‖(g t-m)+h‖ := by congr 1; ring
      _ ≤ ‖g t-m‖+‖h‖ := norm_add_le _ _
      _ ≤ _ := by linarith
    rw [radialExteriorCutoffPower_eq n m δ _ hfh,
      radialExteriorCutoffPower_eq n m δ _ (hf.trans (by linarith)),
      radialExteriorCutoffPower_eq n m δ _ hgh,
      radialExteriorCutoffPower_eq n m δ _ (hg.trans (by linarith))]
    have hfa : ‖f t‖ ≤ M := calc
      _ ≤ ‖f t-m‖+‖m‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith
    have hga : ‖g t‖ ≤ M := calc
      _ ≤ ‖g t-m‖+‖m‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith
    have hha : ‖h‖ ≤ M := by linarith [norm_nonneg m]
    calc
      _ ≤ Real.exp (κ*t)*(C*‖f t-g t‖*‖h‖) :=
        mul_le_mul_of_nonneg_left (hmixed _ _ _ hfa hga hha) (Real.exp_pos _).le
      _ = C*‖f t-g t‖*‖z‖ := by rw [hn]; calc
        _ = (Real.exp (κ*t)*Real.exp (-κ*t))*(C*‖f t-g t‖*‖z‖) := by ring
        _ = _ := by rw [he,one_mul]
      _ ≤ C*‖f t-g t‖*W := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = (C*W)*‖f t-g t‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hL)
          (Real.exp_pos _).le)) (norm_nonneg _)
  · have hb : ‖(radialExteriorCutoffPower n m δ (f t+h)-radialExteriorCutoffPower n m δ (f t))-
        (radialExteriorCutoffPower n m δ (g t+h)-radialExteriorCutoffPower n m δ (g t))‖ ≤
        2*L*‖f t-g t‖ := by
      have hh : (radialExteriorCutoffPower n m δ (f t+h)-radialExteriorCutoffPower n m δ (f t))-
          (radialExteriorCutoffPower n m δ (g t+h)-radialExteriorCutoffPower n m δ (g t)) =
          (radialExteriorCutoffPower n m δ (f t+h)-radialExteriorCutoffPower n m δ (g t+h))-
            (radialExteriorCutoffPower n m δ (f t)-radialExteriorCutoffPower n m δ (g t)) := by ring
      rw [hh]
      apply (norm_sub_le _ _).trans
      have h₁ := hLip (f t+h) (g t+h)
      have h₂ := hLip (f t) (g t)
      rw [add_sub_add_right_eq_sub] at h₁
      change ‖_‖ ≤ L*‖f t-g t‖ at h₁ h₂
      linarith
    calc
      _ ≤ Real.exp (κ*t)*(2*L*‖f t-g t‖) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ ≤ Real.exp (κ*T)*(2*L*‖f t-g t‖) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
      _ = (2*L*Real.exp (κ*T))*‖f t-g t‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hC hW)) (norm_nonneg _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorParameterLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual weighted tail fixed points at a fixed nonlinearity power. -/

open Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExterior_tail_parameter_limit
    (n : ℕ) (m : ℂ) (δ κ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hmixed : ∀ a b h : ℂ, ‖a‖ ≤ ‖m‖+δ → ‖b‖ ≤ ‖m‖+δ → ‖h‖ ≤ ‖m‖+δ →
      ‖(oddPowerNonlinearity n (a+h)-oddPowerNonlinearity n a)-
        (oddPowerNonlinearity n (b+h)-oddPowerNonlinearity n b)‖ ≤ C*‖a-b‖*‖h‖)
    (ν : ℕ → ℂ) (ν₀ : ℂ) (hν : Tendsto ν atTop (nhds ν₀))
    (hκ : radialExteriorMatrixBound ν₀+radialExteriorCutoffRate n m δ < κ)
    (f : ℕ → ℝ →ᵇ ℂ) (f₀ : ℝ →ᵇ ℂ) (hf : Tendsto f atTop (nhds f₀))
    (hbase : ∀ t, ‖f₀ t-m‖ ≤ δ/4)
    (r : ℕ → ℝ →ᵇ ℂ × ℂ) (r₀ : ℝ →ᵇ ℂ × ℂ) (hr : Tendsto r atTop (nhds r₀))
    (v : ℕ → ℝ →ᵇ ℂ × ℂ) (w : ℝ →ᵇ ℂ × ℂ)
    (hv : ∀ᶠ i in atTop, ∀ t, v i t=radialExteriorTailIntegral κ
      (fun s => radialExteriorErrorField κ (ν i) (radialExteriorCutoffPower n m δ)
        (f i) (r i) s (v i s)) t)
    (hw : ∀ t, w t=radialExteriorTailIntegral κ
      (fun s => radialExteriorErrorField κ ν₀ (radialExteriorCutoffPower n m δ)
        f₀ r₀ s (w s)) t) :
    Tendsto v atTop (nhds w) := by
  let L := radialExteriorCutoffRate n m δ
  have hL : 0 ≤ L := radialExteriorCutoffRate_nonneg n m δ
  have hκ0 : 0 < κ := lt_of_lt_of_le (radialExteriorMatrixBound_pos ν₀)
    (by linarith)
  have hdec : Tendsto (fun t : ℝ => Real.exp (-κ*t)*‖w‖) atTop (nhds 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ0)).mul_const ‖w‖
    simpa only [Function.comp_def,id_eq,neg_mul,zero_mul] using hh
  obtain ⟨T,hT⟩ := (hdec.eventually (gt_mem_nhds (show 0 < δ/2 by positivity))).exists
  let K := 2*L*Real.exp (κ*T)+C*‖w‖
  have hK : 0 ≤ K := by dsimp [K] <;> positivity
  let B := fun i => radialExteriorMatrixBound (ν i)+L
  let E := fun i => radialExteriorMatrixDifference (ν i) ν₀*‖w‖+
    K*‖f i-f₀‖+‖r i-r₀‖
  have hB : Tendsto B atTop (nhds (radialExteriorMatrixBound ν₀+L)) := by
    have hc : Continuous radialExteriorMatrixBound := by unfold radialExteriorMatrixBound; fun_prop
    exact (hc.continuousAt.tendsto.comp hν).add_const L
  have hD : Tendsto (fun i => radialExteriorMatrixDifference (ν i) ν₀) atTop (nhds 0) := by
    have hc : Continuous (fun z => radialExteriorMatrixDifference z ν₀) := by
      unfold radialExteriorMatrixDifference
      fun_prop
    simpa only [Function.comp_def,radialExteriorMatrixDifference,sub_self,norm_zero,add_zero]
      using hc.continuousAt.tendsto.comp hν
  have hE : Tendsto E atTop (nhds 0) := by
    simpa only [E,zero_mul,mul_zero,add_zero] using
      ((hD.mul_const ‖w‖).add ((tendsto_iff_norm_sub_tendsto_zero.mp hf).const_mul K)).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hr)
  have he : ∀ᶠ i in atTop, B i < κ := hB.eventually (gt_mem_nhds hκ)
  have hfnear : ∀ᶠ i in atTop, ∀ t, ‖f i t-m‖ ≤ δ/2 := by
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hf).eventually
      (gt_mem_nhds (show 0 < δ/4 by positivity))] with i hi t
    have hn := (f i-f₀).norm_coe_le_norm t
    have ht := hbase t
    have hb : ‖f i t-m‖ ≤ ‖f i t-f₀ t‖+‖f₀ t-m‖ := by
      simpa only [dist_eq_norm] using dist_triangle (f i t) (f₀ t) m
    change ‖f i t-f₀ t‖ ≤ ‖f i-f₀‖ at hn
    linarith
  have hquot : Tendsto (fun i => E i/(κ-B i)) atTop (nhds 0) := by
    have hh := hE.div (tendsto_const_nhds.sub hB) (sub_pos.mpr hκ).ne'
    simpa only [Pi.div_apply,zero_div] using! hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hquot
  filter_upwards [he,hfnear,hv] with i hi hfi hvi
  let N := radialExteriorErrorField κ (ν i) (radialExteriorCutoffPower n m δ) (f i) (r i)
  let M := radialExteriorErrorField κ ν₀ (radialExteriorCutoffPower n m δ) f₀ r₀
  have hLip := radialExteriorCutoffPower_difference n m δ hδ.le
  apply radialExterior_fixedPoint_difference κ (B i)
    (radialExteriorMatrixBound ν₀+L) ‖r i‖ ‖r₀‖ (E i) hκ0
    (add_nonneg (radialExteriorMatrixBound_pos _).le hL)
    (add_nonneg (radialExteriorMatrixBound_pos _).le hL) hi (by
      dsimp [E,radialExteriorMatrixDifference] <;> positivity) N M
    (radialExteriorErrorField_continuous κ (ν i) _
      (radialExteriorCutoffPower_continuous n m δ) _ (f i).continuous (r i))
    (radialExteriorErrorField_continuous κ ν₀ _
      (radialExteriorCutoffPower_continuous n m δ) _ f₀.continuous r₀)
    (fun t => by simpa only [N,radialExteriorErrorField_zero] using (r i).norm_coe_le_norm t)
    (fun t => by simpa only [M,radialExteriorErrorField_zero] using r₀.norm_coe_le_norm t)
    (radialExteriorErrorField_difference κ L hL (ν i) _ hLip _ _)
    (radialExteriorErrorField_difference κ L hL ν₀ _ hLip _ _)
    (v i) w hvi hw
  intro t
  have hinc := radialWeightedIncrement_base_lipschitz n m δ κ T ‖w‖ C (‖m‖+δ)
    hδ.le hκ0.le (norm_nonneg _) hC le_rfl hT.le hmixed (f i) f₀ t (w t).1
    (hfi t) ((hbase t).trans (by linarith))
    ((norm_fst_le (w t)).trans (w.norm_coe_le_norm t))
  have hinc' : ‖radialExteriorWeightedIncrement κ (radialExteriorCutoffPower n m δ)
      (f i) t (w t).1-radialExteriorWeightedIncrement κ (radialExteriorCutoffPower n m δ)
      f₀ t (w t).1‖ ≤ K*‖f i-f₀‖ :=
    hinc.trans (mul_le_mul_of_nonneg_left ((f i-f₀).norm_coe_le_norm t) hK)
  have heq : N t (w t)-M t (w t) =
      (radialExteriorErrorMatrix (ν i) (w t)-radialExteriorErrorMatrix ν₀ (w t))+
      (0,radialExteriorWeightedIncrement κ (radialExteriorCutoffPower n m δ) (f i) t (w t).1-
        radialExteriorWeightedIncrement κ (radialExteriorCutoffPower n m δ) f₀ t (w t).1)+
      (r i t-r₀ t) := by
    apply Prod.ext <;> dsimp [N,M,radialExteriorErrorField] <;> abel
  rw [heq]
  apply (@norm_add₃_le _ _ _ _ _).trans
  apply add_le_add
  · apply add_le_add
    · exact (radialExteriorErrorMatrix_difference (ν i) ν₀ (w t)).trans
        (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm t) (by
          unfold radialExteriorMatrixDifference; positivity))
    · simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using hinc'
  · exact (r i-r₀).norm_coe_le_norm t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorParameterContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual fixed-power outgoing correction varies continuously with its parameters. -/

open Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem continuous_radialExterior_corrections (S : Set (ℂ × ℂ))
    (n : ℕ) (m : ℂ) (δ κ : ℝ) (hδ : 0 < δ)
    (ν : S → ℂ) (hν : Continuous ν)
    (f : S → ℝ →ᵇ ℂ) (hf : Continuous f)
    (r : S → ℝ →ᵇ ℂ × ℂ) (hr : Continuous r)
    (hκ : ∀ z, radialExteriorMatrixBound (ν z)+radialExteriorCutoffRate n m δ < κ)
    (hbase : ∀ z t, ‖f z t-m‖ ≤ δ/4)
    (v : S → ℝ →ᵇ ℂ × ℂ)
    (hv : ∀ z t, v z t=radialExteriorTailIntegral κ
      (fun s => radialExteriorErrorField κ (ν z) (radialExteriorCutoffPower n m δ)
        (f z) (r z) s (v z s)) t) :
    Continuous v := by
  obtain ⟨C,hC,hbound⟩ := exists_oddPower_mixed_increment_bound n (‖m‖+δ)
    (by positivity)
  apply SeqContinuous.continuous
  intro z z₀ hz
  exact radialExterior_tail_parameter_limit n m δ κ C hδ hC hbound
    (fun i => ν (z i)) (ν z₀) (hν.continuousAt.tendsto.comp hz) (hκ z₀)
    (fun i => f (z i)) (f z₀) (hf.continuousAt.tendsto.comp hz) (hbase z₀)
    (fun i => r (z i)) (r z₀) (hr.continuousAt.tendsto.comp hz)
    (fun i => v (z i)) (v z₀)
    (Eventually.of_forall (fun i => hv (z i))) (hv z₀)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorContinuousTail
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A continuous family of actual fixed-power tail solutions, with canonical polynomial data. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem exists_continuous_radialExterior_corrections (S : Set (ℂ × ℂ))
    (n j : ℕ) (m : ℂ) (δ T : ℝ) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hκ : ∀ z : S, radialExteriorMatrixBound z.val.1+
      radialExteriorCutoffRate n m δ < 2*(j : ℝ))
    (hbase : ∀ (z : S) t,
      ‖boundedRadialPolynomialAfter T (radialExteriorExpansion z.val.1 n z.val.2 j) t-m‖ ≤ δ/4) :
    ∃ v : S → ℝ →ᵇ ℂ × ℂ, Continuous v ∧ ∀ z,
      let f := boundedRadialPolynomialAfter T (radialExteriorExpansion z.val.1 n z.val.2 j)
      let r := boundedRadialResidualAfter T (radialExteriorResidualQuotient z.val.1 n z.val.2 j)
      ‖v z‖ ≤ ‖r‖/(2*(j : ℝ)-
        (radialExteriorMatrixBound z.val.1+radialExteriorCutoffRate n m δ)) ∧
      (∀ t, v z t=radialExteriorTailIntegral (2*(j : ℝ))
        (fun s => radialExteriorErrorField (2*(j : ℝ)) z.val.1
          (radialExteriorCutoffPower n m δ) f r s (v z s)) t) ∧
      ∀ t, HasDerivAt (fun s => v z s)
        ((2*(j : ℝ)) • v z t+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v z t).2)+
          radialExteriorErrorField (2*(j : ℝ)) z.val.1
            (radialExteriorCutoffPower n m δ) f r t (v z t)) t := by
  classical
  let f : S → ℝ →ᵇ ℂ := fun z =>
    boundedRadialPolynomialAfter T (radialExteriorExpansion z.val.1 n z.val.2 j)
  let r : S → ℝ →ᵇ ℂ × ℂ := fun z =>
    boundedRadialResidualAfter T (radialExteriorResidualQuotient z.val.1 n z.val.2 j)
  have hex (z : S) := exists_radialExterior_weighted_ODE (2*(j : ℝ))
    (radialExteriorMatrixBound z.val.1+radialExteriorCutoffRate n m δ) ‖r z‖
    (lt_of_le_of_lt (add_nonneg (radialExteriorMatrixBound_pos _).le
      (radialExteriorCutoffRate_nonneg _ _ _)) (hκ z))
    (add_nonneg (radialExteriorMatrixBound_pos _).le (radialExteriorCutoffRate_nonneg _ _ _))
    (hκ z) (norm_nonneg _)
    (radialExteriorErrorField (2*(j : ℝ)) z.val.1 (radialExteriorCutoffPower n m δ) (f z) (r z))
    (radialExteriorErrorField_continuous _ _ _ (radialExteriorCutoffPower_continuous _ _ _)
      _ (f z).continuous (r z))
    (fun t => by rw [radialExteriorErrorField_zero]; exact (r z).norm_coe_le_norm t)
    (radialExteriorErrorField_difference _ _ (radialExteriorCutoffRate_nonneg _ _ _) _ _
      (radialExteriorCutoffPower_difference n m δ hδ.le) _ _)
  choose v hv using hex
  refine ⟨v,?_,hv⟩
  exact continuous_radialExterior_corrections S n m δ (2*(j : ℝ)) hδ
    (fun z => z.val.1) continuous_subtype_val.fst
    f ((continuous_radialExteriorBase n j T hT).comp continuous_subtype_val)
    r ((continuous_radialExteriorSource n j T hT).comp continuous_subtype_val)
    hκ hbase v (fun z => (hv z).2.1)

theorem continuous_radialExterior_corrected_boundary (S : Set (ℂ × ℂ))
    (n j : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (v : S → ℝ →ᵇ ℂ × ℂ) (hv : Continuous v) :
    Continuous (fun z : S => radialPolynomialJet (radialExteriorExpansion z.val.1 n z.val.2 j) t+
      radialExteriorUnweight (2*(j : ℝ)) (v z) t) := by
  apply ((continuous_radialExteriorPolynomialJet n j t ht).comp continuous_subtype_val).add
  have he : Continuous (fun z => v z t) := by
    convert! (BoundedContinuousFunction.lipschitz_eval_const t).continuous.comp hv using 1
    all_goals try with_reducible_and_instances rfl
  change Continuous (fun z : S => Real.exp (-(2*(j : ℝ))*t) • v z t)
  exact (continuous_const : Continuous (fun _ : S => Real.exp (-(2*(j : ℝ))*t))).smul he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorCorrection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Correcting the finite expansion gives the original nonlinear slow-profile equation. -/

namespace DefocusingNLS

open Polynomial

theorem radialExterior_corrected_jet (ν : ℂ) (n : ℕ) (P : ℂ[X])
    (Y : ℝ → ℂ × ℂ) (t : ℝ)
    (hY : HasDerivAt Y
      ((Y t).2,
        -Complex.I*(Real.exp (2*t)/2 : ℝ)*(Y t).2-(2*ν+10)*(Y t).2-
          ν*(ν+10)*(Y t).1+
          oddPowerNonlinearity n (radialExteriorPolynomialFunction P t+(Y t).1)-
          oddPowerNonlinearity n (radialExteriorPolynomialFunction P t)-
          radialExteriorPolynomialFunction (radialExteriorPolynomialResidual ν n P) t) t) :
    HasDerivAt (fun s => radialExteriorPolynomialFunction P s+(Y s).1)
      (radialExteriorPolynomialFunction (radialPolynomialEuler P) t+(Y t).2) t ∧
    HasDerivAt (fun s => radialExteriorPolynomialFunction (radialPolynomialEuler P) s+(Y s).2)
      (-(2*ν+10+Complex.I*(Real.exp (2*t)/2 : ℝ))*
          (radialExteriorPolynomialFunction (radialPolynomialEuler P) t+(Y t).2)-
        ν*(ν+10)*(radialExteriorPolynomialFunction P t+(Y t).1)+
        oddPowerNonlinearity n (radialExteriorPolynomialFunction P t+(Y t).1)) t := by
  have hY1 : HasDerivAt (fun s => (Y s).1) (Y t).2 t :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hY
  have hY2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hY
  refine ⟨(radialExteriorPolynomialFunction_hasDerivAt P t).add hY1,?_⟩
  apply ((radialExteriorPolynomialFunction_hasDerivAt (radialPolynomialEuler P) t).add hY2).congr_deriv
  change radialExteriorPolynomialFunction (radialPolynomialEuler (radialPolynomialEuler P)) t+
    (-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Y t).2-(2*ν+10)*(Y t).2-
      ν*(ν+10)*(Y t).1+
      oddPowerNonlinearity n (radialExteriorPolynomialFunction P t+(Y t).1)-
      oddPowerNonlinearity n (radialExteriorPolynomialFunction P t)-
      radialExteriorPolynomialFunction (radialExteriorPolynomialResidual ν n P) t) = _
  linear_combination radialExteriorPolynomialResidual_equation ν n P t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailRemoval
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Remove the exterior cutoff using a common tail neighborhood. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExterior_tail_cutoff_removal (ν m : ℂ) (n j : ℕ) (δ T : ℝ)
    (P R : ℂ[X]) (hR : radialExteriorPolynomialResidual ν n P=X^j*R)
    (v : ℝ →ᵇ ℂ × ℂ) (t : ℝ) (ht : T ≤ t)
    (hP : ‖radialExteriorPolynomialFunction P t-m‖ ≤ δ)
    (hF : ‖radialExteriorPolynomialFunction P t+
      (radialExteriorUnweight (2*(j : ℝ)) v t).1-m‖ ≤ δ)
    (hv : HasDerivAt (fun s => v s)
      ((2*(j : ℝ)) • v t+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v t).2)+
        radialExteriorErrorField (2*(j : ℝ)) ν (radialExteriorCutoffPower n m δ)
          (boundedRadialPolynomialAfter T P) (boundedRadialResidualAfter T R) t (v t)) t) :
    let Y := radialExteriorUnweight (2*(j : ℝ)) v
    HasDerivAt (fun s => radialExteriorPolynomialFunction P s+(Y s).1)
      (radialExteriorPolynomialFunction (radialPolynomialEuler P) t+(Y t).2) t ∧
    HasDerivAt (fun s => radialExteriorPolynomialFunction (radialPolynomialEuler P) s+(Y s).2)
      (-(2*ν+10+Complex.I*(Real.exp (2*t)/2 : ℝ))*
          (radialExteriorPolynomialFunction (radialPolynomialEuler P) t+(Y t).2)-
        ν*(ν+10)*(radialExteriorPolynomialFunction P t+(Y t).1)+
        oddPowerNonlinearity n (radialExteriorPolynomialFunction P t+(Y t).1)) t := by
  intro Y
  have hvt : HasDerivAt (fun s => v s)
      ((2*(j : ℝ)) • v t+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v t).2)+
        radialExteriorErrorMatrix ν (v t)+
        (0,radialExteriorWeightedIncrement (2*(j : ℝ)) (radialExteriorCutoffPower n m δ)
          (boundedRadialPolynomialAfter T P) t (v t).1)+boundedRadialResidualAfter T R t) t := by
    simpa only [radialExteriorErrorField,add_assoc] using hv
  have hyt := radialExteriorUnweight_hasDerivAt (2*(j : ℝ)) t ν
    (radialExteriorCutoffPower n m δ) (boundedRadialPolynomialAfter T P)
    (boundedRadialResidualAfter T R) v hvt
  change HasDerivAt Y _ t at hyt
  rw [boundedRadialPolynomialAfter_eq T P t ht] at hyt
  rw [radialExteriorCutoffPower_eq n m δ _ hP,
    radialExteriorCutoffPower_eq n m δ _ hF] at hyt
  rw [boundedRadialResidualAfter_factor T _ R j hR t ht] at hyt
  have hy : HasDerivAt Y
      ((Y t).2,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Y t).2-
        (2*ν+10)*(Y t).2-ν*(ν+10)*(Y t).1+
        oddPowerNonlinearity n (radialExteriorPolynomialFunction P t+(Y t).1)-
        oddPowerNonlinearity n (radialExteriorPolynomialFunction P t)-
        radialExteriorPolynomialFunction (radialExteriorPolynomialResidual ν n P) t) t := by
    apply hyt.congr_deriv
    apply Prod.ext <;> simp [radialExteriorErrorMatrix] <;> ring
  exact radialExterior_corrected_jet ν n P Y t hy

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorLocalFamily
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonvanishing outgoing family on an open parameter neighborhood, at fixed power. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem exists_radialExterior_local_family_order (ν₀ m₀ : ℂ) (n : ℕ) (δ : ℝ) (J : ℕ)
    (hδ : 0 < δ) (hδm : δ < ‖m₀‖) :
    ∃ S : Set (ℂ × ℂ), IsOpen S ∧ (ν₀,m₀) ∈ S ∧
      ∃ T : ℝ, 0 ≤ T ∧ ∃ j : ℕ, J ≤ j ∧ ∃ v : S → ℝ →ᵇ ℂ × ℂ,
        Continuous v ∧
        (∀ z : S, radialExteriorMatrixBound z.val.1+
          radialExteriorCutoffRate n m₀ δ < 2*(j : ℝ)) ∧
        (∀ z : S, ‖z.val.2-m₀‖ ≤ δ/4) ∧
        let Z := fun (z : S) t => radialPolynomialJet
          (radialExteriorExpansion z.val.1 n z.val.2 j) t+
            radialExteriorUnweight (2*(j : ℝ)) (v z) t
        (∀ t, T ≤ t → Continuous (fun z => Z z t)) ∧
        (∀ z, Tendsto (Z z) atTop (nhds (z.val.2,0))) ∧
        ∀ z t, T ≤ t → (Z z t).1 ≠ 0 ∧
          HasDerivAt (fun s => (Z z s).1) (Z z t).2 t ∧
          HasDerivAt (fun s => (Z z s).2)
            (-(2*z.val.1+10+Complex.I*(Real.exp (2*t)/2 : ℝ))*(Z z t).2-
              z.val.1*(z.val.1+10)*(Z z t).1+oddPowerNonlinearity n (Z z t).1) t := by
  let L := radialExteriorCutoffRate n m₀ δ
  obtain ⟨j,hj⟩ := exists_nat_gt (max ((radialExteriorMatrixBound ν₀+L+2)/2) (J : ℝ))
  have hjbound := lt_of_le_of_lt (le_max_left ((radialExteriorMatrixBound ν₀+L+2)/2) (J : ℝ)) hj
  have hJ : J ≤ j := by exact_mod_cast (le_max_right ((radialExteriorMatrixBound ν₀+L+2)/2) (J : ℝ)).trans hj.le
  let κ : ℝ := 2*(j : ℝ)
  have hκ : radialExteriorMatrixBound ν₀+L+2 < κ := by dsimp [κ] <;> linarith
  have hκ0 : 0 < κ := by
    have := radialExteriorMatrixBound_pos ν₀
    have := radialExteriorCutoffRate_nonneg n m₀ δ
    dsimp [L] at hκ
    linarith
  let P := fun z : ℂ × ℂ => radialExteriorExpansion z.1 n z.2 j
  let f := fun z : ℂ × ℂ => boundedRadialPolynomialAfter 0 (P z)
  let r := fun z : ℂ × ℂ => boundedRadialResidualAfter 0
    (radialExteriorResidualQuotient z.1 n z.2 j)
  let M : ℝ := ‖r (ν₀,m₀)‖+1
  have hM : 0 < M := by dsimp [M] <;> positivity
  have hf : Continuous f := continuous_radialExteriorBase n j 0 le_rfl
  have hr : Continuous r := continuous_radialExteriorSource n j 0 le_rfl
  have hB : Continuous (fun z : ℂ × ℂ => radialExteriorMatrixBound z.1+L) := by
    unfold radialExteriorMatrixBound
    fun_prop
  let S : Set (ℂ × ℂ) := {z | radialExteriorMatrixBound z.1+L < κ-1 ∧
    ‖f z-f (ν₀,m₀)‖ < δ/8 ∧ ‖r z‖ < M}
  have hS : IsOpen S := (isOpen_lt hB continuous_const).inter
    ((isOpen_lt (hf.sub continuous_const).norm continuous_const).inter
      (isOpen_lt hr.norm continuous_const))
  have hp : (ν₀,m₀) ∈ S := by
    change radialExteriorMatrixBound ν₀+L < κ-1 ∧
      ‖f (ν₀,m₀)-f (ν₀,m₀)‖ < δ/8 ∧ ‖r (ν₀,m₀)‖ < M
    refine ⟨by linarith,?_,by dsimp [M] <;> linarith⟩
    simpa using (show 0 < δ/8 by positivity)
  have hPlim : Tendsto (radialExteriorPolynomialFunction (P (ν₀,m₀))) atTop (nhds m₀) := by
    simpa only [P,radialExteriorExpansion_constant] using
      radialExteriorPolynomialFunction_tendsto (P (ν₀,m₀))
  have hdec : Tendsto (fun t : ℝ => Real.exp (-κ*t)*M) atTop (nhds 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ0)).mul_const M
    simpa only [Function.comp_def,id_eq,neg_mul,zero_mul] using! hh
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and
    (((tendsto_iff_norm_sub_tendsto_zero.mp hPlim).eventually
      (gt_mem_nhds (show 0 < δ/8 by positivity))).and
      (hdec.eventually (gt_mem_nhds (show 0 < δ/4 by positivity)))))
  have hT0 : 0 ≤ T := (hT T le_rfl).1
  have hbase : ∀ (z : S) t, ‖boundedRadialPolynomialAfter T (P z.val) t-m₀‖ ≤ δ/4 := by
    intro z t
    let s := max t T
    have hs : T ≤ s := le_max_right _ _
    have hs0 : 0 ≤ s := hT0.trans hs
    have hpnear := (hT s hs).2.1
    have hz := ((z.property).2.1)
    have hdiff := (f z.val-f (ν₀,m₀)).norm_coe_le_norm s
    change ‖f z.val s-f (ν₀,m₀) s‖ ≤ ‖f z.val-f (ν₀,m₀)‖ at hdiff
    rw [boundedRadialPolynomialAfter_shift T t hT0]
    change ‖f z.val s-m₀‖ ≤ δ/4
    have he : f (ν₀,m₀) s=radialExteriorPolynomialFunction (P (ν₀,m₀)) s :=
      boundedRadialPolynomialAfter_eq 0 _ s hs0
    have htri := dist_triangle (f z.val s) (f (ν₀,m₀) s) m₀
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,he] at htri
    rw [he] at hdiff
    linarith
  have hparam : ∀ z : S, ‖z.val.2-m₀‖ ≤ δ/4 := by
    intro z
    have hh : Tendsto (fun t => ‖radialExteriorPolynomialFunction (P z.val) t-m₀‖)
        atTop (nhds ‖z.val.2-m₀‖) := by
      simpa only [P,radialExteriorExpansion_constant] using
        ((radialExteriorPolynomialFunction_tendsto (P z.val)).sub_const m₀).norm
    apply le_of_tendsto hh
    filter_upwards [eventually_ge_atTop T] with t ht
    have hb := hbase z t
    rw [boundedRadialPolynomialAfter_eq T _ t ht] at hb
    exact hb
  obtain ⟨v,hvc,hv⟩ := exists_continuous_radialExterior_corrections S n j m₀ δ T hδ hT0
    (fun z => by have := z.property.1; dsimp [κ,L] at * <;> linarith) hbase
  let Z := fun (z : S) t => radialPolynomialJet (P z.val) t+radialExteriorUnweight κ (v z) t
  have hvM (z : S) : ‖v z‖ ≤ M := by
    have hden : 1 < κ-(radialExteriorMatrixBound z.val.1+L) := by
      have := z.property.1
      linarith
    have hrM : ‖boundedRadialResidualAfter T
        (radialExteriorResidualQuotient z.val.1 n z.val.2 j)‖ ≤ M :=
      (boundedRadialResidualAfter_norm_le T hT0 _).trans z.property.2.2.le
    apply (hv z).1.trans
    change ‖_‖/(κ-(radialExteriorMatrixBound z.val.1+L)) ≤ M
    apply (div_le_iff₀ (by linarith : 0 < κ-(radialExteriorMatrixBound z.val.1+L))).mpr
    nlinarith
  refine ⟨S,hS,hp,T,hT0,j,hJ,v,hvc,?_,hparam,?_,?_,?_⟩
  · intro z
    have := z.property.1
    change radialExteriorMatrixBound z.val.1+L < κ
    linarith
  · intro t ht
    exact continuous_radialExterior_corrected_boundary S n j t (hT0.trans ht) v hvc
  · intro z
    simpa only [P,κ,radialExteriorExpansion_constant] using
      radialExterior_corrected_jet_tendsto κ hκ0 (P z.val) (v z)
  · intro z t ht
    have hpnear : ‖radialExteriorPolynomialFunction (P z.val) t-m₀‖ ≤ δ/4 := by
      rw [← boundedRadialPolynomialAfter_eq T _ t ht]
      exact hbase z t
    have hynear : ‖radialExteriorUnweight κ (v z) t‖ ≤ δ/4 :=
      (radialExteriorUnweight_norm κ t (v z) M
        ((v z).norm_coe_le_norm t |>.trans (hvM z))).trans ((hT t ht).2.2.le)
    have hznear : ‖(Z z t).1-m₀‖ ≤ δ/2 := by
      have htri : ‖(Z z t).1-m₀‖ ≤
          ‖radialExteriorPolynomialFunction (P z.val) t-m₀‖+
            ‖(radialExteriorUnweight κ (v z) t).1‖ := by
        change ‖(radialExteriorPolynomialFunction (P z.val) t+
          (radialExteriorUnweight κ (v z) t).1)-m₀‖ ≤ _
        rw [add_sub_right_comm]
        exact norm_add_le _ _
      have hh := (norm_fst_le (radialExteriorUnweight κ (v z) t)).trans hynear
      linarith
    have hne : (Z z t).1 ≠ 0 := by
      intro he
      rw [he,zero_sub,norm_neg] at hznear
      linarith
    refine ⟨hne,?_⟩
    exact radialExterior_tail_cutoff_removal z.val.1 m₀ n j δ T (P z.val)
      (radialExteriorResidualQuotient z.val.1 n z.val.2 j)
      (radialExteriorResidualQuotient_spec _ _ _ _) (v z) t ht
      (hpnear.trans (by linarith)) (hznear.trans (by linarith)) ((hv z).2.2 t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorFreeUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing asymptotic expansion uniquely selects the free exterior solution. -/

open Set
namespace DefocusingNLS

theorem radialExterior_free_fast_decay_zero (ν : ℂ) (Z : ℝ → ℂ × ℂ)
    (κ C T : ℝ)
    (hZ : ∀ t, T ≤ t → HasDerivAt Z
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).2)+radialExteriorErrorMatrix ν (Z t)) t)
    (hdec : ∀ t, T ≤ t → ‖Z t‖ ≤ C*Real.exp (-κ*t))
    (hκ : radialExteriorMatrixBound ν < κ) (t : ℝ) (ht : T ≤ t) : Z t=0 := by
  let Y : ℝ → ℂ × ℂ := fun s => radialExteriorPropagator 0 s (Z s)
  let Y' : ℝ → ℂ × ℂ := fun s => radialExteriorPropagator 0 s (radialExteriorErrorMatrix ν (Z s))
  have hd : ∀ s, T ≤ s → HasDerivAt Y (Y' s) s := by
    intro s hs
    exact radialExterior_free_gauge_derivative ν Z s (hZ s hs)
  have hc : ContinuousOn Y (Ici T) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hb : ∀ s, T ≤ s → ‖Y' s‖ ≤ radialExteriorMatrixBound ν*‖Y s‖ := by
    intro s _
    simpa only [Y',Y,radialExteriorPropagator_norm] using radialExteriorErrorMatrix_norm ν (Z s)
  have he := eq_zero_of_fast_exponential_decay Y Y' (radialExteriorMatrixBound ν) κ C T hc hd hb
    (fun s hs => by simpa only [Y,radialExteriorPropagator_norm] using hdec s hs) hκ t ht
  apply norm_eq_zero.mp
  rw [← radialExteriorPropagator_norm 0 t (Z t)]
  exact norm_eq_zero.mpr he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorNonlinearUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The full outgoing expansion uniquely selects a nonlinear exterior solution. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExterior_nonlinear_fast_decay_unique (ν : ℂ) (n : ℕ)
    (Z W : ℝ → ℂ × ℂ) (ρ κ C T : ℝ) (hρ : 0 ≤ ρ)
    (hZ : ∀ t, T ≤ t → HasDerivAt Z
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).2)+
        radialExteriorErrorMatrix ν (Z t)+(0,oddPowerNonlinearity n (Z t).1)) t)
    (hW : ∀ t, T ≤ t → HasDerivAt W
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(W t).2)+
        radialExteriorErrorMatrix ν (W t)+(0,oddPowerNonlinearity n (W t).1)) t)
    (hbZ : ∀ t, T ≤ t → ‖(Z t).1‖ ≤ ρ)
    (hbW : ∀ t, T ≤ t → ‖(W t).1‖ ≤ ρ)
    (hdec : ∀ t, T ≤ t → ‖Z t-W t‖ ≤ C*Real.exp (-κ*t))
    (hκ : radialExteriorMatrixBound ν+(2*(n : ℝ)+1)*ρ^(2*n) < κ)
    (t : ℝ) (ht : T ≤ t) : Z t=W t := by
  let U : ℝ → ℂ × ℂ := fun s => Z s-W s
  let R : ℝ → ℂ × ℂ := fun s => (0,oddPowerNonlinearity n (Z s).1-
    oddPowerNonlinearity n (W s).1)
  let L : ℝ := (2*(n : ℝ)+1)*ρ^(2*n)
  have hL : 0 ≤ L := by dsimp [L] <;> positivity
  have hd : ∀ s, T ≤ s → HasDerivAt U
      ((0,-Complex.I*(Real.exp (2*s)/2 : ℝ)*(U s).2)+
        radialExteriorErrorMatrix ν (U s)+R s) s := by
    intro s hs
    apply ((hZ s hs).sub (hW s hs)).congr_deriv
    apply Prod.ext
    · simp [U,R,radialExteriorErrorMatrix]
    · simp [U,R,radialExteriorErrorMatrix]
      ring
  let Y : ℝ → ℂ × ℂ := fun s => radialExteriorPropagator 0 s (U s)
  let Y' : ℝ → ℂ × ℂ := fun s =>
    radialExteriorPropagator 0 s (radialExteriorErrorMatrix ν (U s)+R s)
  have hdy : ∀ s, T ≤ s → HasDerivAt Y (Y' s) s := by
    intro s hs
    exact radialExterior_forced_gauge_derivative ν U s (R s) (hd s hs)
  have hR : ∀ s, T ≤ s → ‖R s‖ ≤ L*‖U s‖ := by
    intro s hs
    change max ‖(0 : ℂ)‖ ‖oddPowerNonlinearity n (Z s).1-
      oddPowerNonlinearity n (W s).1‖ ≤ _
    rw [norm_zero,max_eq_right (norm_nonneg _)]
    exact (radial_oddPower_difference n ρ hρ _ _ (hbZ s hs) (hbW s hs)).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (U s)) hL)
  have hb : ∀ s, T ≤ s → ‖Y' s‖ ≤ (radialExteriorMatrixBound ν+L)*‖Y s‖ := by
    intro s hs
    dsimp [Y',Y]
    rw [radialExteriorPropagator_norm,radialExteriorPropagator_norm]
    exact (norm_add_le _ _).trans ((add_le_add
      (radialExteriorErrorMatrix_norm ν (U s)) (hR s hs)).trans_eq (by ring))
  have he := eq_zero_of_fast_exponential_decay Y Y'
    (radialExteriorMatrixBound ν+L) κ C T
    (fun s hs => (hdy s hs).continuousAt.continuousWithinAt) hdy hb
    (fun s hs => by simpa only [Y,U,radialExteriorPropagator_norm] using hdec s hs)
    hκ t ht
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← radialExteriorPropagator_norm 0 t (Z t-W t)]
  exact norm_eq_zero.mpr he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorExpansionCompatibility
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Different truncation orders represent the same outgoing asymptotic data. -/

open Polynomial Set
namespace DefocusingNLS

theorem radialExteriorExpansion_coeff_initial (ν : ℂ) (n : ℕ) (m : ℂ)
    (j k i : ℕ) (hjk : j ≤ k) (hi : i ≤ j) :
    (radialExteriorExpansion ν n m k).coeff i=(radialExteriorExpansion ν n m j).coeff i := by
  induction k with
  | zero =>
    have hj : j=0 := by omega
    subst j
    rfl
  | succ k ih =>
    by_cases hj : j=k+1
    · subst j; rfl
    · have hjk' : j ≤ k := by omega
      exact (radialExteriorExpansion_coeff_stable ν n m k i (hi.trans hjk')).trans (ih hjk')

theorem radialExteriorExpansion_difference_dvd (ν : ℂ) (n : ℕ) (m : ℂ)
    (j k : ℕ) (hjk : j ≤ k) :
    X^j ∣ radialExteriorExpansion ν n m k-radialExteriorExpansion ν n m j := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub,radialExteriorExpansion_coeff_initial ν n m j k i hjk (by omega),sub_self]

theorem radialPolynomialEuler_preserves_divisibility (P : ℂ[X]) (j : ℕ) (hP : X^j ∣ P) :
    X^j ∣ radialPolynomialEuler P := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [radialPolynomialEuler_coeff,X_pow_dvd_iff.mp hP i hi,mul_zero]

theorem radialPolynomial_factor_decay (P R : ℂ[X]) (j : ℕ) (hP : P=X^j*R)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖radialExteriorPolynomialFunction P t‖ ≤
      ‖boundedRadialPolynomial R‖*Real.exp (-(2*(j : ℝ))*t) := by
  have he : Real.exp (-2*t)^j=Real.exp (-(2*(j : ℝ))*t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hb : ‖radialExteriorPolynomialFunction R t‖ ≤ ‖boundedRadialPolynomial R‖ := by
    rw [← boundedRadialPolynomial_nonneg R t ht]
    exact (boundedRadialPolynomial R).norm_coe_le_norm t
  simp only [radialExteriorPolynomialFunction,hP,eval_mul,eval_pow,eval_X,norm_mul,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [he]
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (mul_comm _ _)

theorem radialPolynomialJet_factor_decay (P : ℂ[X]) (j : ℕ) (hP : X^j ∣ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      ‖radialPolynomialJet P t‖ ≤ C*Real.exp (-(2*(j : ℝ))*t) := by
  obtain ⟨R,hR⟩ := hP
  obtain ⟨Q,hQ⟩ := radialPolynomialEuler_preserves_divisibility P j ⟨R,hR⟩
  refine ⟨‖boundedRadialPolynomial R‖+‖boundedRadialPolynomial Q‖,by positivity,?_⟩
  intro t ht
  apply max_le
  · exact (radialPolynomial_factor_decay P R j hR t ht).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (Real.exp_pos _).le)
  · exact (radialPolynomial_factor_decay (radialPolynomialEuler P) Q j hQ t ht).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (Real.exp_pos _).le)

theorem radialExteriorExpansion_jet_difference_decay (ν : ℂ) (n : ℕ) (m : ℂ)
    (j k : ℕ) (hjk : j ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      ‖radialPolynomialJet (radialExteriorExpansion ν n m k) t-
        radialPolynomialJet (radialExteriorExpansion ν n m j) t‖ ≤
          C*Real.exp (-(2*(j : ℝ))*t) := by
  obtain ⟨C,hC,hbound⟩ := radialPolynomialJet_factor_decay
    (radialExteriorExpansion ν n m k-radialExteriorExpansion ν n m j) j
    (radialExteriorExpansion_difference_dvd ν n m j k hjk)
  refine ⟨C,hC,?_⟩
  intro t ht
  convert hbound t ht using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  apply Prod.ext <;> simp [radialPolynomialJet,radialExteriorPolynomialFunction,
    radialPolynomialEuler,derivative_sub,mul_sub]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorOutgoingUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The nonlinear outgoing solution is independent of its asymptotic truncation order. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExterior_corrected_orders_difference (ν : ℂ) (n : ℕ) (m : ℂ)
    (j k : ℕ) (hjk : j ≤ k) (v w : ℝ →ᵇ ℂ × ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      ‖(radialPolynomialJet (radialExteriorExpansion ν n m j) t+
          radialExteriorUnweight (2*(j : ℝ)) v t)-
        (radialPolynomialJet (radialExteriorExpansion ν n m k) t+
          radialExteriorUnweight (2*(k : ℝ)) w t)‖ ≤
        C*Real.exp (-(2*(j : ℝ))*t) := by
  obtain ⟨C,hC,hP⟩ := radialExteriorExpansion_jet_difference_decay ν n m j k hjk
  refine ⟨C+‖v‖+‖w‖,by positivity,?_⟩
  intro t ht
  have hE : Real.exp (-(2*(k : ℝ))*t) ≤ Real.exp (-(2*(j : ℝ))*t) := by
    apply Real.exp_le_exp.mpr
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    nlinarith
  have he : (radialPolynomialJet (radialExteriorExpansion ν n m j) t+
      radialExteriorUnweight (2*(j : ℝ)) v t)-
      (radialPolynomialJet (radialExteriorExpansion ν n m k) t+
      radialExteriorUnweight (2*(k : ℝ)) w t) =
    (radialPolynomialJet (radialExteriorExpansion ν n m j) t-
      radialPolynomialJet (radialExteriorExpansion ν n m k) t)+
      radialExteriorUnweight (2*(j : ℝ)) v t-
      radialExteriorUnweight (2*(k : ℝ)) w t := by abel
  rw [he]
  calc
    _ ≤ ‖radialPolynomialJet (radialExteriorExpansion ν n m j) t-
        radialPolynomialJet (radialExteriorExpansion ν n m k) t‖+
        ‖radialExteriorUnweight (2*(j : ℝ)) v t‖+
        ‖radialExteriorUnweight (2*(k : ℝ)) w t‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C*Real.exp (-(2*(j : ℝ))*t)+
        Real.exp (-(2*(j : ℝ))*t)*‖v‖+
        Real.exp (-(2*(k : ℝ))*t)*‖w‖ := by
      apply add_le_add
      · apply add_le_add
        · simpa only [norm_sub_rev] using hP t ht
        · exact radialExteriorUnweight_norm _ _ v ‖v‖ (v.norm_coe_le_norm t)
      · exact radialExteriorUnweight_norm _ _ w ‖w‖ (w.norm_coe_le_norm t)
    _ ≤ C*Real.exp (-(2*(j : ℝ))*t)+
        Real.exp (-(2*(j : ℝ))*t)*‖v‖+
        Real.exp (-(2*(j : ℝ))*t)*‖w‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
    _ = _ := by ring

theorem radialExterior_ordered_outgoing_unique (ν : ℂ) (n : ℕ) (m : ℂ)
    (j k : ℕ) (hjk : j ≤ k) (v w : ℝ →ᵇ ℂ × ℂ)
    (Z W : ℝ → ℂ × ℂ) (T : ℝ)
    (hZ : ∀ t, T ≤ t → HasDerivAt Z
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).2)+
        radialExteriorErrorMatrix ν (Z t)+(0,oddPowerNonlinearity n (Z t).1)) t)
    (hW : ∀ t, T ≤ t → HasDerivAt W
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(W t).2)+
        radialExteriorErrorMatrix ν (W t)+(0,oddPowerNonlinearity n (W t).1)) t)
    (heZ : ∀ t, T ≤ t → Z t=radialPolynomialJet (radialExteriorExpansion ν n m j) t+
      radialExteriorUnweight (2*(j : ℝ)) v t)
    (heW : ∀ t, T ≤ t → W t=radialPolynomialJet (radialExteriorExpansion ν n m k) t+
      radialExteriorUnweight (2*(k : ℝ)) w t)
    (hκ : radialExteriorMatrixBound ν+(2*(n : ℝ)+1)*‖m‖^(2*n) < 2*(j : ℝ)) :
    ∀ᶠ t in atTop, Z t=W t := by
  have hκ0 : 0 < 2*(j : ℝ) := lt_of_lt_of_le (radialExteriorMatrixBound_pos ν)
    (by have h := pow_nonneg (norm_nonneg m) (2*n); nlinarith)
  have hκk : 0 < 2*(k : ℝ) := by
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    linarith
  have hZlim : Tendsto Z atTop (nhds (m,0)) := by
    have hh : Tendsto (fun t => radialPolynomialJet (radialExteriorExpansion ν n m j) t+
        radialExteriorUnweight (2*(j : ℝ)) v t) atTop (nhds (m,0)) := by
      simpa only [radialExteriorExpansion_constant] using
        radialExterior_corrected_jet_tendsto _ hκ0 (radialExteriorExpansion ν n m j) v
    apply hh.congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (heZ t ht).symm
  have hWlim : Tendsto W atTop (nhds (m,0)) := by
    have hh : Tendsto (fun t => radialPolynomialJet (radialExteriorExpansion ν n m k) t+
        radialExteriorUnweight (2*(k : ℝ)) w t) atTop (nhds (m,0)) := by
      simpa only [radialExteriorExpansion_constant] using
        radialExterior_corrected_jet_tendsto _ hκk (radialExteriorExpansion ν n m k) w
    apply hh.congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (heW t ht).symm
  have hcont : Continuous (fun ρ : ℝ => radialExteriorMatrixBound ν+(2*(n : ℝ)+1)*ρ^(2*n)) := by
    fun_prop
  obtain ⟨ε,hε,hεbound⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (gt_mem_nhds hκ))
  let ρ := ‖m‖+ε/2
  have hρm : ‖m‖ < ρ := by dsimp [ρ] <;> linarith
  have hρ : 0 ≤ ρ := (norm_nonneg m).trans hρm.le
  have hρbound : radialExteriorMatrixBound ν+(2*(n : ℝ)+1)*ρ^(2*n) < 2*(j : ℝ) := by
    apply hεbound
    rw [Real.dist_eq]
    dsimp [ρ]
    rw [add_sub_cancel_left,abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  have hZnorm : ∀ᶠ t in atTop, ‖(Z t).1‖ < ρ := by
    have hh := ((continuous_fst.tendsto (m,0)).comp hZlim).norm
    exact hh.eventually (gt_mem_nhds hρm)
  have hWnorm : ∀ᶠ t in atTop, ‖(W t).1‖ < ρ := by
    have hh := ((continuous_fst.tendsto (m,0)).comp hWlim).norm
    exact hh.eventually (gt_mem_nhds hρm)
  obtain ⟨S,hS⟩ := eventually_atTop.mp
    (((eventually_ge_atTop T).and (eventually_ge_atTop (0 : ℝ))).and (hZnorm.and hWnorm))
  obtain ⟨C,_,hdec⟩ := radialExterior_corrected_orders_difference ν n m j k hjk v w
  filter_upwards [eventually_ge_atTop S] with t ht
  apply radialExterior_nonlinear_fast_decay_unique ν n Z W ρ (2*(j : ℝ)) C S hρ
    (fun s hs => hZ s (hS s hs).1.1) (fun s hs => hW s (hS s hs).1.1)
    (fun s hs => (hS s hs).2.1.le) (fun s hs => (hS s hs).2.2.le) ?_ hρbound t ht
  intro s hs
  rw [heZ s (hS s hs).1.1,heW s (hS s hs).1.1]
  exact hdec s (hS s hs).1.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A precise outgoing class selected by the nonlinear asymptotic expansion. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem continuous_radialExterior_polynomialCorrection (P : ℂ[X]) (κ : ℝ)
    (v : ℝ →ᵇ ℂ × ℂ) :
    Continuous (fun t => radialPolynomialJet P t+radialExteriorUnweight κ v t) := by
  have hv : Continuous (fun t => v t) := v.continuous
  unfold radialPolynomialJet radialExteriorPolynomialFunction radialExteriorUnweight
  fun_prop

theorem radialExteriorODEField_split (ν : ℂ) (n : ℕ) (t : ℝ) (z : ℂ × ℂ) :
    radialExteriorODEField ν n t z=
      (0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*z.2)+radialExteriorErrorMatrix ν z+
        (0,oddPowerNonlinearity n z.1) := by
  apply Prod.ext
  · simp [radialExteriorODEField,radialExteriorErrorMatrix]
  · simp [radialExteriorODEField,radialExteriorErrorMatrix]
    ring

theorem radialExterior_outgoing_eventually_eq (ν : ℂ) (n : ℕ) (m : ℂ)
    (Z W : ℝ → ℂ × ℂ) (L : ℝ)
    (hZ : ∀ t, L ≤ t → HasDerivAt Z (radialExteriorODEField ν n t (Z t)) t)
    (hW : ∀ t, L ≤ t → HasDerivAt W (radialExteriorODEField ν n t (W t)) t)
    (heZ : HasRadialOutgoingExpansion ν n m Z)
    (heW : HasRadialOutgoingExpansion ν n m W) :
    ∀ᶠ t in atTop, Z t=W t := by
  obtain ⟨j,v,T,hj,hv⟩ := heZ
  obtain ⟨k,w,U,hk,hw⟩ := heW
  let V := max L (max T U)
  have hVL : L ≤ V := le_max_left _ _
  have hVT : T ≤ V := (le_max_left T U).trans (le_max_right L _)
  have hVU : U ≤ V := (le_max_right T U).trans (le_max_right L _)
  have hz : ∀ t, V ≤ t → HasDerivAt Z
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).2)+
        radialExteriorErrorMatrix ν (Z t)+(0,oddPowerNonlinearity n (Z t).1)) t := by
    intro t ht
    simpa only [radialExteriorODEField_split] using hZ t (hVL.trans ht)
  have hw' : ∀ t, V ≤ t → HasDerivAt W
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(W t).2)+
        radialExteriorErrorMatrix ν (W t)+(0,oddPowerNonlinearity n (W t).1)) t := by
    intro t ht
    simpa only [radialExteriorODEField_split] using hW t (hVL.trans ht)
  rcases le_total j k with hjk | hkj
  · exact radialExterior_ordered_outgoing_unique ν n m j k hjk v w Z W V hz hw'
      (fun t ht => hv t (hVT.trans ht)) (fun t ht => hw t (hVU.trans ht)) hj
  · exact (radialExterior_ordered_outgoing_unique ν n m k j hkj w v W Z V hw' hz
      (fun t ht => hw t (hVU.trans ht)) (fun t ht => hv t (hVT.trans ht)) hk).mono
        (fun _ h => h.symm)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTerminal
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Equality on an outgoing tail propagates back to the matching radius. -/

open Set Filter
namespace DefocusingNLS

theorem radialExterior_terminal_unique (ν : ℂ) (n : ℕ) (L U : ℝ)
    (Z W : ℝ → ℂ × ℂ) (hcZ : Continuous Z) (hcW : Continuous W)
    (hZ : ∀ t ∈ Icc L U, HasDerivAt Z (radialExteriorODEField ν n t (Z t)) t)
    (hW : ∀ t ∈ Icc L U, HasDerivAt W (radialExteriorODEField ν n t (W t)) t)
    (he : Z U=W U) (t : ℝ) (ht : t ∈ Icc L U) : Z t=W t := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc L U)).exists_bound_of_continuousOn hcZ.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc L U)).exists_bound_of_continuousOn hcW.continuousOn
  let ρ := max C D
  have hρ : 0 ≤ ρ := (norm_nonneg (Z t)).trans ((hC t ht).trans (le_max_left _ _))
  have hT : 0 ≤ U-L := sub_nonneg.mpr (ht.1.trans ht.2)
  have hdZ : ∀ (_i : ℕ) (s : ℝ), s ∈ Icc (U-(U-L)) U → HasDerivAt (fun r => Z r)
      (radialExteriorFiniteField ν n (fun _ => 0) ρ s (Z s)) s := by
    intro _ s hs
    have hs' : s ∈ Icc L U := by simpa only [sub_sub_cancel] using hs
    rw [radialExteriorFiniteField_eq ν n (fun _ => 0) ρ s (Z s) (by
      simpa only [sub_zero] using (norm_fst_le (Z s)).trans ((hC s hs').trans (le_max_left _ _)))]
    exact hZ s hs'
  have hdW : ∀ s ∈ Icc (U-(U-L)) U, HasDerivAt W
      (radialExteriorFiniteField ν n (fun _ => 0) ρ s (W s)) s := by
    intro s hs
    have hs' : s ∈ Icc L U := by simpa only [sub_sub_cancel] using hs
    rw [radialExteriorFiniteField_eq ν n (fun _ => 0) ρ s (W s) (by
      simpa only [sub_zero] using (norm_fst_le (W s)).trans ((hD s hs').trans (le_max_right _ _)))]
    exact hW s hs'
  have hx : Tendsto (fun _ : ℕ => Z U) atTop (nhds (W U)) := by
    rw [he]
    exact tendsto_const_nhds
  have hconv := radialExterior_finite_parameter_limit n (fun _ : ℕ => ν) ν tendsto_const_nhds
    (fun _ => 0) continuous_const ρ (2*ρ) U (U-L) hρ hT
    (fun _ _ => by simp) (fun _ : ℕ => Z) W (fun _ => hcZ) hcW hdZ hdW hx
  have hlim : Tendsto (fun _ : ℕ => Z t) atTop (nhds (W t)) :=
    hconv.tendsto_at (by simpa only [sub_sub_cancel] using ht)
  exact tendsto_nhds_unique tendsto_const_nhds hlim

theorem radialExterior_outgoing_unique (ν : ℂ) (n : ℕ) (m : ℂ) (L : ℝ)
    (Z W : ℝ → ℂ × ℂ) (hcZ : Continuous Z) (hcW : Continuous W)
    (hZ : ∀ t, L ≤ t → HasDerivAt Z (radialExteriorODEField ν n t (Z t)) t)
    (hW : ∀ t, L ≤ t → HasDerivAt W (radialExteriorODEField ν n t (W t)) t)
    (heZ : HasRadialOutgoingExpansion ν n m Z)
    (heW : HasRadialOutgoingExpansion ν n m W)
    (t : ℝ) (ht : L ≤ t) : Z t=W t := by
  have he := radialExterior_outgoing_eventually_eq ν n m Z W L hZ hW heZ heW
  obtain ⟨U,hU⟩ := ((eventually_ge_atTop t).and he).exists
  exact radialExterior_terminal_unique ν n L U Z W hcZ hcW
    (fun s hs => hZ s hs.1) (fun s hs => hW s hs.1) hU.2 t ⟨ht,hU.1⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorCanonical
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Canonical choice of the genuine outgoing solution on a prescribed exterior ray. -/

open Set Filter
namespace DefocusingNLS

theorem radialExteriorCanonical_spec {ν : ℂ} {n : ℕ} {m : ℂ} {L : ℝ}
    (h : HasRadialExterior ν n m L) :
    Continuous (radialExteriorCanonical ν n m L) ∧
    HasRadialOutgoingExpansion ν n m (radialExteriorCanonical ν n m L) ∧
    ∀ t, L ≤ t → (radialExteriorCanonical ν n m L t).1 ≠ 0 ∧
      HasDerivAt (radialExteriorCanonical ν n m L)
        (radialExteriorODEField ν n t (radialExteriorCanonical ν n m L t)) t := by
  classical
  unfold radialExteriorCanonical
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem radialExteriorCanonical_eq {ν : ℂ} {n : ℕ} {m : ℂ} {L : ℝ}
    (Z : ℝ → ℂ × ℂ) (hc : Continuous Z) (he : HasRadialOutgoingExpansion ν n m Z)
    (hd : ∀ t, L ≤ t → (Z t).1 ≠ 0 ∧ HasDerivAt Z (radialExteriorODEField ν n t (Z t)) t)
    (t : ℝ) (ht : L ≤ t) : radialExteriorCanonical ν n m L t=Z t := by
  have hh : HasRadialExterior ν n m L := ⟨Z,hc,he,hd⟩
  obtain ⟨hc',he',hd'⟩ := radialExteriorCanonical_spec hh
  exact radialExterior_outgoing_unique ν n m L _ Z hc' hc
    (fun s hs => (hd' s hs).2) (fun s hs => (hd s hs).2) he' he t ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorSplice
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Joining the finite continuation to the original nonlinear exterior tail. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radialExteriorSplice_hasDerivAt (S t : ℝ) (X Y : ℝ → ℂ × ℂ)
    (V : ℝ → (ℂ × ℂ) → ℂ × ℂ)
    (hX : t ≤ S → HasDerivAt X (V t (X t)) t)
    (hY : S ≤ t → HasDerivAt Y (V t (Y t)) t)
    (hmatch : X S=Y S) :
    HasDerivAt (radialExteriorSplice S X Y) (V t (radialExteriorSplice S X Y t)) t := by
  rcases lt_trichotomy t S with h | h | h
  · simp only [radialExteriorSplice,ite_eq_left h.le]
    apply (hX h.le).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with r hr
    exact ite_eq_left hr.le
  · subst t
    have hl : HasDerivWithinAt (radialExteriorSplice S X Y) (V S (X S)) (Iic S) S := by
      apply (hX le_rfl).hasDerivWithinAt.congr
      · intro r hr
        exact ite_eq_left hr
      · exact ite_eq_left le_rfl
    have hr : HasDerivWithinAt (radialExteriorSplice S X Y) (V S (X S)) (Ici S) S := by
      rw [hmatch]
      apply (hY le_rfl).hasDerivWithinAt.congr
      · intro r hr
        change S ≤ r at hr
        rcases hr.eq_or_lt with rfl | h
        · simpa only [radialExteriorSplice,ite_eq_left le_rfl] using hmatch
        · exact ite_eq_right h.not_ge
      · simpa only [radialExteriorSplice,ite_eq_left le_rfl] using hmatch
    have hd := hl.union hr
    rw [Iic_union_Ici] at hd
    simpa only [radialExteriorSplice,ite_eq_left le_rfl] using hd.hasDerivAt (by simp)
  · simp only [radialExteriorSplice,ite_eq_right h.not_ge]
    apply (hY h.le).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with r hr
    exact ite_eq_right hr.not_ge

theorem radialExteriorSplice_uniform_limit (L S : ℝ)
    (X Y : ℕ → ℝ → ℂ × ℂ) (g : ℝ → ℂ × ℂ)
    (hX : TendstoUniformlyOn X g atTop (Icc L S))
    (hY : TendstoUniformlyOn Y g atTop (Ici S)) :
    TendstoUniformlyOn (fun n => radialExteriorSplice S (X n) (Y n)) g atTop (Ici L) := by
  rw [Metric.tendstoUniformlyOn_iff] at hX hY ⊢
  intro ε hε
  filter_upwards [hX ε hε,hY ε hε] with n hnX hnY t ht
  by_cases h : t ≤ S
  · simpa only [radialExteriorSplice,ite_eq_left h] using hnX t ⟨ht,h⟩
  · simpa only [radialExteriorSplice,ite_eq_right h] using hnY t (not_le.mp h).le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorFiniteRemoval
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Removal of the finite-interval cutoff around the actual nonzero free profile. -/

open Set Filter
namespace DefocusingNLS

theorem exists_radialExterior_finite_limit (ν : ℕ → ℂ) (μ : ℂ)
    (hν : Tendsto ν atTop (nhds μ)) (g : ℝ → ℂ × ℂ) (hg : Continuous g)
    (δ ρ u T : ℝ) (hδ : 0 < δ) (hT : 0 ≤ T) (hρ1 : ρ < 1)
    (hb : ∀ t ∈ Icc (u-T) u, ‖(g t).1‖+2*δ ≤ ρ)
    (hlow : ∀ t ∈ Icc (u-T) u, δ < ‖(g t).1‖)
    (hgd : ∀ t ∈ Icc (u-T) u, HasDerivAt g
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(g t).2)+radialExteriorErrorMatrix μ (g t)) t)
    (x : ℕ → ℂ × ℂ) (hx : Tendsto x atTop (nhds (g u))) :
    ∃ Z : ℕ → ℝ → ℂ × ℂ,
      (∀ n, Continuous (Z n) ∧ Z n u=x n) ∧
      TendstoUniformlyOn Z g atTop (Icc (u-T) u) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc (u-T) u, (Z n t).1 ≠ 0 ∧
        HasDerivAt (Z n)
          ((Z n t).2,-(2*ν n+10+Complex.I*(Real.exp (2*t)/2 : ℝ))*(Z n t).2-
            ν n*(ν n+10)*(Z n t).1+oddPowerNonlinearity n (Z n t).1) t := by
  obtain ⟨Z,hZ,hconv⟩ := exists_radialExterior_clipped_limit ν μ hν g hg
    δ ρ u T hδ.le hT hρ1 hb hgd x hx
  refine ⟨Z,fun n => ⟨(hZ n).1,(hZ n).2.1⟩,hconv,?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) δ hδ] with n hn t ht
  have hdist := hn t ht
  rw [dist_comm,dist_eq_norm] at hdist
  have hc : ‖(Z n t).1-(g t).1‖ < δ :=
    (norm_fst_le (Z n t-g t)).trans_lt hdist
  have hne : (Z n t).1 ≠ 0 := by
    intro he
    rw [he,zero_sub,norm_neg] at hc
    exact ((hlow t ht).trans hc).false
  refine ⟨hne,?_⟩
  have hd := (hZ n).2.2 t ht
  rwa [radialExteriorFiniteField_eq (ν n) n (fun r => (g r).1) δ t (Z n t) hc.le] at hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorFreeCorrection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The free limiting correction satisfies the actual linear slow equation. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExteriorLinearResidual_equation (ν : ℂ) (P : ℂ[X]) (t : ℝ) :
    radialExteriorPolynomialFunction (radialPolynomialEuler (radialPolynomialEuler P)) t+
      (2*ν+10)*radialExteriorPolynomialFunction (radialPolynomialEuler P) t+
      ν*(ν+10)*radialExteriorPolynomialFunction P t+
      Complex.I*(Real.exp (2*t)/2 : ℝ)*radialExteriorPolynomialFunction (radialPolynomialEuler P) t =
      radialExteriorPolynomialFunction (radialExteriorLinearResidual ν P) t := by
  have h := radialExteriorPolynomialResidual_equation ν 0 P t
  have hp : radialExteriorPolynomialResidual ν 0 P=radialExteriorLinearResidual ν P-P := by
    simp only [radialExteriorPolynomialResidual_eq,radialPolynomialPower,Nat.reduceAdd,pow_zero,pow_one,mul_one]
  rw [hp] at h
  have he : radialExteriorPolynomialFunction (radialExteriorLinearResidual ν P-P) t =
      radialExteriorPolynomialFunction (radialExteriorLinearResidual ν P) t-
        radialExteriorPolynomialFunction P t := by
    simp only [radialExteriorPolynomialFunction,eval_sub]
  rw [he] at h
  simp only [oddPowerNonlinearity,pow_zero,mul_one] at h
  linear_combination h

theorem radialExterior_linear_corrected_jet (ν : ℂ) (P : ℂ[X])
    (Y : ℝ → ℂ × ℂ) (t : ℝ)
    (hY : HasDerivAt Y
      ((Y t).2,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Y t).2-(2*ν+10)*(Y t).2-
        ν*(ν+10)*(Y t).1-radialExteriorPolynomialFunction (radialExteriorLinearResidual ν P) t) t) :
    HasDerivAt (fun s => radialExteriorPolynomialFunction P s+(Y s).1)
      (radialExteriorPolynomialFunction (radialPolynomialEuler P) t+(Y t).2) t ∧
    HasDerivAt (fun s => radialExteriorPolynomialFunction (radialPolynomialEuler P) s+(Y s).2)
      (-(2*ν+10+Complex.I*(Real.exp (2*t)/2 : ℝ))*
          (radialExteriorPolynomialFunction (radialPolynomialEuler P) t+(Y t).2)-
        ν*(ν+10)*(radialExteriorPolynomialFunction P t+(Y t).1)) t := by
  have hY1 : HasDerivAt (fun s => (Y s).1) (Y t).2 t :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hY
  have hY2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hY
  refine ⟨(radialExteriorPolynomialFunction_hasDerivAt P t).add hY1,?_⟩
  apply ((radialExteriorPolynomialFunction_hasDerivAt (radialPolynomialEuler P) t).add hY2).congr_deriv
  change radialExteriorPolynomialFunction (radialPolynomialEuler (radialPolynomialEuler P)) t+
    (-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Y t).2-(2*ν+10)*(Y t).2-
      ν*(ν+10)*(Y t).1-radialExteriorPolynomialFunction (radialExteriorLinearResidual ν P) t) = _
  linear_combination radialExteriorLinearResidual_equation ν P t

theorem radialExterior_free_tail_from_correction (ν : ℂ) (T : ℝ) (j : ℕ)
    (P R : ℂ[X]) (hR : radialExteriorLinearResidual ν P=X^j*R)
    (v : ℝ →ᵇ ℂ × ℂ) (t : ℝ) (ht : T ≤ t)
    (hv : HasDerivAt (fun s => v s)
      ((2*(j : ℝ)) • v t+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v t).2)+
        radialExteriorErrorMatrix ν (v t)+boundedRadialResidualAfter T R t) t) :
    let Y := radialExteriorUnweight (2*(j : ℝ)) v
    HasDerivAt (fun s => radialExteriorPolynomialFunction P s+(Y s).1)
      (radialExteriorPolynomialFunction (radialPolynomialEuler P) t+(Y t).2) t ∧
    HasDerivAt (fun s => radialExteriorPolynomialFunction (radialPolynomialEuler P) s+(Y s).2)
      (-(2*ν+10+Complex.I*(Real.exp (2*t)/2 : ℝ))*
          (radialExteriorPolynomialFunction (radialPolynomialEuler P) t+(Y t).2)-
        ν*(ν+10)*(radialExteriorPolynomialFunction P t+(Y t).1)) t := by
  intro Y
  have hv' : HasDerivAt (fun s => v s)
      ((2*(j : ℝ)) • v t+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v t).2)+
        radialExteriorErrorMatrix ν (v t)+
        (0,radialExteriorWeightedIncrement (2*(j : ℝ)) (fun _ => 0) (fun _ => 0) t (v t).1)+
        boundedRadialResidualAfter T R t) t := by
    simpa only [radialExteriorWeightedIncrement,sub_self,mul_zero,Prod.mk_zero_zero,add_zero] using hv
  have hyt := radialExteriorUnweight_hasDerivAt (2*(j : ℝ)) t ν
    (fun _ => 0) (fun _ => 0) (boundedRadialResidualAfter T R) v hv'
  change HasDerivAt Y _ t at hyt
  simp only [sub_self,Prod.mk_zero_zero,add_zero] at hyt
  rw [boundedRadialResidualAfter_factor T _ R j hR t ht] at hyt
  apply radialExterior_linear_corrected_jet ν P Y t
  apply hyt.congr_deriv
  apply Prod.ext <;> simp [radialExteriorErrorMatrix] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailFamily
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A convergent family of the actual weighted exterior correction equations. -/

open Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem exists_radialExterior_convergent_corrections
    (κ : ℝ) (ν : ℕ → ℂ) (ν₀ m : ℂ) (δ : ℝ)
    (hν : Tendsto ν atTop (nhds ν₀)) (hδ : 0 ≤ δ) (hsmall : ‖m‖+2*δ < 1)
    (hκ : radialExteriorMatrixBound ν₀ < κ)
    (f : ℕ → ℝ → ℂ) (hf : ∀ n, Continuous (f n))
    (r : ℕ → ℝ →ᵇ ℂ × ℂ) (r₀ : ℝ →ᵇ ℂ × ℂ) (hr : Tendsto r atTop (nhds r₀)) :
    ∃ v : ℕ → ℝ →ᵇ ℂ × ℂ, ∃ w : ℝ →ᵇ ℂ × ℂ,
      Tendsto v atTop (nhds w) ∧
      (∀ t, w t=radialExteriorTailIntegral κ (fun s => radialExteriorErrorMatrix ν₀ (w s)+r₀ s) t) ∧
      (∀ t, HasDerivAt (fun s => w s)
        (κ • w t+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(w t).2)+
          radialExteriorErrorMatrix ν₀ (w t)+r₀ t) t) ∧
      ∀ᶠ n in atTop,
        ‖v n‖ ≤ ‖r n‖/(κ-(radialExteriorMatrixBound (ν n)+radialExteriorCutoffRate n m δ)) ∧
        (∀ t, v n t=radialExteriorTailIntegral κ
          (fun s => radialExteriorErrorField κ (ν n) (radialExteriorCutoffPower n m δ)
            (f n) (r n) s (v n s)) t) ∧
        ∀ t, HasDerivAt (fun s => v n s)
          (κ • v n t+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v n t).2)+
            radialExteriorErrorField κ (ν n) (radialExteriorCutoffPower n m δ)
              (f n) (r n) t (v n t)) t := by
  classical
  have hκpos := (radialExteriorMatrixBound_pos ν₀).trans hκ
  let M := radialExteriorErrorField κ ν₀ (fun _ => 0) (fun _ => 0) r₀
  have hzeroLip : ∀ z u : ℂ, ‖(0 : ℂ)-0‖ ≤ (0 : ℝ)*‖z-u‖ := by simp
  obtain ⟨w,_,hw,hwd⟩ := exists_radialExterior_weighted_ODE κ
    (radialExteriorMatrixBound ν₀) ‖r₀‖ hκpos (radialExteriorMatrixBound_pos ν₀).le hκ
    (norm_nonneg _) M
    (radialExteriorErrorField_continuous κ ν₀ _ continuous_const _ continuous_const r₀)
    (fun t => by simpa only [M,radialExteriorErrorField_zero] using r₀.norm_coe_le_norm t)
    (by simpa only [add_zero] using
      radialExteriorErrorField_difference κ 0 (by norm_num) ν₀ _ hzeroLip (fun _ => 0) r₀)
  have hM : ∀ t z, M t z=radialExteriorErrorMatrix ν₀ z+r₀ t := by
    intro t z
    simp [M,radialExteriorErrorField,radialExteriorWeightedIncrement]
  simp only [hM] at hw hwd
  let L : ℕ → ℝ := fun n => radialExteriorMatrixBound (ν n)+radialExteriorCutoffRate n m δ
  have hvex : ∀ n, ∃ v : ℝ →ᵇ ℂ × ℂ, L n < κ →
      ‖v‖ ≤ ‖r n‖/(κ-L n) ∧
      (∀ t, v t=radialExteriorTailIntegral κ
        (fun s => radialExteriorErrorField κ (ν n) (radialExteriorCutoffPower n m δ)
          (f n) (r n) s (v s)) t) ∧
      ∀ t, HasDerivAt (fun s => v s)
        (κ • v t+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v t).2)+
          radialExteriorErrorField κ (ν n) (radialExteriorCutoffPower n m δ)
            (f n) (r n) t (v t)) t := by
    intro n
    by_cases hn : L n < κ
    · have hL0 : 0 ≤ L n := add_nonneg (radialExteriorMatrixBound_pos (ν n)).le
        (radialExteriorCutoffRate_nonneg n m δ)
      obtain ⟨v,hv,hi,hd⟩ := exists_radialExterior_weighted_ODE κ (L n) ‖r n‖ hκpos hL0 hn
        (norm_nonneg _) (radialExteriorErrorField κ (ν n) (radialExteriorCutoffPower n m δ) (f n) (r n))
        (radialExteriorErrorField_continuous κ (ν n) _ (radialExteriorCutoffPower_continuous n m δ)
          (f n) (hf n) (r n))
        (fun t => by rw [radialExteriorErrorField_zero]; exact (r n).norm_coe_le_norm t)
        (radialExteriorErrorField_difference κ _ (radialExteriorCutoffRate_nonneg n m δ)
          (ν n) _ (radialExteriorCutoffPower_difference n m δ hδ) (f n) (r n))
      exact ⟨v,fun _ => ⟨hv,hi,hd⟩⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose v hv using hvex
  have hB : Tendsto (fun n => radialExteriorMatrixBound (ν n)) atTop
      (nhds (radialExteriorMatrixBound ν₀)) := by
    have hc : Continuous radialExteriorMatrixBound := by unfold radialExteriorMatrixBound; fun_prop
    exact hc.continuousAt.tendsto.comp hν
  have hL : Tendsto L atTop (nhds (radialExteriorMatrixBound ν₀)) := by
    simpa only [L,add_zero] using hB.add (radialExteriorCutoffRate_tendsto m δ hδ hsmall)
  have he : ∀ᶠ n in atTop, L n < κ := hL.eventually (gt_mem_nhds hκ)
  have hspec := he.mono (fun n hn => hv n hn)
  refine ⟨v,w,?_,hw,?_,hspec⟩
  · exact radialExterior_tail_fixedPoint_limit κ ν ν₀ m δ hν hδ hsmall hκ f hf r r₀ hr v w
      (hspec.mono (fun _ h => h.2.1)) hw
  · intro t
    simpa only [add_assoc] using hwd t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorCommonTail
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nonvanishing nonlinear exterior solutions on a common tail for convergent parameters. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem exists_radialExterior_common_tail_data (ν m : ℕ → ℂ) (ν₀ m₀ : ℂ)
    (hν : Tendsto ν atTop (nhds ν₀)) (hm : Tendsto m atTop (nhds m₀))
    (δ : ℝ) (hδ : 0 < δ) (hδm : δ < ‖m₀‖) (hsmall : ‖m₀‖+2*δ < 1) :
    ∃ S : ℝ, 0 ≤ S ∧ ∃ Z : ℕ → ℝ → ℂ × ℂ, ∃ Z₀ : ℝ → ℂ × ℂ,
      TendstoUniformlyOn Z Z₀ atTop (Ici (0 : ℝ)) ∧
      (∀ n, Tendsto (Z n) atTop (nhds (m n,0))) ∧
      Tendsto Z₀ atTop (nhds (m₀,0)) ∧
      (∃ j : ℕ, ∃ w : ℝ →ᵇ ℂ × ℂ, radialExteriorMatrixBound ν₀ < 2*(j : ℝ) ∧
        Z₀ = fun t => radialPolynomialJet (radialFreeExpansion ν₀ m₀ j) t+
          radialExteriorUnweight (2*(j : ℝ)) w t) ∧
      (∃ j : ℕ, ∃ v : ℕ → ℝ →ᵇ ℂ × ℂ,
        (∀ n, Z n=fun t => radialPolynomialJet (radialExteriorExpansion (ν n) n (m n) j) t+
          radialExteriorUnweight (2*(j : ℝ)) (v n) t) ∧
        ∀ᶠ n in atTop, radialExteriorMatrixBound (ν n)+
          radialExteriorCutoffRate n m₀ δ < 2*(j : ℝ)) ∧
      (∀ t, S ≤ t → HasDerivAt (fun s => (Z₀ s).1) (Z₀ t).2 t ∧
        HasDerivAt (fun s => (Z₀ s).2)
          (-(2*ν₀+10+Complex.I*(Real.exp (2*t)/2 : ℝ))*(Z₀ t).2-
            ν₀*(ν₀+10)*(Z₀ t).1) t) ∧
      ∀ᶠ n in atTop, ∀ t, S ≤ t →
        (Z n t).1 ≠ 0 ∧ HasDerivAt (fun s => (Z n s).1) (Z n t).2 t ∧
        HasDerivAt (fun s => (Z n s).2)
          (-(2*ν n+10+Complex.I*(Real.exp (2*t)/2 : ℝ))*(Z n t).2-
            ν n*(ν n+10)*(Z n t).1+oddPowerNonlinearity n (Z n t).1) t := by
  have hm01 : ‖m₀‖ < 1 := by linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (radialExteriorMatrixBound ν₀/2)
  let κ : ℝ := 2*(j : ℝ)
  have hκ : radialExteriorMatrixBound ν₀ < κ := by dsimp [κ] <;> linarith
  have hκ0 : 0 < κ := (radialExteriorMatrixBound_pos ν₀).trans hκ
  have hB : Tendsto (fun n => radialExteriorMatrixBound (ν n)) atTop
      (nhds (radialExteriorMatrixBound ν₀)) := by
    have hc : Continuous radialExteriorMatrixBound := by unfold radialExteriorMatrixBound; fun_prop
    exact hc.continuousAt.tendsto.comp hν
  have hmargin : ∀ᶠ n in atTop, radialExteriorMatrixBound (ν n)+
      radialExteriorCutoffRate n m₀ δ < κ := by
    have hh := hB.add (radialExteriorCutoffRate_tendsto m₀ δ hδ.le hsmall)
    rw [add_zero] at hh
    exact hh.eventually (gt_mem_nhds hκ)
  let P : ℕ → ℂ[X] := fun n => radialExteriorExpansion (ν n) n (m n) j
  let Q := radialFreeExpansion ν₀ m₀ j
  obtain ⟨T,hT,R,R₀,hR,hR₀,hr⟩ :=
    exists_radialExterior_bounded_residual_family ν m ν₀ m₀ hν hm hm01 j
  let f : ℕ → ℝ → ℂ := fun n => boundedRadialPolynomialAfter T (P n)
  let r : ℕ → ℝ →ᵇ ℂ × ℂ := fun n => boundedRadialResidualAfter T (R n)
  obtain ⟨v,w,hvw,_,hwd,hv⟩ := exists_radialExterior_convergent_corrections κ ν ν₀ m₀ δ hν hδ.le
    hsmall hκ f (fun n => (boundedRadialPolynomialAfter T (P n)).continuous)
    r (boundedRadialResidualAfter T R₀) hr
  let Z : ℕ → ℝ → ℂ × ℂ := fun n t => radialPolynomialJet (P n) t+radialExteriorUnweight κ (v n) t
  let Z₀ : ℝ → ℂ × ℂ := fun t => radialPolynomialJet Q t+radialExteriorUnweight κ w t
  have hZ : TendstoUniformlyOn Z Z₀ atTop (Ici (0 : ℝ)) :=
    radialExterior_corrected_jet_uniform_limit κ hκ0.le ν m ν₀ m₀ hν hm hm01 j v w hvw
  have hZlim : ∀ n, Tendsto (Z n) atTop (nhds (m n,0)) := by
    intro n
    simpa only [P,radialExteriorExpansion_constant] using
      radialExterior_corrected_jet_tendsto κ hκ0 (P n) (v n)
  have hZ₀lim : Tendsto Z₀ atTop (nhds (m₀,0)) := by
    simpa only [Q,radialFreeExpansion_constant] using
      radialExterior_corrected_jet_tendsto κ hκ0 Q w
  have hP : TendstoUniformlyOn (fun n => radialPolynomialJet (P n)) (radialPolynomialJet Q)
      atTop (Ici (0 : ℝ)) :=
    radialPolynomialJet_uniform_limit P Q j
      (Eventually.of_forall (fun n => radialExteriorExpansion_degree _ _ _ _))
      (radialFreeExpansion_degree _ _ _)
      (fun k _ => radialExteriorExpansion_coefficient_limit ν m ν₀ m₀ hν hm hm01 j k)
  have hQlim : Tendsto (radialPolynomialJet Q) atTop (nhds (m₀,0)) := by
    simpa only [Q,radialFreeExpansion_constant] using radialPolynomialJet_tendsto Q
  obtain ⟨SP,_,hSP⟩ := radial_uniform_tail_near_limit (fun n => radialPolynomialJet (P n))
    (radialPolynomialJet Q) (m₀,0) δ hδ hP hQlim
  obtain ⟨SF,_,hSF⟩ := radial_uniform_tail_near_limit Z Z₀ (m₀,0) δ hδ hZ hZ₀lim
  let S := max T (max SP SF)
  refine ⟨S,hT.trans (le_max_left _ _),Z,Z₀,hZ,hZlim,hZ₀lim,
    ⟨j,w,hκ,rfl⟩,⟨j,v,(fun _ => rfl),hmargin⟩,?_,?_⟩
  · intro t ht
    exact radialExterior_free_tail_from_correction ν₀ T j Q R₀ hR₀ w t
      ((le_max_left T _).trans ht) (hwd t)
  filter_upwards [hv,hSP,hSF] with n hvn hpn hfn t ht
  have htT : T ≤ t := (le_max_left T _).trans ht
  have htSP : SP ≤ t := ((le_max_left SP SF).trans (le_max_right T _)).trans ht
  have htSF : SF ≤ t := ((le_max_right SP SF).trans (le_max_right T _)).trans ht
  have hpn' : ‖radialExteriorPolynomialFunction (P n) t-m₀‖ < δ := by
    exact (norm_fst_le (radialPolynomialJet (P n) t-(m₀,0))).trans_lt (hpn t htSP)
  have hfn' : ‖(Z n t).1-m₀‖ < δ :=
    (norm_fst_le (Z n t-(m₀,0))).trans_lt (hfn t htSF)
  have hne : (Z n t).1 ≠ 0 := by
    intro hz
    rw [hz,zero_sub,norm_neg] at hfn'
    exact (hδm.trans hfn').false
  refine ⟨hne,?_⟩
  have hd := radialExterior_tail_cutoff_removal (ν n) m₀ n j δ T (P n) (R n)
    (hR n) (v n) t htT hpn'.le hfn'.le (hvn.2.2 t)
  exact hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_NormalizedSlowDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.slowLaguerreB_zero _root_.OAI.DefocusingNLS.slowLaguerreC_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The differential recurrence of the normalized outgoing solution -/

open Filter Topology

namespace DefocusingNLS

theorem hasDerivAt_normalizedSlowSolution (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    HasDerivAt (normalizedSlowSolution q m)
      (-q * ((m : ℂ) - 1 - q) / x ^ 2 * normalizedSlowSolution (q + 1) m x) x := by
  have hslit : x ∈ Complex.slitPlane := by
    rcases hx.eq_or_lt with hr | hr
    · apply Complex.mem_slitPlane_iff.mpr
      right
      intro hi
      exact hx0 (Complex.ext hr.symm hi)
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl hr)
  have hp := (hasDerivAt_id x).cpow_const (c := q) hslit
  have hh := hasDerivAt_regularizedSlowSolution_shift_closed q m x hq hx hx0
  have hc := regularizedSlowSolution_contiguous q m x hq hx hx0
  have he : x ^ (q + 1) = x ^ (q - 1) * x ^ (2 : ℕ) := by
    calc
      x ^ (q + 1) = x ^ ((q - 1) + 2) := by congr 1; ring
      _ = _ := by rw [Complex.cpow_add _ _ hx0, Complex.cpow_two]
  have he1 : x ^ q = x ^ (q - 1) * x := by
    calc
      x ^ q = x ^ ((q - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
  convert! hp.mul hh using 1
  all_goals try with_reducible_and_instances rfl
  simp only [normalizedSlowSolution, id_eq, he, he1, mul_one]
  rw [hc]
  field_simp
  ring

/-- The normalized solution is uniformly bounded for large arguments in the
closed right half-plane, including the two imaginary rays. -/
theorem normalizedSlowSolution_bounded (q : ℂ) (m : ℕ) (hq : -1 < q.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, 0 ≤ x.re → 1 ≤ ‖x‖ →
      ‖normalizedSlowSolution q m x‖ ≤ C := by
  obtain ⟨A, hA, hb⟩ := regularizedSlowSolution_first_remainder q m hq
  refine ⟨A + 1, by linarith, ?_⟩
  intro x hx hn
  calc
    ‖normalizedSlowSolution q m x‖ ≤ ‖normalizedSlowSolution q m x - 1‖ + 1 := by
      simpa only [norm_one] using norm_le_norm_sub_add (normalizedSlowSolution q m x) 1
    _ ≤ A / ‖x‖ + 1 := add_le_add (hb x hx hn) le_rfl
    _ ≤ A + 1 := add_le_add (div_le_self hA hn) le_rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_CompactifiedSlowContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.slowLaguerreB_zero _root_.OAI.DefocusingNLS.slowLaguerreC_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous extension of the normalized slow solution at inverse radius zero -/

open Filter Topology Set

namespace DefocusingNLS

noncomputable def compactifiedSlowSolution (q : ℂ) (m : ℕ) (x : ℂ) (t : ℝ) : ℂ :=
  if t = 0 then 1 else normalizedSlowSolution q m (x / (t : ℂ))

@[simp] theorem compactifiedSlowSolution_zero (q : ℂ) (m : ℕ) (x : ℂ) :
    compactifiedSlowSolution q m x 0 = 1 := by simp [compactifiedSlowSolution]

theorem compactifiedSlowSolution_pos (q : ℂ) (m : ℕ) (x : ℂ) {t : ℝ} (ht : 0 < t) :
    compactifiedSlowSolution q m x t = normalizedSlowSolution q m (x / (t : ℂ)) := by
  simp [compactifiedSlowSolution, ht.ne']

theorem continuousWithinAt_compactifiedSlowSolution_zero (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    ContinuousWithinAt (compactifiedSlowSolution q m x) (Ioi 0) 0 := by
  obtain ⟨A, hA, hb⟩ := regularizedSlowSolution_first_remainder q m hq
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖compactifiedSlowSolution q m x t - 1‖ ≤ (A / ‖x‖) * t := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hxn).filter_mono nhdsWithin_le_nhds] with t ht htx
    rw [compactifiedSlowSolution_pos q m x ht]
    have hn : 1 ≤ ‖x / (t : ℂ)‖ := by
      rw [norm_div, Complex.norm_of_nonneg ht.le]
      exact (le_div_iff₀ ht).mpr (by linarith)
    have hh := hb (x / (t : ℂ)) (slow_div_real_re_nonneg hx ht) hn
    apply hh.trans_eq
    rw [norm_div, Complex.norm_of_nonneg ht.le]
    field_simp
  have hz : Tendsto (fun t : ℝ => (A / ‖x‖) * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (A / ‖x‖) * t) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hh := (squeeze_zero_norm' hbound hz).add_const (1 : ℂ)
  rw [ContinuousWithinAt, compactifiedSlowSolution_zero]
  simpa only [sub_add_cancel, zero_add] using hh

theorem continuousAt_compactifiedSlowSolution_pos (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (compactifiedSlowSolution q m x) t := by
  have hy := slow_div_real_re_nonneg hx ht
  have hy0 : x / (t : ℂ) ≠ 0 := div_ne_zero hx0 (Complex.ofReal_ne_zero.mpr ht.ne')
  have hnorm := (hasDerivAt_normalizedSlowSolution q m (x / (t : ℂ)) hq hy hy0).continuousAt
  have harg : ContinuousAt (fun u : ℝ => x / (u : ℂ)) t :=
    continuousAt_const.div Complex.continuous_ofReal.continuousAt
      (Complex.ofReal_ne_zero.mpr ht.ne')
  have he : compactifiedSlowSolution q m x =ᶠ[𝓝 t]
      (fun u : ℝ => normalizedSlowSolution q m (x / (u : ℂ))) := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    exact compactifiedSlowSolution_pos q m x hu
  exact (ContinuousAt.comp (f := fun u : ℝ => x / (u : ℂ))
    (g := normalizedSlowSolution q m) hnorm harg).congr
      (by simpa only [Function.comp_def] using he.symm)

theorem continuousOn_compactifiedSlowSolution (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    ContinuousOn (compactifiedSlowSolution q m x) (Ici 0) := by
  intro t ht
  change 0 ≤ t at ht
  rcases ht.eq_or_lt with he | ht
  · subst t
    rw [ContinuousWithinAt, ← Ioi_union_left, nhdsWithin_union]
    have h0 := continuousWithinAt_compactifiedSlowSolution_zero q m x hq hx hx0
    rw [ContinuousWithinAt] at h0
    exact h0.sup (by simpa only [nhdsWithin_singleton] using
      tendsto_pure_nhds (compactifiedSlowSolution q m x) (0 : ℝ))
  · exact (continuousAt_compactifiedSlowSolution_pos q m x hq hx hx0 ht).continuousWithinAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_CompactifiedSlowDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A regular derivative recurrence at inverse radius zero -/

open Filter Topology Set

namespace DefocusingNLS

attribute [local irreducible] normalizedSlowSolution

theorem hasDerivAt_compactifiedSlowSolution_pos (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (compactifiedSlowSolution q m x)
      (q * ((m : ℂ) - 1 - q) / x * compactifiedSlowSolution (q + 1) m x t) t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hy0 : x / (t : ℂ) ≠ 0 := div_ne_zero hx0 ht0
  have ha : HasDerivAt (fun u : ℝ => x / (u : ℂ)) (-x / (t : ℂ) ^ 2) t := by
    convert! (((hasDerivAt_const (t : ℂ) x).div (hasDerivAt_id (t : ℂ)) ht0).comp_ofReal) using 1
    all_goals try with_reducible_and_instances rfl
    simp only [id_eq]
    ring
  have hn := hasDerivAt_normalizedSlowSolution q m (x / (t : ℂ)) hq
    (slow_div_real_re_nonneg hx ht) hy0
  have he : compactifiedSlowSolution q m x =ᶠ[𝓝 t]
      (fun u : ℝ => normalizedSlowSolution q m (x / (u : ℂ))) := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    exact compactifiedSlowSolution_pos q m x hu
  convert! (hn.comp t ha).congr_of_eventuallyEq he using 1
  all_goals try with_reducible_and_instances rfl
  rw [compactifiedSlowSolution_pos (q + 1) m x ht]
  field_simp

/-- The derivative at the endpoint is obtained from the actual normalized
integral and its limit, not imposed as a formal asymptotic coefficient. -/
theorem hasDerivWithinAt_compactifiedSlowSolution_zero (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    HasDerivWithinAt (compactifiedSlowSolution q m x)
      (q * ((m : ℂ) - 1 - q) / x) (Ici 0) 0 := by
  have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
    (s := Ioi 0)
    (fun t ht => (hasDerivAt_compactifiedSlowSolution_pos q m x hq hx hx0 ht).differentiableAt.differentiableWithinAt)
    (continuousWithinAt_compactifiedSlowSolution_zero q m x hq hx hx0) self_mem_nhdsWithin
  have hc := (continuousWithinAt_compactifiedSlowSolution_zero (q + 1) m x hq' hx hx0).const_mul
    (q * ((m : ℂ) - 1 - q) / x)
  have he : (fun t : ℝ => deriv (compactifiedSlowSolution q m x) t) =ᶠ[𝓝[>] 0]
      (fun t => q * ((m : ℂ) - 1 - q) / x * compactifiedSlowSolution (q + 1) m x t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hasDerivAt_compactifiedSlowSolution_pos q m x hq hx hx0 ht).deriv
  simpa only [compactifiedSlowSolution_zero, mul_one] using hc.congr' he.symm

theorem hasDerivWithinAt_compactifiedSlowSolution (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (compactifiedSlowSolution q m x)
      (q * ((m : ℂ) - 1 - q) / x * compactifiedSlowSolution (q + 1) m x t) (Ici 0) t := by
  change 0 ≤ t at ht
  rcases ht.eq_or_lt with he | ht
  · subst t
    simpa only [compactifiedSlowSolution_zero, mul_one] using
      hasDerivWithinAt_compactifiedSlowSolution_zero q m x hq hx hx0
  · exact (hasDerivAt_compactifiedSlowSolution_pos q m x hq hx hx0 ht).hasDerivWithinAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_CompactifiedSlowSmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smoothness and exact jets of the compactified slow solution -/

open Set
open scoped ContDiff

namespace DefocusingNLS

theorem contDiffOn_compactifiedSlowSolution (n : ℕ) (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    ContDiffOn ℝ n (compactifiedSlowSolution q m x) (Ici 0) := by
  induction n generalizing q with
  | zero =>
      exact contDiffOn_zero.mpr (continuousOn_compactifiedSlowSolution q m x hq hx hx0)
  | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
      refine ⟨fun t ht => (hasDerivWithinAt_compactifiedSlowSolution q m x hq hx hx0 ht).differentiableWithinAt,
        by simp, ?_⟩
      have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
      have hi : ContDiffOn ℝ n
          (fun t => q * ((m : ℂ) - 1 - q) / x * compactifiedSlowSolution (q + 1) m x t)
          (Ici 0) := contDiffOn_const.mul (ih (q + 1) hq')
      apply hi.congr
      intro t ht
      exact (hasDerivWithinAt_compactifiedSlowSolution q m x hq hx hx0 ht).derivWithin
        ((uniqueDiffOn_Ici 0) t ht)

theorem iteratedDerivWithin_compactifiedSlowSolution (n : ℕ) (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin n (compactifiedSlowSolution q m x) (Icc 0 1) t =
      slowAsymptoticJet q m n / x ^ n * compactifiedSlowSolution (q + n) m x t := by
  induction n generalizing q with
  | zero => simp [slowAsymptoticJet]
  | succ n ih =>
      have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
      have hd : EqOn (derivWithin (compactifiedSlowSolution q m x) (Icc 0 1))
          (fun u => q * ((m : ℂ) - 1 - q) / x * compactifiedSlowSolution (q + 1) m x u)
          (Icc 0 1) := by
        intro u hu
        exact ((hasDerivWithinAt_compactifiedSlowSolution q m x hq hx hx0 hu.1).mono
          (fun _ h => h.1)).derivWithin ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) u hu)
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hd ht,
        iteratedDerivWithin_const_mul_field, ih (q + 1) hq']
      have he : q + 1 + n = q + (n + 1 : ℕ) := by push_cast <;> ring
      rw [he, slowAsymptoticJet, pow_succ]
      field_simp

theorem iteratedDerivWithin_compactifiedSlowSolution_zero (n : ℕ) (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    iteratedDerivWithin n (compactifiedSlowSolution q m x) (Icc 0 1) 0 =
      slowAsymptoticJet q m n / x ^ n := by
  rw [iteratedDerivWithin_compactifiedSlowSolution n q m x hq hx hx0 ⟨le_rfl, by norm_num⟩,
    compactifiedSlowSolution_zero, mul_one]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowAllOrdersAsymptotic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # All-order outgoing asymptotics on the closed right half-plane

Taylor expansion of the actual compactified integral gives a remainder
uniform in the argument, including the nonzero imaginary boundary.
-/

open Set

namespace DefocusingNLS

theorem compactifiedSlowSolution_uniform_bound (q : ℂ) (m : ℕ) (hq : -1 < q.re) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℂ, 0 ≤ x.re → 1 ≤ ‖x‖ →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖compactifiedSlowSolution q m x t‖ ≤ C := by
  obtain ⟨A, hA, hb⟩ := normalizedSlowSolution_bounded q m hq
  refine ⟨max A 1, le_max_right _ _, ?_⟩
  intro x hx hn t ht
  by_cases ht0 : t = 0
  · simpa only [ht0, compactifiedSlowSolution_zero, norm_one] using le_max_right A 1
  · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    rw [compactifiedSlowSolution_pos q m x htp]
    apply (hb (x / (t : ℂ)) (slow_div_real_re_nonneg hx htp) ?_).trans (le_max_left _ _)
    rw [norm_div, Complex.norm_of_nonneg ht.1]
    exact (le_div_iff₀ htp).mpr (by linarith [ht.2])

theorem taylorWithinEval_compactifiedSlowSolution (n : ℕ) (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    taylorWithinEval (compactifiedSlowSolution q m x) n (Icc 0 1) 0 1 =
      slowAsymptoticPolynomial q m n x := by
  rw [taylor_within_apply]
  unfold slowAsymptoticPolynomial
  apply Finset.sum_congr rfl
  intro j hj
  rw [iteratedDerivWithin_compactifiedSlowSolution_zero j q m x hq hx hx0]
  simp only [sub_zero, one_pow, mul_one]

/-- For every finite order the normalized defining integral has a uniform
inverse-power expansion, rather than just a formal series. -/
theorem regularizedSlowSolution_allOrders_remainder (n : ℕ) (q : ℂ) (m : ℕ)
    (hq : -1 < q.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, 0 ≤ x.re → 1 ≤ ‖x‖ →
      ‖normalizedSlowSolution q m x - slowAsymptoticPolynomial q m n x‖ ≤
        C / ‖x‖ ^ (n + 1) := by
  have hqn : -1 < (q + (n + 1 : ℕ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
  obtain ⟨A, hA, hbound⟩ := compactifiedSlowSolution_uniform_bound
    (q + (n + 1 : ℕ)) m hqn
  let C := ‖slowAsymptoticJet q m (n + 1)‖ * A
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro x hx hn
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hn).ne'
  have hf := (contDiffOn_compactifiedSlowSolution (n + 1) q m x hq hx hx0).mono
    (show Icc (0 : ℝ) 1 ⊆ Ici 0 from fun _ ht => ht.1)
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (n + 1) (compactifiedSlowSolution q m x) (Icc 0 1) t‖ ≤
        C / ‖x‖ ^ (n + 1) := by
    intro t ht
    rw [iteratedDerivWithin_compactifiedSlowSolution (n + 1) q m x hq hx hx0 ht,
      norm_mul, norm_div, norm_pow]
    calc
      _ ≤ (‖slowAsymptoticJet q m (n + 1)‖ / ‖x‖ ^ (n + 1)) * A :=
        mul_le_mul_of_nonneg_left (hbound x hx hn t ht) (by positivity)
      _ = C / ‖x‖ ^ (n + 1) := by dsimp [C] <;> ring
  have ht := taylor_mean_remainder_bound (f := compactifiedSlowSolution q m x)
    (by norm_num : (0 : ℝ) ≤ 1) hf (show (1 : ℝ) ∈ Icc 0 1 from ⟨by norm_num, le_rfl⟩) hD
  rw [taylorWithinEval_compactifiedSlowSolution n q m x hq hx hx0] at ht
  simp only [compactifiedSlowSolution, ite_eq_right one_ne_zero, Complex.ofReal_one,
    div_one, sub_zero, one_pow, mul_one] at ht
  apply ht.trans
  apply div_le_self (div_nonneg hC (by positivity))
  have hf : (1 : ℕ) ≤ n.factorial := Nat.factorial_pos n
  exact_mod_cast hf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeEulerExpansion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The velocity expansion agrees with the differentiated outgoing H expansion. -/

open Polynomial
namespace DefocusingNLS

theorem radialFreeExpansion_euler_shift (q m : ℂ) (j : ℕ) :
    radialPolynomialEuler (radialFreeExpansion (-2*q) m (j+1))=
      C (-8*Complex.I*m*q*(5-q))*(X*radialFreeExpansion (-2*(q+1)) 1 j) := by
  ext k
  rw [radialPolynomialEuler_coeff,coeff_C_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul]
    by_cases hk : k ≤ j
    · rw [radialFreeExpansion_coefficient _ _ _ _ (Nat.succ_le_succ hk),
        radialFreeExpansion_coefficient _ _ _ _ hk]
      have hq : -(-2*q)/2=q := by ring
      have hq' : -(-2*(q+1))/2=q+1 := by ring
      simp only [radialFreePochhammerCoefficient,hq,hq',slowAsymptoticJet,
        Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
      field_simp
      ring
    · have hk' : j < k := Nat.lt_of_not_ge hk
      rw [coeff_eq_zero_of_natDegree_lt ((radialFreeExpansion_degree _ _ _).trans_lt
          (Nat.succ_lt_succ hk')),
        coeff_eq_zero_of_natDegree_lt ((radialFreeExpansion_degree _ _ _).trans_lt hk'),
        mul_zero,mul_zero]

theorem radialFreeExpansion_euler_eval_slowAsymptotic (q m x z : ℂ) (j : ℕ)
    (hxz : (4*Complex.I*z)*x=1) :
    (radialPolynomialEuler (radialFreeExpansion (-2*q) m (j+1))).eval z=
      -8*Complex.I*m*q*(5-q)*z*slowAsymptoticPolynomial (q+1) 6 j x := by
  rw [radialFreeExpansion_euler_shift,eval_mul,eval_C,eval_mul,eval_X,
    radialFreeExpansion_eval_slowAsymptotic _ _ _ _ _ hxz]
  have hq' : -(-2*(q+1))/2=q+1 := by ring
  rw [hq']
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_NormalizedSlowEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The differential equation for the actual normalized outgoing H solution. -/

namespace DefocusingNLS

noncomputable def normalizedSlowFirst (q : ℂ) (m : ℕ) (x : ℂ) : ℂ :=
  q*x^(q-1)*regularizedSlowSolution q m x+
    x^q*deriv (regularizedSlowSolution q m) x

theorem hasDerivAt_normalizedSlowFirst_value (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : x ∈ Complex.slitPlane) :
    HasDerivAt (normalizedSlowSolution q m) (normalizedSlowFirst q m x) x := by
  have hf := (analyticOnNhd_regularizedSlowSolution_slit q m hq x hx).differentiableAt.hasDerivAt
  refine (((hasDerivAt_id x).cpow_const (c := q) hx).mul hf).congr_deriv (Eq.symm ?_)
  · simp only [normalizedSlowFirst,id_eq,mul_one]

theorem hasDerivAt_normalizedSlowFirst (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : x ∈ Complex.slitPlane) :
    HasDerivAt (normalizedSlowFirst q m)
      (q*(q-1)*x^(q-2)*regularizedSlowSolution q m x+
        2*q*x^(q-1)*deriv (regularizedSlowSolution q m) x+
        x^q*deriv (deriv (regularizedSlowSolution q m)) x) x := by
  have ha := analyticOnNhd_regularizedSlowSolution_slit q m hq
  have hf := (ha x hx).differentiableAt.hasDerivAt
  have hdf := (ha.deriv x hx).differentiableAt.hasDerivAt
  have hp := (hasDerivAt_id x).cpow_const (c := q) hx
  have hp1 := (hasDerivAt_id x).cpow_const (c := q-1) hx
  refine (((hp1.const_mul q).mul hf).add (hp.mul hdf)).congr_deriv (Eq.symm ?_)
  · simp only [id_eq,mul_one]
    rw [show q-1-1=q-2 by ring]
    ring

theorem normalizedSlowFirst_eq_shift (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    normalizedSlowFirst q m x =
      -q*((m : ℂ)-1-q)/x^2*normalizedSlowSolution (q+1) m x := by
  have hs : x ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rcases hx.eq_or_lt with h | h
    · right
      intro hi
      exact hx0 (Complex.ext h.symm hi)
    · exact Or.inl h
  exact (hasDerivAt_normalizedSlowFirst_value q m x hq hs).unique
    (hasDerivAt_normalizedSlowSolution q m x hq hx hx0)

theorem normalizedSlowSolution_equation (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    x^2*deriv (normalizedSlowFirst q m) x+
      (((m : ℂ)-2*q)*x-x^2)*normalizedSlowFirst q m x+
        q*(q+1-m)*normalizedSlowSolution q m x=0 := by
  have hs : x ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rcases hx.eq_or_lt with h | h
    · right
      intro hi
      exact hx0 (Complex.ext h.symm hi)
    · exact Or.inl h
  rw [(hasDerivAt_normalizedSlowFirst q m x hq hs).deriv]
  have he1 : x^(q-1)*x=x^q := by
    calc
      _ = x^(q-1)*x^(1 : ℂ) := by rw [Complex.cpow_one]
      _ = x^((q-1)+1) := (Complex.cpow_add _ _ hx0).symm
      _ = _ := by congr 1; ring
  have he2 : x^(q-2)*x^2=x^q := by
    calc
      _ = x^(q-2)*x^(2 : ℂ) := by rw [Complex.cpow_two]
      _ = x^((q-2)+2) := (Complex.cpow_add _ _ hx0).symm
      _ = _ := by congr 1; ring
  have hK := regularizedSlowSolution_kummer_equation_closed q m x hq hx hx0
  dsimp only [normalizedSlowFirst,normalizedSlowSolution]
  calc
    _ = x^q*x*(x*deriv (deriv (regularizedSlowSolution q m)) x+
      ((m : ℂ)-x)*deriv (regularizedSlowSolution q m) x-q*regularizedSlowSolution q m x) := by
      linear_combination
        q*(q-1)*regularizedSlowSolution q m x*he2 +
        (q*((m : ℂ)-2*q)*regularizedSlowSolution q m x+
          2*q*x*deriv (regularizedSlowSolution q m) x)*he1 -
        q*regularizedSlowSolution q m x*he1*x
    _ = 0 := by rw [hK,mul_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeSlowEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual H solution in the logarithmic slow exterior coordinates. -/

namespace DefocusingNLS

noncomputable def radialFreeSlowValue (q m : ℂ) (t : ℝ) : ℂ :=
  m*normalizedSlowSolution q 6 (radialFreeSlowArgument t)

noncomputable def radialFreeSlowVelocity (q m : ℂ) (t : ℝ) : ℂ :=
  m*(2*radialFreeSlowArgument t*normalizedSlowFirst q 6 (radialFreeSlowArgument t))

theorem radialFreeSlowArgument_mem_slit (t : ℝ) :
    radialFreeSlowArgument t ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  simp only [radialFreeSlowArgument,neg_mul,Complex.neg_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add]
  exact neg_ne_zero.mpr (ne_of_gt (div_pos (Real.exp_pos _) (by norm_num)))

theorem radialFreeSlowArgument_re (t : ℝ) : (radialFreeSlowArgument t).re=0 := by
  simp only [radialFreeSlowArgument,neg_mul,Complex.neg_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_self,neg_zero]

theorem radialFreeSlowArgument_ne_zero (t : ℝ) : radialFreeSlowArgument t ≠ 0 :=
  Complex.slitPlane_ne_zero (radialFreeSlowArgument_mem_slit t)

theorem hasDerivAt_radialFreeSlowArgument (t : ℝ) :
    HasDerivAt radialFreeSlowArgument (2*radialFreeSlowArgument t) t := by
  have he := ((((hasDerivAt_id t).const_mul 2).exp).div_const 4).ofReal_comp.const_mul (-Complex.I)
  refine he.congr_deriv (Eq.symm ?_)
  · simp only [radialFreeSlowArgument,id_eq,mul_one]
    push_cast
    ring

theorem hasDerivAt_radialFreeSlowValue (q m : ℂ) (hq : -1 < q.re) (t : ℝ) :
    HasDerivAt (radialFreeSlowValue q m) (radialFreeSlowVelocity q m t) t := by
  have h := (hasDerivAt_normalizedSlowFirst_value q 6 (radialFreeSlowArgument t) hq
    (radialFreeSlowArgument_mem_slit t)).scomp t (hasDerivAt_radialFreeSlowArgument t)
  refine (h.const_mul m).congr_deriv (Eq.symm ?_)
  · dsimp only [radialFreeSlowVelocity]
    ring

theorem hasDerivAt_radialFreeSlowVelocity (q m : ℂ) (hq : -1 < q.re) (t : ℝ) :
    HasDerivAt (radialFreeSlowVelocity q m)
      (-(10-4*q+Complex.I*(Real.exp (2*t)/2 : ℝ))*radialFreeSlowVelocity q m t-
        4*q*(q-5)*radialFreeSlowValue q m t) t := by
  have hx := hasDerivAt_radialFreeSlowArgument t
  have hF := (hasDerivAt_normalizedSlowFirst q 6 (radialFreeSlowArgument t) hq
    (radialFreeSlowArgument_mem_slit t)).scomp t hx
  have hFd : HasDerivAt (fun s => normalizedSlowFirst q 6 (radialFreeSlowArgument s))
      (deriv (normalizedSlowFirst q 6) (radialFreeSlowArgument t)*(2*radialFreeSlowArgument t)) t := by
    refine hF.congr_deriv (Eq.symm ?_)
    · rw [(hasDerivAt_normalizedSlowFirst q 6 (radialFreeSlowArgument t) hq
        (radialFreeSlowArgument_mem_slit t)).deriv]
      simp only [smul_eq_mul]
      ring
  have h := ((hx.const_mul 2).mul hFd).const_mul m
  apply h.congr_deriv
  have hK := normalizedSlowSolution_equation q 6 (radialFreeSlowArgument t) hq
    (by rw [radialFreeSlowArgument_re]) (radialFreeSlowArgument_ne_zero t)
  have hX : Complex.I*(Real.exp (2*t)/2 : ℝ) = -2*radialFreeSlowArgument t := by
    simp only [radialFreeSlowArgument]
    push_cast
    ring
  rw [hX]
  dsimp only [radialFreeSlowVelocity,radialFreeSlowValue]
  linear_combination 4*m*hK

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeSlowAsymptotic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative value and velocity expansions of the actual outgoing H profile. -/

namespace DefocusingNLS

theorem radialFreeSlowArgument_norm (t : ℝ) :
    ‖radialFreeSlowArgument t‖=Real.exp (2*t)/4 := by
  simp only [radialFreeSlowArgument,norm_neg,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_pos (by positivity)

theorem radialFreeSlowArgument_reciprocal (t : ℝ) :
    (4*Complex.I*(Real.exp (-2*t) : ℂ))*radialFreeSlowArgument t=1 := by
  have he : Real.exp (-2*t)*Real.exp (2*t)=1 := by
    rw [← Real.exp_add]
    simp
  have hec : (Real.exp (-2*t) : ℂ)*(Real.exp (2*t) : ℂ)=1 := by exact_mod_cast he
  simp only [radialFreeSlowArgument,Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination -Complex.I^2*hec - Complex.I_sq

theorem radialFreeSlowArgument_large (t : ℝ) (ht : Real.log 4/2 ≤ t) :
    1 ≤ ‖radialFreeSlowArgument t‖ := by
  rw [radialFreeSlowArgument_norm]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  have h := Real.exp_le_exp.mpr (show Real.log 4 ≤ 2*t by linarith)
  simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 4),one_mul] using h

theorem radialFreeSlowArgument_inverse_power (t : ℝ) (k : ℕ) :
    1/‖radialFreeSlowArgument t‖^k=4^k*Real.exp (-(2*(k : ℝ))*t) := by
  rw [radialFreeSlowArgument_norm,div_pow,one_div_div,← Real.exp_nat_mul]
  rw [div_eq_mul_inv,← Real.exp_neg]
  congr 2
  ring

theorem radialFreeSlowValue_remainder (q m : ℂ) (hq : -1 < q.re) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 4/2 ≤ t →
      ‖radialFreeSlowValue q m t-
        radialExteriorPolynomialFunction (radialFreeExpansion (-2*q) m j) t‖ ≤
          C*Real.exp (-(2*((j+1 : ℕ) : ℝ))*t) := by
  obtain ⟨A,hA,hb⟩ := regularizedSlowSolution_allOrders_remainder j q 6 hq
  refine ⟨‖m‖*A*4^(j+1),by positivity,?_⟩
  intro t ht
  have hq' : -(-2*q)/2=q := by ring
  have he := radialFreeExpansion_eval_slowAsymptotic (-2*q) m
    (radialFreeSlowArgument t) (Real.exp (-2*t) : ℂ) j (radialFreeSlowArgument_reciprocal t)
  rw [hq'] at he
  change ‖m*normalizedSlowSolution q 6 (radialFreeSlowArgument t)-
    (radialFreeExpansion (-2*q) m j).eval (Real.exp (-2*t) : ℂ)‖ ≤ _
  rw [he,← mul_sub,norm_mul]
  calc
    _ ≤ ‖m‖*(A/‖radialFreeSlowArgument t‖^(j+1)) :=
      mul_le_mul_of_nonneg_left (hb _ (by rw [radialFreeSlowArgument_re])
        (radialFreeSlowArgument_large t ht)) (norm_nonneg _)
    _ = _ := by rw [div_eq_mul_one_div,radialFreeSlowArgument_inverse_power]; ring

theorem radialFreeSlowVelocity_remainder (q m : ℂ) (hq : -1 < q.re) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 4/2 ≤ t →
      ‖radialFreeSlowVelocity q m t-
        radialExteriorPolynomialFunction (radialPolynomialEuler
          (radialFreeExpansion (-2*q) m (j+1))) t‖ ≤
          C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*t) := by
  have hq1 : -1 < (q+1).re := by change -1 < q.re+1; linarith
  obtain ⟨A,hA,hb⟩ := regularizedSlowSolution_allOrders_remainder j (q+1) 6 hq1
  let c : ℂ := -2*m*q*(5-q)
  refine ⟨‖c‖*A*4^(j+2),by positivity,?_⟩
  intro t ht
  let x := radialFreeSlowArgument t
  have hx : x ≠ 0 := radialFreeSlowArgument_ne_zero t
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hv : radialFreeSlowVelocity q m t=c/x*normalizedSlowSolution (q+1) 6 x := by
    rw [radialFreeSlowVelocity,normalizedSlowFirst_eq_shift q 6 _ hq
      (by rw [radialFreeSlowArgument_re]) hx]
    dsimp only [c,x]
    norm_num only [Nat.cast_ofNat]
    field_simp
  have hrec : 4*Complex.I*(Real.exp (-2*t) : ℂ)=1/x :=
    (eq_div_iff hx).mpr (radialFreeSlowArgument_reciprocal t)
  have hp : radialExteriorPolynomialFunction (radialPolynomialEuler
      (radialFreeExpansion (-2*q) m (j+1))) t =
      c/x*slowAsymptoticPolynomial (q+1) 6 j x := by
    rw [radialExteriorPolynomialFunction,radialFreeExpansion_euler_eval_slowAsymptotic
      q m x _ j (radialFreeSlowArgument_reciprocal t)]
    calc
      _ = c*(4*Complex.I*(Real.exp (-2*t) : ℂ))*slowAsymptoticPolynomial (q+1) 6 j x := by
        dsimp [c] <;> ring
      _ = _ := by rw [hrec]; ring
  rw [hv,hp,← mul_sub,norm_mul,norm_div]
  calc
    _ ≤ (‖c‖/‖x‖)*(A/‖x‖^(j+1)) :=
      mul_le_mul_of_nonneg_left (hb x (by rw [radialFreeSlowArgument_re])
        (radialFreeSlowArgument_large t ht)) (by positivity)
    _ = (‖c‖*A)*(1/‖x‖^(j+2)) := by
      rw [show j+2=(j+1)+1 by omega,pow_succ]
      field_simp
      ring
    _ = _ := by rw [radialFreeSlowArgument_inverse_power]; ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeSlowJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual H value/velocity jet and its complete finite-order outgoing expansion. -/

namespace DefocusingNLS

noncomputable def radialFreeSlowJet (q m : ℂ) (t : ℝ) : ℂ × ℂ :=
  (radialFreeSlowValue q m t,radialFreeSlowVelocity q m t)

theorem radialFreeSlowJet_hasDerivAt (q m : ℂ) (hq : -1 < q.re) (t : ℝ) :
    HasDerivAt (radialFreeSlowJet q m)
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(radialFreeSlowJet q m t).2)+
        radialExteriorErrorMatrix (-2*q) (radialFreeSlowJet q m t)) t := by
  have h := (hasDerivAt_radialFreeSlowValue q m hq t).prodMk
    (hasDerivAt_radialFreeSlowVelocity q m hq t)
  apply h.congr_deriv
  apply Prod.ext
  · simp [radialFreeSlowJet,radialExteriorErrorMatrix]
  · simp only [radialFreeSlowJet,Prod.snd_add,radialExteriorErrorMatrix,
      ContinuousLinearMap.prod_apply,neg_apply,
      add_apply,smul_apply,
      ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',smul_eq_mul]
    ring

theorem radialFreeSlowJet_remainder (q m : ℂ) (hq : -1 < q.re) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 4/2 ≤ t →
      ‖radialFreeSlowJet q m t-radialPolynomialJet (radialFreeExpansion (-2*q) m (j+1)) t‖ ≤
        C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*t) := by
  obtain ⟨A,hA,hv⟩ := radialFreeSlowValue_remainder q m hq (j+1)
  obtain ⟨B,hB,hw⟩ := radialFreeSlowVelocity_remainder q m hq j
  refine ⟨max A B,le_max_of_le_left hA,?_⟩
  intro t ht
  change max ‖radialFreeSlowValue q m t-radialExteriorPolynomialFunction _ t‖
    ‖radialFreeSlowVelocity q m t-radialExteriorPolynomialFunction _ t‖ ≤ _
  apply max_le
  · exact (hv t ht).trans (mul_le_mul_of_nonneg_right (le_max_left A B) (Real.exp_nonneg _))
  · exact (hw t ht).trans (mul_le_mul_of_nonneg_right (le_max_right A B) (Real.exp_nonneg _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorHIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Identify the constructed free correction with the actual outgoing H solution. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExterior_free_correction_eq_H (q m : ℂ) (hq : -1 < q.re)
    (j : ℕ) (T : ℝ) (w : ℝ →ᵇ ℂ × ℂ)
    (hκ : radialExteriorMatrixBound (-2*q) < 2*((j+1 : ℕ) : ℝ))
    (hODE : ∀ t, T ≤ t → HasDerivAt
      (fun s => radialPolynomialJet (radialFreeExpansion (-2*q) m (j+1)) s+
        radialExteriorUnweight (2*((j+1 : ℕ) : ℝ)) w s)
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*
          (radialPolynomialJet (radialFreeExpansion (-2*q) m (j+1)) t+
            radialExteriorUnweight (2*((j+1 : ℕ) : ℝ)) w t).2)+
        radialExteriorErrorMatrix (-2*q)
          (radialPolynomialJet (radialFreeExpansion (-2*q) m (j+1)) t+
            radialExteriorUnweight (2*((j+1 : ℕ) : ℝ)) w t)) t) :
    ∀ t, max T (max 0 (Real.log 4/2)) ≤ t →
      radialPolynomialJet (radialFreeExpansion (-2*q) m (j+1)) t+
        radialExteriorUnweight (2*((j+1 : ℕ) : ℝ)) w t=radialFreeSlowJet q m t := by
  obtain ⟨C,hC,hrem⟩ := radialFreeSlowJet_remainder q m hq j
  let κ : ℝ := 2*((j+1 : ℕ) : ℝ)
  let Z : ℝ → ℂ × ℂ := fun s =>
    radialPolynomialJet (radialFreeExpansion (-2*q) m (j+1)) s+radialExteriorUnweight κ w s
  let D : ℝ → ℂ × ℂ := fun s => Z s-radialFreeSlowJet q m s
  let S := max T (max 0 (Real.log 4/2))
  have hDS : ∀ s, S ≤ s → HasDerivAt D
      ((0,-Complex.I*(Real.exp (2*s)/2 : ℝ)*(D s).2)+radialExteriorErrorMatrix (-2*q) (D s)) s := by
    intro s hs
    exact radialExterior_free_difference_hasDerivAt (-2*q) Z (radialFreeSlowJet q m) s
      (hODE s ((le_max_left T _).trans hs)) (radialFreeSlowJet_hasDerivAt q m hq s)
  have hdec : ∀ s, S ≤ s → ‖D s‖ ≤ (‖w‖+C)*Real.exp (-κ*s) := by
    intro s hs
    have hs0 : 0 ≤ s := ((le_max_left 0 _).trans (le_max_right T _)).trans hs
    have hslog : Real.log 4/2 ≤ s := ((le_max_right 0 _).trans (le_max_right T _)).trans hs
    have he : Real.exp (-(2*((j+2 : ℕ) : ℝ))*s) ≤ Real.exp (-κ*s) := by
      apply Real.exp_le_exp.mpr
      dsimp [κ]
      push_cast
      nlinarith
    calc
      ‖D s‖ ≤ ‖radialExteriorUnweight κ w s‖+
          ‖radialPolynomialJet (radialFreeExpansion (-2*q) m (j+1)) s-radialFreeSlowJet q m s‖ := by
        dsimp [D,Z]
        convert norm_add_le (radialExteriorUnweight κ w s)
          (radialPolynomialJet (radialFreeExpansion (-2*q) m (j+1)) s-radialFreeSlowJet q m s) using 1
        all_goals try with_reducible_and_instances rfl
        abel_nf
      _ ≤ Real.exp (-κ*s)*‖w‖+C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*s) := by
        apply add_le_add (radialExteriorUnweight_norm κ s w ‖w‖ (w.norm_coe_le_norm s))
        rw [norm_sub_rev]
        exact hrem s hslog
      _ ≤ Real.exp (-κ*s)*‖w‖+C*Real.exp (-κ*s) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left he hC)
      _ = _ := by ring
  intro t ht
  exact sub_eq_zero.mp (radialExterior_free_fast_decay_zero (-2*q) D κ (‖w‖+C) S hDS hdec hκ t ht)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorOutgoingLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The H limit retains the nonlinear outgoing expansion and continuity data. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem exists_radialExterior_outgoing_H_limit (ν m : ℕ → ℂ) (q m₀ : ℂ)
    (hq : -1 < q.re) (hν : Tendsto ν atTop (nhds (-2*q)))
    (hm : Tendsto m atTop (nhds m₀)) (δ : ℝ)
    (hδ : 0 < δ) (hδm : δ < ‖m₀‖) (hsmall : ‖m₀‖+2*δ < 1) :
    ∃ S : ℝ, 0 ≤ S ∧ ∃ Z : ℕ → ℝ → ℂ × ℂ,
      TendstoUniformlyOn Z (radialFreeSlowJet q m₀) atTop (Ici S) ∧
      (∀ n, Continuous (Z n)) ∧
      (∀ᶠ n in atTop, HasRadialOutgoingExpansion (ν n) n (m n) (Z n)) ∧
      ∀ᶠ n in atTop, ∀ t, S ≤ t → (Z n t).1 ≠ 0 ∧
        HasDerivAt (Z n) (radialExteriorODEField (ν n) n t (Z n t)) t := by
  obtain ⟨T,hT,Z,Z₀,hconv,_,_,⟨j,w,hκ,heq⟩,⟨k,v,hrep,hmargin⟩,hfree,hactual⟩ :=
    exists_radialExterior_common_tail_data ν m (-2*q) m₀ hν hm δ hδ hδm hsmall
  have hj : j ≠ 0 := by
    intro hj
    rw [hj,Nat.cast_zero,mul_zero] at hκ
    exact (not_lt_of_ge (radialExteriorMatrixBound_pos (-2*q)).le) hκ
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  let S := max T (max 0 (Real.log 4/2))
  have hident : ∀ t, S ≤ t → Z₀ t=radialFreeSlowJet q m₀ t := by
    intro t ht
    rw [heq]
    apply radialExterior_free_correction_eq_H q m₀ hq j T w hκ ?_ t ht
    intro r hr
    have hh := (hfree r hr).1.prodMk (hfree r hr).2
    rw [heq] at hh
    apply hh.congr_deriv
    apply Prod.ext
    · simp [radialExteriorErrorMatrix]
    · simp only [radialExteriorErrorMatrix,ContinuousLinearMap.prod_apply,
        neg_apply,add_apply,smul_apply,ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd',smul_eq_mul,Prod.snd_add]
      ring
  have hS : 0 ≤ S := hT.trans (le_max_left _ _)
  refine ⟨S,hS,Z,?_,?_,?_,?_⟩
  · exact (hconv.mono (fun t ht => hS.trans ht)).congr_right (fun t ht => hident t ht)
  · intro n
    rw [hrep n]
    exact continuous_radialExterior_polynomialCorrection _ _ _
  · filter_upwards [hmargin,(tendsto_iff_norm_sub_tendsto_zero.mp hm).eventually
      (gt_mem_nhds hδ)] with n hn hmn
    refine ⟨k,v n,0,?_,fun t _ => congrFun (hrep n) t⟩
    have hmnorm : ‖m n‖ ≤ ‖m₀‖+2*δ := by
      have ht := norm_le_norm_sub_add (m n) m₀
      linarith
    apply lt_of_le_of_lt _ hn
    apply add_le_add le_rfl
    calc
      _ ≤ (2*(n : ℝ)+1)*(‖m₀‖+2*δ)^(2*n) := by
        gcongr
      _ ≤ radialExteriorCutoffRate n m₀ δ := by
        unfold radialExteriorCutoffRate
        have hpos : 0 ≤ (2*(n : ℝ)+1)*(‖m₀‖+2*δ)^(2*n) := by positivity
        nlinarith
  · filter_upwards [hactual] with n hn t ht
    exact ⟨(hn t ((le_max_left T _).trans ht)).1,
      (hn t ((le_max_left T _).trans ht)).2.1.prodMk
        (hn t ((le_max_left T _).trans ht)).2.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorOutgoingContinuation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continue the H-convergent nonlinear family without losing its outgoing class. -/

open Set Filter
namespace DefocusingNLS

theorem exists_radialExterior_outgoing_extended (ν m : ℕ → ℂ) (q m₀ : ℂ)
    (hq : -1 < q.re) (hν : Tendsto ν atTop (nhds (-2*q)))
    (hm : Tendsto m atTop (nhds m₀)) (δ ρ l : ℝ)
    (hδ : 0 < δ) (hδm : δ < ‖m₀‖) (hsmall : ‖m₀‖+2*δ < 1) (hρ : ρ < 1)
    (hupper : ∀ t, l ≤ t → ‖(radialFreeSlowJet q m₀ t).1‖+2*δ ≤ ρ)
    (hlower : ∀ t, l ≤ t → δ < ‖(radialFreeSlowJet q m₀ t).1‖) :
    ∃ Z : ℕ → ℝ → ℂ × ℂ,
      TendstoUniformlyOn Z (radialFreeSlowJet q m₀) atTop (Ici l) ∧
      (∀ n, Continuous (Z n)) ∧
      (∀ᶠ n in atTop, HasRadialOutgoingExpansion (ν n) n (m n) (Z n)) ∧
      ∀ᶠ n in atTop, ∀ t, l ≤ t → (Z n t).1 ≠ 0 ∧
        HasDerivAt (Z n) (radialExteriorODEField (ν n) n t (Z n t)) t := by
  obtain ⟨S,_,Y,hYconv,hYc,hYout,hY⟩ :=
    exists_radialExterior_outgoing_H_limit ν m q m₀ hq hν hm δ hδ hδm hsmall
  let U := max S l
  have hSU : S ≤ U := le_max_left _ _
  have hlU : l ≤ U := le_max_right _ _
  have hgc : Continuous (radialFreeSlowJet q m₀) :=
    (show Differentiable ℝ (radialFreeSlowJet q m₀) from
      fun t => (radialFreeSlowJet_hasDerivAt q m₀ hq t).differentiableAt).continuous
  obtain ⟨X,hX,hXconv,hXactual⟩ := exists_radialExterior_finite_limit ν (-2*q) hν
    (radialFreeSlowJet q m₀) hgc δ ρ U (U-l) hδ (sub_nonneg.mpr hlU) hρ
    (fun t ht => hupper t (by linarith [ht.1]))
    (fun t ht => hlower t (by linarith [ht.1]))
    (fun t _ => radialFreeSlowJet_hasDerivAt q m₀ hq t)
    (fun n => Y n U) (hYconv.tendsto_at hSU)
  let Z : ℕ → ℝ → ℂ × ℂ := fun n => radialExteriorSplice U (X n) (Y n)
  have hXconv' : TendstoUniformlyOn X (radialFreeSlowJet q m₀) atTop (Icc l U) := by
    simpa only [sub_sub_cancel] using hXconv
  refine ⟨Z,radialExteriorSplice_uniform_limit l U X Y _ hXconv'
    (hYconv.mono (fun t ht => hSU.trans ht)),?_,?_,?_⟩
  · intro n
    exact radialExteriorSplice_continuous U (X n) (Y n) (hX n).1 (hYc n) (hX n).2
  · filter_upwards [hYout] with n hn
    apply hn.congr
    filter_upwards [eventually_gt_atTop U] with t ht
    simp only [Z,radialExteriorSplice,not_le.mpr ht,ite_false, if_false]
  · filter_upwards [hY,hXactual] with n hnY hnX t ht
    have hnn : (Z n t).1 ≠ 0 := by
      by_cases h : t ≤ U
      · simpa only [Z,radialExteriorSplice,ite_eq_left h] using
          (hnX t ⟨by linarith,h⟩).1
      · simpa only [Z,radialExteriorSplice,ite_eq_right h] using
          (hnY t (hSU.trans (not_le.mp h).le)).1
    refine ⟨hnn,?_⟩
    apply radialExteriorSplice_hasDerivAt U t (X n) (Y n) (radialExteriorODEField (ν n) n)
    · intro h
      exact (hnX t ⟨by linarith,h⟩).2
    · intro h
      exact (hnY t (hSU.trans h)).2
    · exact (hX n).2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialParameterSubsequence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Extend convergent parameter subsequences to all integer nonlinearity powers. -/

open Filter
namespace DefocusingNLS

theorem radialParameterExtension_apply (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ℂ) (w : ℂ) (i : ℕ) : radialParameterExtension s z w (s i)=z i := by
  classical
  rw [radialParameterExtension,dite_eq_left (show ∃ k, s k=s i from ⟨i,rfl⟩)]
  congr 1
  exact hs.injective (Classical.choose_spec (show ∃ k, s k=s i from ⟨i,rfl⟩))

theorem radialParameterExtension_tendsto (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ℂ) (w : ℂ) (hz : Tendsto z atTop (nhds w)) :
    Tendsto (radialParameterExtension s z w) atTop (nhds w) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hz ε hε
  refine ⟨s K,?_⟩
  intro n hn
  by_cases he : ∃ i, s i=n
  · rw [radialParameterExtension,dite_eq_left he]
    have hi : K ≤ Classical.choose he := hs.le_iff_le.mp (by
      rw [Classical.choose_spec he]
      exact hn)
    exact hK _ hi
  · simpa only [radialParameterExtension,dite_eq_right he,dist_self] using hε

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorCanonicalLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual H convergence for the uniquely selected outgoing exterior solution. -/

open Set Filter
namespace DefocusingNLS

theorem radialExteriorCanonical_H_limit (ν m : ℕ → ℂ) (q m₀ : ℂ)
    (hq : -1 < q.re) (hν : Tendsto ν atTop (nhds (-2*q)))
    (hm : Tendsto m atTop (nhds m₀)) (δ ρ l : ℝ)
    (hδ : 0 < δ) (hδm : δ < ‖m₀‖) (hsmall : ‖m₀‖+2*δ < 1) (hρ : ρ < 1)
    (hupper : ∀ t, l ≤ t → ‖(radialFreeSlowJet q m₀ t).1‖+2*δ ≤ ρ)
    (hlower : ∀ t, l ≤ t → δ < ‖(radialFreeSlowJet q m₀ t).1‖) :
    (∀ᶠ n in atTop, HasRadialExterior (ν n) n (m n) l) ∧
      TendstoUniformlyOn (fun n => radialExteriorCanonical (ν n) n (m n) l)
        (radialFreeSlowJet q m₀) atTop (Ici l) := by
  obtain ⟨Z,hconv,hc,he,hd⟩ := exists_radialExterior_outgoing_extended ν m q m₀
    hq hν hm δ ρ l hδ hδm hsmall hρ hupper hlower
  have hcanon : ∀ᶠ n in atTop, ∀ t, l ≤ t →
      radialExteriorCanonical (ν n) n (m n) l t=Z n t := by
    filter_upwards [he,hd] with n hen hdn t ht
    exact radialExteriorCanonical_eq (Z n) (hc n) hen hdn t ht
  refine ⟨?_,?_⟩
  · filter_upwards [he,hd] with n hen hdn
    exact ⟨Z n,hc n,hen,hdn⟩
  · rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
    intro ε hε
    filter_upwards [hconv ε hε,hcanon] with n hn hcn t ht
    rw [hcn t ht]
    exact hn t ht

theorem radialExteriorCanonical_H_limit_subsequence
    (s : ℕ → ℕ) (hs : StrictMono s) (ν m : ℕ → ℂ) (q m₀ : ℂ)
    (hq : -1 < q.re) (hν : Tendsto ν atTop (nhds (-2*q)))
    (hm : Tendsto m atTop (nhds m₀)) (δ ρ l : ℝ)
    (hδ : 0 < δ) (hδm : δ < ‖m₀‖) (hsmall : ‖m₀‖+2*δ < 1) (hρ : ρ < 1)
    (hupper : ∀ t, l ≤ t → ‖(radialFreeSlowJet q m₀ t).1‖+2*δ ≤ ρ)
    (hlower : ∀ t, l ≤ t → δ < ‖(radialFreeSlowJet q m₀ t).1‖) :
    (∀ᶠ i in atTop, HasRadialExterior (ν i) (s i) (m i) l) ∧
      TendstoUniformlyOn (fun i => radialExteriorCanonical (ν i) (s i) (m i) l)
        (radialFreeSlowJet q m₀) atTop (Ici l) := by
  obtain ⟨he,hconv⟩ := radialExteriorCanonical_H_limit
    (radialParameterExtension s ν (-2*q)) (radialParameterExtension s m m₀) q m₀ hq
    (radialParameterExtension_tendsto s hs ν (-2*q) hν)
    (radialParameterExtension_tendsto s hs m m₀ hm) δ ρ l hδ hδm hsmall hρ hupper hlower
  refine ⟨?_,?_⟩
  · simpa only [radialParameterExtension_apply s hs] using hs.tendsto_atTop.eventually he
  · rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
    intro ε hε
    simpa only [radialParameterExtension_apply s hs] using
      hs.tendsto_atTop.eventually (hconv ε hε)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeParameterContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Parameter continuity of the actual free outgoing jet at a fixed matching point. -/

open Filter
namespace DefocusingNLS

theorem continuousAt_normalizedSlowSolution_parameter (q : ℂ) (n : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    ContinuousAt (fun z => normalizedSlowSolution z n x) q := by
  exact ((hasDerivAt_id q).const_cpow (c := x) (Or.inl hx0)).continuousAt.mul
    (differentiableAt_regularizedSlowSolution_parameter_closed q n x hq hx hx0).continuousAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeRiccati
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The logarithmic derivative of the actual free exterior and its real Riccati system. -/

namespace DefocusingNLS

theorem radial_riccati_components (P : ℝ → ℂ) (b r : ℝ) (hr : r ≠ 0)
    (hP : HasDerivAt P (-(P r)^2-radialFreeCoefficient r*P r-(b : ℂ)) r) :
    HasDerivAt (fun t => (P t).re)
      (-(P r).re^2-11/r*(P r).re+((P r).im+r/4)^2-r^2/16-b) r ∧
    HasDerivAt (fun t => (P t).im+t/4)
      (-(2*(P r).re+11/r)*((P r).im+r/4)+3) r := by
  constructor
  · apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hP).congr_deriv
    dsimp only [Complex.reCLM_apply,radialFreeCoefficient]
    simp only [Complex.sub_re,Complex.neg_re,pow_two,Complex.mul_re,
      Complex.add_re,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,zero_add,
      add_zero,sub_zero]
    ring
  · apply ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hP).add
      ((hasDerivAt_id r).div_const 4)).congr_deriv
    dsimp only [Complex.imCLM_apply,radialFreeCoefficient]
    simp only [Complex.sub_im,Complex.neg_im,pow_two,Complex.mul_re,
      Complex.add_re,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,zero_add,
      add_zero,sub_zero]
    field_simp [hr]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeModulus
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Modulus monotonicity and the exact normalization factor for the outgoing free H solution. -/

open Set
namespace DefocusingNLS

theorem radialFreeSlow_cpow_norm (b t : ℝ) :
    ‖(radialFreeSlowArgument t)^(-Complex.I*(b : ℂ))‖ =
      1/Real.exp (b*Real.pi/2) := by
  rw [Complex.norm_cpow_of_ne_zero (radialFreeSlowArgument_ne_zero t)]
  have ha : (radialFreeSlowArgument t).arg = -(Real.pi/2) := by
    exact (Complex.arg_mul_real (div_pos (Real.exp_pos _) (by norm_num))
      (-Complex.I)).trans Complex.arg_neg_I
  rw [ha]
  simp only [neg_mul,Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    mul_zero,one_mul,zero_add,sub_zero,neg_zero,Real.rpow_zero]
  congr 2
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeAnnulus
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A genuine subunit annulus for the boundary-normalized free exterior. -/

open Set Filter
namespace DefocusingNLS

theorem radialFreeSlowValue_tendsto (q m : ℂ) (hq : -1 < q.re) :
    Tendsto (radialFreeSlowValue q m) atTop (nhds m) := by
  obtain ⟨C,_hC,hbound⟩ := radialFreeSlowValue_remainder q m hq 0
  have he : Tendsto (fun t : ℝ => C*Real.exp (-2*t)) atTop (nhds 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show (0 : ℝ)<2 by norm_num))).const_mul C
    simpa only [mul_zero,neg_mul,Function.comp_def,id_eq] using hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ he
  filter_upwards [eventually_ge_atTop (Real.log 4/2)] with t ht
  simpa only [radialFreeExpansion,radialExteriorPolynomialFunction,Polynomial.eval_C,
    Nat.reduceAdd,Nat.cast_one,mul_one] using hbound t ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreePhysicalNormalization
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Boundary normalization for the physical profile, including its radial phase. -/

open Set Filter
namespace DefocusingNLS

theorem radialFreeSlowValue_mul (q c m : ℂ) (t : ℝ) :
    radialFreeSlowValue q (c*m) t=c*radialFreeSlowValue q m t := by
  unfold radialFreeSlowValue
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreePropagation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Short-interval propagation and restart for arbitrary data in the free radial system. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_free_state_bound (b l u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hl : (3 : ℝ) ≤ l)
    (hu : u ≤ (10/3 : ℝ)) (hlu : l ≤ u) (hwidth : u-l ≤ (1/1000 : ℝ))
    (X : ℝ → ℂ × ℂ) (hX : Continuous X) (x₀ : ℂ × ℂ)
    (he : ∀ r ∈ Icc l u, X r=x₀+∫ t in l..r, radialFreeField b t (X t)) :
    ∀ r ∈ Icc l u, ‖X r‖ ≤ 2*‖x₀‖ := by
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu) hX.norm.continuousOn
  let M := ‖X m‖
  have hM : 0 ≤ M := norm_nonneg _
  have hi : ‖∫ t in l..m, radialFreeField b t (X t)‖ ≤ 7*M*(m-l) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
      have htI : t ∈ Icc l m := ⟨(uIoc_of_le hm.1 ▸ ht).1.le,(uIoc_of_le hm.1 ▸ ht).2⟩
      have htU : t ∈ Icc l u := ⟨htI.1,htI.2.trans hm.2⟩
      exact (radialFreeField_norm b t hb ⟨hl.trans htU.1,htU.2.trans hu⟩ (X t)).trans
        (mul_le_mul_of_nonneg_left (hmax htU) (by norm_num)))
    simpa only [abs_of_nonneg (sub_nonneg.mpr hm.1),M] using hh
  have hineq : M ≤ ‖x₀‖+7*M*(m-l) := calc
    M = ‖x₀+∫ t in l..m, radialFreeField b t (X t)‖ := congrArg norm (he m hm)
    _ ≤ ‖x₀‖+‖∫ t in l..m, radialFreeField b t (X t)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl hi
  have hlen : m-l ≤ (1/1000 : ℝ) := by linarith [hm.2]
  have hprod := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 7*M by positivity)
  have hbound : M ≤ 2*‖x₀‖ := by nlinarith [norm_nonneg x₀]
  intro r hr
  exact (hmax hr).trans hbound

theorem radial_free_state_restart (b l u m : ℝ) (hl : 0 < l) (hm : m ∈ Icc l u)
    (X : ℝ → ℂ × ℂ) (hX : Continuous X) (x₀ : ℂ × ℂ)
    (he : ∀ r ∈ Icc l u, X r=x₀+∫ t in l..r, radialFreeField b t (X t)) :
    ∀ r ∈ Icc m u, X r=X m+∫ t in m..r, radialFreeField b t (X t) := by
  have hi (a c : ℝ) (ha : a ∈ Icc l u) (hc : c ∈ Icc l u) (hac : a ≤ c) :
      IntervalIntegrable (fun t => radialFreeField b t (X t)) volume a c :=
    ContinuousOn.intervalIntegrable_of_Icc hac
      ((radialFreeField_continuousOn_curve b l u hl X hX).mono
        (fun t ht => ⟨ha.1.trans ht.1,ht.2.trans hc.2⟩))
  intro r hr
  have hrl : r ∈ Icc l u := ⟨hm.1.trans hr.1,hr.2⟩
  rw [he r hrl,he m hm,add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hi l m ⟨le_rfl,hm.1.trans hm.2⟩ hm hm.1)
      (hi m r hm hrl hr.1)]

theorem radial_free_components_state (b l u : ℝ) (hl : 0 < l)
    (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) (f₀ g₀ : ℂ)
    (heF : ∀ r ∈ Icc l u, F r=f₀+∫ t in l..r, G t)
    (heG : ∀ r ∈ Icc l u, G r=g₀+∫ t in l..r,
      -radialFreeCoefficient t*G t-(b : ℂ)*F t) :
    ∀ r ∈ Icc l u, (F r,G r)=(f₀,g₀)+∫ t in l..r,
      radialFreeField b t (F t,G t) := by
  intro r hr
  have hi : IntervalIntegrable (fun t => radialFreeField b t (F t,G t)) volume l r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.1
      ((radialFreeField_continuousOn_curve b l u hl (fun t => (F t,G t))
        (hF.prodMk hG)).mono (fun t ht => ⟨ht.1,ht.2.trans hr.2⟩))
  apply Prod.ext
  · have hp := (ContinuousLinearMap.fst ℂ ℂ ℂ).intervalIntegral_comp_comm hi
    change (∫ t in l..r, G t)=(∫ t in l..r, radialFreeField b t (F t,G t)).1 at hp
    change F r=f₀+(∫ t in l..r, radialFreeField b t (F t,G t)).1
    rw [← hp]
    exact heF r hr
  · have hp := (ContinuousLinearMap.snd ℂ ℂ ℂ).intervalIntegral_comp_comm hi
    change (∫ t in l..r, -radialFreeCoefficient t*G t-(b : ℂ)*F t)=
      (∫ t in l..r, radialFreeField b t (F t,G t)).2 at hp
    change G r=g₀+(∫ t in l..r, radialFreeField b t (F t,G t)).2
    rw [← hp]
    exact heG r hr

theorem radial_free_state_components (b l u : ℝ) (hl : 0 < l)
    (X : ℝ → ℂ × ℂ) (hX : Continuous X) (x₀ : ℂ × ℂ)
    (he : ∀ r ∈ Icc l u, X r=x₀+∫ t in l..r, radialFreeField b t (X t)) :
    (∀ r ∈ Icc l u, (X r).1=x₀.1+∫ t in l..r, (X t).2) ∧
    (∀ r ∈ Icc l u, (X r).2=x₀.2+∫ t in l..r,
      -radialFreeCoefficient t*(X t).2-(b : ℂ)*(X t).1) := by
  have hi (r : ℝ) (hr : r ∈ Icc l u) :
      IntervalIntegrable (fun t => radialFreeField b t (X t)) volume l r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.1
      ((radialFreeField_continuousOn_curve b l u hl X hX).mono
        (fun t ht => ⟨ht.1,ht.2.trans hr.2⟩))
  constructor
  · intro r hr
    have hp := (ContinuousLinearMap.fst ℂ ℂ ℂ).intervalIntegral_comp_comm (hi r hr)
    have hx := congrArg Prod.fst (he r hr)
    change (∫ t in l..r, (X t).2)=(∫ t in l..r, radialFreeField b t (X t)).1 at hp
    change (X r).1=x₀.1+(∫ t in l..r, radialFreeField b t (X t)).1 at hx
    rwa [← hp] at hx
  · intro r hr
    have hp := (ContinuousLinearMap.snd ℂ ℂ ℂ).intervalIntegral_comp_comm (hi r hr)
    have hx := congrArg Prod.snd (he r hr)
    change (∫ t in l..r, -radialFreeCoefficient t*(X t).2-(b : ℂ)*(X t).1)=
      (∫ t in l..r, radialFreeField b t (X t)).2 at hp
    change (X r).2=x₀.2+(∫ t in l..r, radialFreeField b t (X t)).2 at hx
    rwa [← hp] at hx

theorem radial_free_state_sub (b l u : ℝ) (hl : 0 < l)
    (X Y : ℝ → ℂ × ℂ) (hX : Continuous X) (hY : Continuous Y) (x₀ y₀ : ℂ × ℂ)
    (heX : ∀ r ∈ Icc l u, X r=x₀+∫ t in l..r, radialFreeField b t (X t))
    (heY : ∀ r ∈ Icc l u, Y r=y₀+∫ t in l..r, radialFreeField b t (Y t)) :
    ∀ r ∈ Icc l u, X r-Y r=(x₀-y₀)+∫ t in l..r, radialFreeField b t (X t-Y t) := by
  have hi (Z : ℝ → ℂ × ℂ) (hZ : Continuous Z) (r : ℝ) (hr : r ∈ Icc l u) :
      IntervalIntegrable (fun t => radialFreeField b t (Z t)) volume l r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.1
      ((radialFreeField_continuousOn_curve b l u hl Z hZ).mono
        (fun t ht => ⟨ht.1,ht.2.trans hr.2⟩))
  intro r hr
  simp_rw [radialFreeField_sub]
  rw [intervalIntegral.integral_sub (hi X hX r hr) (hi Y hY r hr),heX r hr,heY r hr]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeParameterBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform dependence of the short free system on its coefficient and initial data. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radialFreeField_parameter_norm (b c r : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (hr : r ∈ Icc (3 : ℝ) (10/3)) (x y : ℂ × ℂ) :
    ‖radialFreeField b r x-radialFreeField c r y‖ ≤ 7*‖x-y‖+|b-c| *‖y‖ := by
  have he : radialFreeField b r x-radialFreeField c r y=
      radialFreeField b r (x-y)+(0,-((b-c : ℝ) : ℂ)*y.1) := by
    apply Prod.ext
    · dsimp [radialFreeField] <;> ring
    · dsimp [radialFreeField]; push_cast <;> ring
  have hn : ‖((0 : ℂ),-((b-c : ℝ) : ℂ)*y.1)‖ ≤ |b-c| *‖y‖ := by
    rw [Prod.norm_mk,norm_zero,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      max_eq_right (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_fst_le y) (abs_nonneg _)
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (radialFreeField_norm b r hb hr (x-y)) hn)

theorem radial_free_state_parameter_bound (b c l u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hl : (3 : ℝ) ≤ l)
    (hu : u ≤ (10/3 : ℝ)) (hlu : l ≤ u) (hwidth : u-l ≤ (1/1000 : ℝ))
    (X Y : ℝ → ℂ × ℂ) (hX : Continuous X) (hY : Continuous Y) (x₀ y₀ : ℂ × ℂ)
    (heX : ∀ r ∈ Icc l u, X r=x₀+∫ t in l..r, radialFreeField b t (X t))
    (heY : ∀ r ∈ Icc l u, Y r=y₀+∫ t in l..r, radialFreeField c t (Y t))
    (hYB : ∀ r ∈ Icc l u, ‖Y r‖ ≤ 2) :
    ∀ r ∈ Icc l u, ‖X r-Y r‖ ≤ 2*‖x₀-y₀‖+|b-c| := by
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu)
    (hX.sub hY).norm.continuousOn
  let M := ‖X m-Y m‖
  have hM : 0 ≤ M := norm_nonneg _
  have hi (d : ℝ) (Z : ℝ → ℂ × ℂ) (hZ : Continuous Z) :
      IntervalIntegrable (fun t => radialFreeField d t (Z t)) volume l m :=
    ContinuousOn.intervalIntegrable_of_Icc hm.1
      ((radialFreeField_continuousOn_curve d l u (by linarith) Z hZ).mono
        (fun t ht => ⟨ht.1,ht.2.trans hm.2⟩))
  have he : X m-Y m=(x₀-y₀)+∫ t in l..m,
      radialFreeField b t (X t)-radialFreeField c t (Y t) := by
    rw [intervalIntegral.integral_sub (hi b X hX) (hi c Y hY),heX m hm,heY m hm]
    abel
  have hint : ‖∫ t in l..m, radialFreeField b t (X t)-radialFreeField c t (Y t)‖ ≤
      (7*M+2*|b-c|)*(m-l) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := m)
      (C := 7*M+2*|b-c|)
      (f := fun t => radialFreeField b t (X t)-radialFreeField c t (Y t)) (fun t ht => by
      have htI : t ∈ Icc l m := ⟨(uIoc_of_le hm.1 ▸ ht).1.le,(uIoc_of_le hm.1 ▸ ht).2⟩
      have htU : t ∈ Icc l u := ⟨htI.1,htI.2.trans hm.2⟩
      have hn := radialFreeField_parameter_norm b c t hb ⟨hl.trans htU.1,htU.2.trans hu⟩ (X t) (Y t)
      have hD : ‖X t-Y t‖ ≤ M := hmax htU
      have hYt := hYB t htU
      nlinarith [mul_le_mul_of_nonneg_left hYt (abs_nonneg (b-c))])
    simpa only [abs_of_nonneg (sub_nonneg.mpr hm.1)] using hh
  have hineq : M ≤ ‖x₀-y₀‖+(7*M+2*|b-c|)*(m-l) := calc
    M = ‖(x₀-y₀)+∫ t in l..m, radialFreeField b t (X t)-radialFreeField c t (Y t)‖ := congrArg norm he
    _ ≤ ‖x₀-y₀‖+‖∫ t in l..m, radialFreeField b t (X t)-radialFreeField c t (Y t)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl hint
  have hlen : m-l ≤ (1/1000 : ℝ) := by linarith [hm.2]
  have hp := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 7*M+2*|b-c| by positivity)
  have hbound : M ≤ 2*‖x₀-y₀‖+|b-c| := by nlinarith [norm_nonneg (x₀-y₀),abs_nonneg (b-c)]
  intro r hr
  exact (hmax hr).trans hbound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeParameterStart
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Lipschitz dependence of the actual endpoint jet on the starting radius and coefficient. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_free_endpoint_difference_of_le (b c l₁ l₂ u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hl : (3 : ℝ) ≤ l₁)
    (hu : u ≤ (10/3 : ℝ)) (h₁₂ : l₁ ≤ l₂) (h₂u : l₂ ≤ u)
    (hwidth : u-l₁ ≤ (1/1000 : ℝ))
    (F₁ G₁ F₂ G₂ : ℝ → ℂ)
    (hF₁ : Continuous F₁) (hG₁ : Continuous G₁)
    (hF₂ : Continuous F₂) (hG₂ : Continuous G₂)
    (heF₁ : ∀ r ∈ Icc l₁ u, F₁ r=1+∫ t in l₁..r, G₁ t)
    (heG₁ : ∀ r ∈ Icc l₁ u, G₁ r=∫ t in l₁..r,
      -radialFreeCoefficient t*G₁ t-(b : ℂ)*F₁ t)
    (heF₂ : ∀ r ∈ Icc l₂ u, F₂ r=1+∫ t in l₂..r, G₂ t)
    (heG₂ : ∀ r ∈ Icc l₂ u, G₂ r=∫ t in l₂..r,
      -radialFreeCoefficient t*G₂ t-(c : ℂ)*F₂ t)
    (hB₁ : ∀ r ∈ Icc l₁ u, ‖F₁ r‖ ≤ 2 ∧ ‖G₁ r‖ ≤ 2)
    (hB₂ : ∀ r ∈ Icc l₂ u, ‖F₂ r‖ ≤ 2 ∧ ‖G₂ r‖ ≤ 2) :
    ‖(F₁ u,G₁ u)-(F₂ u,G₂ u)‖ ≤ (l₂-l₁)+|b-c| := by
  have h₁u := h₁₂.trans h₂u
  have hl₂ := hl.trans h₁₂
  have hw₂ : u-l₂ ≤ (1/1000 : ℝ) := by linarith
  have hstate₁ := radial_free_components_state b l₁ u (by linarith) F₁ G₁ hF₁ hG₁ 1 0
    heF₁ (by simpa only [zero_add] using heG₁)
  have hstate₂ := radial_free_components_state c l₂ u (by linarith) F₂ G₂ hF₂ hG₂ 1 0
    heF₂ (by simpa only [zero_add] using heG₂)
  have hre := radial_free_state_restart b l₁ u l₂ (by linarith) ⟨h₁₂,h₂u⟩
    (fun t => (F₁ t,G₁ t)) (hF₁.prodMk hG₁) (1,0) hstate₁
  have hd := radial_free_state_parameter_bound b c l₂ u hb hl₂ hu h₂u hw₂
    (fun t => (F₁ t,G₁ t)) (fun t => (F₂ t,G₂ t))
    (hF₁.prodMk hG₁) (hF₂.prodMk hG₂) (F₁ l₂,G₁ l₂) (1,0) hre hstate₂
    (fun r hr => by rw [Prod.norm_mk]; exact max_le (hB₂ r hr).1 (hB₂ r hr).2)
    u ⟨h₂u,le_rfl⟩
  have hs := radial_free_short_bounds b l₁ u hb hl hu h₁u hwidth F₁ G₁ heF₁ heG₁ hB₁ l₂ ⟨h₁₂,h₂u⟩
  have hδ : 0 ≤ l₂-l₁ := sub_nonneg.mpr h₁₂
  have hδu : l₂-l₁ ≤ (1/1000 : ℝ) := by linarith
  have hN : ‖(F₁ l₂,G₁ l₂)-(1,0)‖ ≤ (35/100 : ℝ)*(l₂-l₁) := by
    change max ‖F₁ l₂-1‖ ‖G₁ l₂-0‖ ≤ _
    rw [sub_zero]
    apply max_le _ hs.1
    have hsq := mul_le_mul_of_nonneg_left hδu hδ
    nlinarith [hs.2]
  linarith

theorem radial_free_endpoint_difference (b c l₁ l₂ u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hc : c ∈ Icc (334/1000 : ℝ) (335/1000))
    (hl₁ : (3 : ℝ) ≤ l₁) (hl₂ : (3 : ℝ) ≤ l₂) (hu : u ≤ (10/3 : ℝ))
    (h₁u : l₁ ≤ u) (h₂u : l₂ ≤ u)
    (hw₁ : u-l₁ ≤ (1/1000 : ℝ)) (hw₂ : u-l₂ ≤ (1/1000 : ℝ))
    (F₁ G₁ F₂ G₂ : ℝ → ℂ)
    (hF₁ : Continuous F₁) (hG₁ : Continuous G₁)
    (hF₂ : Continuous F₂) (hG₂ : Continuous G₂)
    (heF₁ : ∀ r ∈ Icc l₁ u, F₁ r=1+∫ t in l₁..r, G₁ t)
    (heG₁ : ∀ r ∈ Icc l₁ u, G₁ r=∫ t in l₁..r,
      -radialFreeCoefficient t*G₁ t-(b : ℂ)*F₁ t)
    (heF₂ : ∀ r ∈ Icc l₂ u, F₂ r=1+∫ t in l₂..r, G₂ t)
    (heG₂ : ∀ r ∈ Icc l₂ u, G₂ r=∫ t in l₂..r,
      -radialFreeCoefficient t*G₂ t-(c : ℂ)*F₂ t)
    (hB₁ : ∀ r ∈ Icc l₁ u, ‖F₁ r‖ ≤ 2 ∧ ‖G₁ r‖ ≤ 2)
    (hB₂ : ∀ r ∈ Icc l₂ u, ‖F₂ r‖ ≤ 2 ∧ ‖G₂ r‖ ≤ 2) :
    ‖(F₁ u,G₁ u)-(F₂ u,G₂ u)‖ ≤ |l₁-l₂|+|b-c| := by
  rcases le_total l₁ l₂ with hle | hle
  · have hh := radial_free_endpoint_difference_of_le b c l₁ l₂ u hb hl₁ hu hle h₂u hw₁
      F₁ G₁ F₂ G₂ hF₁ hG₁ hF₂ hG₂ heF₁ heG₁ heF₂ heG₂ hB₁ hB₂
    simpa only [abs_sub_comm l₁ l₂,abs_of_nonneg (sub_nonneg.mpr hle)] using hh
  · have hh := radial_free_endpoint_difference_of_le c b l₂ l₁ u hc hl₂ hu hle h₁u hw₂
      F₂ G₂ F₁ G₁ hF₂ hG₂ hF₁ hG₁ heF₂ heG₂ heF₁ heG₁ hB₂ hB₁
    simpa only [norm_sub_rev (F₂ u,G₂ u),abs_sub_comm c b,
      abs_of_nonneg (sub_nonneg.mpr hle)] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialBoundaryContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Sequential continuity of the free boundary value and modulus, with varying start radius. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem radial_free_boundary_tendsto (u b l : ℝ) (bn ln : ℕ → ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (hbn : ∀ n, bn n ∈ Icc (334/1000 : ℝ) (335/1000))
    (hl : (3 : ℝ) ≤ l) (hln : ∀ n, (3 : ℝ) ≤ ln n) (hu : u ≤ (10/3 : ℝ))
    (hlu : l ≤ u) (hlnu : ∀ n, ln n ≤ u)
    (hw : u-l ≤ (1/1000 : ℝ)) (hwn : ∀ n, u-ln n ≤ (1/1000 : ℝ))
    (hbT : Tendsto bn atTop (𝓝 b)) (hlT : Tendsto ln atTop (𝓝 l))
    (F G : ℝ → ℂ) (Fn Gn : ℕ → ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G) (hFn : ∀ n, Continuous (Fn n))
    (hGn : ∀ n, Continuous (Gn n))
    (hFI : ∀ r ∈ Icc l u, F r=1+∫ t in l..r, G t)
    (hGI : ∀ r ∈ Icc l u, G r=∫ t in l..r,
      -radialFreeCoefficient t*G t-(b : ℂ)*F t)
    (hFIn : ∀ n r, r ∈ Icc (ln n) u → Fn n r=1+∫ t in (ln n)..r, Gn n t)
    (hGIn : ∀ n r, r ∈ Icc (ln n) u → Gn n r=∫ t in (ln n)..r,
      -radialFreeCoefficient t*Gn n t-(bn n : ℂ)*Fn n t)
    (hB : ∀ r ∈ Icc l u, ‖F r‖ ≤ 2 ∧ ‖G r‖ ≤ 2)
    (hBn : ∀ n r, r ∈ Icc (ln n) u → ‖Fn n r‖ ≤ 2 ∧ ‖Gn n r‖ ≤ 2) :
    Tendsto (fun n => (Fn n u,Gn n u)) atTop (𝓝 (F u,G u)) ∧
      Tendsto (fun n => ‖Fn n u‖) atTop (𝓝 ‖F u‖) := by
  have hs : Tendsto (fun n => |ln n-l|+|bn n-b|) atTop (𝓝 0) := by
    convert (hlT.sub_const l).abs.add (hbT.sub_const b).abs using 1 <;> first | (with_reducible_and_instances rfl) | (simp)
  have hnorm : Tendsto (fun n => ‖(Fn n u,Gn n u)-(F u,G u)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg _) _ hs
    intro n
    exact radial_free_endpoint_difference (bn n) b (ln n) l u (hbn n) hb (hln n) hl hu
      (hlnu n) hlu (hwn n) hw (Fn n) (Gn n) F G (hFn n) (hGn n) hF hG
      (hFIn n) (hGIn n) hFI hGI (hBn n) hB
  have hT : Tendsto (fun n => (Fn n u,Gn n u)) atTop (𝓝 (F u,G u)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have hTF : Tendsto (fun n => Fn n u) atTop (𝓝 (F u)) :=
    (continuous_fst.tendsto (F u,G u)).comp hT
  exact ⟨hT,hTF.norm⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeShootingData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A continuous boundary jet of the actual free inner IVP on the certified disk. -/

open Set Filter
namespace DefocusingNLS

theorem continuous_radialFreeInner_boundary :
    Continuous (fun w => radialFreeInnerJet w innerBoundaryRadius) := by
  apply SeqContinuous.continuous
  intro w w₀ hw
  have hb : Continuous radialShootingB := by unfold radialShootingB; fun_prop
  have hR : Continuous radialShootingR := by unfold radialShootingR radialShootingZ; fun_prop
  have hg := radialShooting_geometry w₀
  have hgn := fun i => radialShooting_geometry (w i)
  have hs := radialFreeInnerJet_spec w₀
  have hsn := fun i => radialFreeInnerJet_spec (w i)
  exact (radial_free_boundary_tendsto innerBoundaryRadius (radialShootingB w₀) (radialShootingR w₀)
    (fun i => radialShootingB (w i)) (fun i => radialShootingR (w i))
    hg.1 (fun i => (hgn i).1) hg.2.1 (fun i => (hgn i).2.1) hg.2.2.1
    hg.2.2.2.1 (fun i => (hgn i).2.2.2.1) hg.2.2.2.2.1 (fun i => (hgn i).2.2.2.2.1)
    (hb.continuousAt.tendsto.comp hw) (hR.continuousAt.tendsto.comp hw)
    (fun r => (radialFreeInnerJet w₀ r).1) (fun r => (radialFreeInnerJet w₀ r).2)
    (fun i r => (radialFreeInnerJet (w i) r).1) (fun i r => (radialFreeInnerJet (w i) r).2)
    hs.1.fst hs.1.snd (fun i => (hsn i).1.fst) (fun i => (hsn i).1.snd)
    hs.2.1 hs.2.2.1 (fun i => (hsn i).2.1) (fun i => (hsn i).2.2.1)
    (fun r _ => hs.2.2.2.1 r) (fun i r _ => (hsn i).2.2.2.1 r)).1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorShootingData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compact shooting data for simultaneous complex value and slope matching. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem continuous_profileMatchingParameter : Continuous profileMatchingParameter :=
  (continuous_subtype_val.snd).subtype_mk _

theorem continuous_radialShootingValue : Continuous radialShootingValue := by
  exact (continuous_radialFreeInner_boundary.fst.comp continuous_profileMatchingParameter).add
    (continuous_subtype_val.fst.div_const _)

theorem continuous_radialShootingQ : Continuous radialShootingQ := by
  unfold radialShootingQ radialShootingB
  fun_prop

theorem radialShootingValue_norm (z : ProfileMatchingBall) :
    0 < ‖radialShootingValue z‖ ∧ ‖radialShootingValue z‖ < 1 := by
  have hz : ‖z.val‖ ≤ (radius : ℝ) := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
  have hζ : ‖z.val.1/100‖ ≤ (1/10000000000 : ℝ) := by
    rw [norm_div]
    norm_num
    have hh := (norm_fst_le z.val).trans hz
    norm_num [radius] at hh
    linarith
  have hF := (radialFreeInnerJet_spec (profileMatchingParameter z)).2.2.2.2
  have hu := norm_add_le
    (radialFreeInnerJet (profileMatchingParameter z) innerBoundaryRadius).1 (z.val.1/100)
  have hl := norm_sub_norm_le
    (radialFreeInnerJet (profileMatchingParameter z) innerBoundaryRadius).1
    (radialShootingValue z)
  have he : (radialFreeInnerJet (profileMatchingParameter z) innerBoundaryRadius).1-
      radialShootingValue z= -(z.val.1/100) := by unfold radialShootingValue; abel
  rw [he,norm_neg] at hl
  have hu' : ‖radialShootingValue z‖ ≤
      ‖(radialFreeInnerJet (profileMatchingParameter z) innerBoundaryRadius).1‖+‖z.val.1/100‖ := hu
  constructor <;> linarith [hF.1,hF.2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorShootingFamily
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing boundary family on the full compact matching ball. -/

open Filter
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialShootingExteriorJet (n : ℕ) (z : ProfileMatchingBall) : ℂ × ℂ :=
  radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
    (Real.log innerBoundaryRadius) (Real.log innerBoundaryRadius)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVelocityLocal
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local velocity differentiation, allowing a merely continuous extension outside the ball. -/

namespace DefocusingNLS

theorem radialVelocity_hasDerivAt_local (c d : ℝ) (A : ℝ → ℝ) (hA : Continuous A)
    (r : ℝ) (hr : r ≠ 0) (hAr : A r ≠ 0) (hd : HasDerivAt A d r) :
    HasDerivAt (radialVelocity c A)
      (c-11*radialVelocityRatio c A r-2*radialVelocity c A r*d/A r) r := by
  have hav := hasDerivAt_radialAverage (fun t => (A t)^2) (hA.pow 2) r hr
  have hn := (hasDerivAt_id r).mul (hav.const_mul c)
  have hden := hd.pow 2
  convert! hn.div hden (pow_ne_zero 2 hAr) using 1
  · funext t
    simp only [radialVelocity,radialVelocityRatio,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq]
    ring
  · simp only [radialVelocity,radialVelocityRatio,Pi.mul_apply,Pi.pow_apply,id_eq,
      one_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp [hr,hAr]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhase
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integration of the nonsingular radial phase velocity. -/

open MeasureTheory
namespace DefocusingNLS

theorem continuous_radialVelocity (c : ℝ) (A : ℝ → ℝ) (hA : Continuous A)
    (hAz : ∀ r, A r ≠ 0) : Continuous (radialVelocity c A) := by
  exact continuous_id.mul
    ((continuous_const.mul (continuous_radialAverage (fun r => (A r)^2) (hA.pow 2))).div
      (hA.pow 2) (fun r => pow_ne_zero 2 (hAz r)))

theorem radialPhase_hasDerivAt (c : ℝ) (A : ℝ → ℝ) (hA : Continuous A)
    (hAz : ∀ r, A r ≠ 0) (r : ℝ) :
    HasDerivAt (radialPhase c A) ((radialVelocity c A r-r/2)/2) r := by
  have hc : Continuous (fun t => (radialVelocity c A t-t/2)/2) :=
    ((continuous_radialVelocity c A hA hAz).sub (continuous_id.div_const 2)).div_const 2
  exact (hc.integral_hasStrictDerivAt 0 r).hasDerivAt

theorem radialPhase_differentiable (c : ℝ) (A : ℝ → ℝ) (hA : Continuous A)
    (hAz : ∀ r, A r ≠ 0) : Differentiable ℝ (radialPhase c A) :=
  fun r => (radialPhase_hasDerivAt c A hA hAz r).differentiableAt

theorem radialPhase_deriv_hasDerivAt (c d : ℝ) (A : ℝ → ℝ) (hA : Continuous A)
    (hAz : ∀ r, A r ≠ 0) (r : ℝ) (hr : r ≠ 0) (hdA : HasDerivAt A d r) :
    HasDerivAt (deriv (radialPhase c A))
      ((c-11*radialVelocityRatio c A r-2*radialVelocity c A r*d/A r-1/2)/2) r := by
  have he : deriv (radialPhase c A)=fun t => (radialVelocity c A t-t/2)/2 :=
    funext (fun t => (radialPhase_hasDerivAt c A hA hAz t).deriv)
  rw [he]
  exact ((radialVelocity_hasDerivAt_local c d A hA r hr (hAz r) hdA).sub
    ((hasDerivAt_id r).div_const 2)).div_const 2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialClampedPhase
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A continuous positive extension defines the phase without altering the inner velocity. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radialClampedAmplitude_continuous (R : ℝ) (A : ℝ → ℝ) (hA : Continuous A) :
    Continuous (radialClampedAmplitude R A) := hA.comp (continuous_radialClamp R)

theorem radialClampedAmplitude_eq (R : ℝ) (A : ℝ → ℝ) (r : ℝ) (hr : r ∈ Icc 0 R) :
    radialClampedAmplitude R A r=A r := by
  unfold radialClampedAmplitude
  rw [radialClamp_eq R r hr]

theorem radialClampedAmplitude_hasDerivAt (R : ℝ) (A : ℝ → ℝ) (hA : Differentiable ℝ A)
    (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt (radialClampedAmplitude R A) (deriv A r) r := by
  apply (hA r).hasDerivAt.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
  exact radialClampedAmplitude_eq R A t ⟨ht.1.le,ht.2.le⟩

theorem radialVelocityRatio_clamped_eq (c R : ℝ) (A : ℝ → ℝ) (r : ℝ) (hr : r ∈ Icc 0 R) :
    radialVelocityRatio c (radialClampedAmplitude R A) r=radialVelocityRatio c A r := by
  have hav := radialAverage_congr (fun t => (radialClampedAmplitude R A t)^2)
    (fun t => (A t)^2) r hr.1 (by
      intro t ht
      change (radialClampedAmplitude R A t)^2=(A t)^2
      rw [radialClampedAmplitude_eq R A t ⟨ht.1,ht.2.trans hr.2⟩])
  simp only [radialVelocityRatio,hav,radialClampedAmplitude_eq R A r hr]

theorem radialVelocity_clamped_eq (c R : ℝ) (A : ℝ → ℝ) (r : ℝ) (hr : r ∈ Icc 0 R) :
    radialVelocity c (radialClampedAmplitude R A) r=radialVelocity c A r := by
  simp only [radialVelocity,radialVelocityRatio_clamped_eq c R A r hr]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolarDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Derivatives of the actual complex amplitude-phase reconstruction. -/

namespace DefocusingNLS

theorem radialPolar_hasDerivAt (A φ : ℝ → ℝ) (hA : Differentiable ℝ A)
    (hφ : Differentiable ℝ φ) (r : ℝ) :
    HasDerivAt (radialPolar A φ)
      ((((deriv A r : ℝ) : ℂ)+Complex.I*(A r : ℂ)*((deriv φ r : ℝ) : ℂ))*
        Complex.exp (Complex.I*(φ r : ℂ))) r := by
  convert! ((hA r).hasDerivAt.ofReal_comp).mul (radialPhaseExp_hasDerivAt φ hφ r) using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem radialPolar_second_derivative (A φ : ℝ → ℝ) (hA : Differentiable ℝ A)
    (hφ : Differentiable ℝ φ) (r : ℝ)
    (hDA : DifferentiableAt ℝ (deriv A) r) (hDφ : DifferentiableAt ℝ (deriv φ) r) :
    deriv (deriv (radialPolar A φ)) r=
      ((((deriv (deriv A) r : ℝ) : ℂ)-(A r : ℂ)*((deriv φ r : ℝ) : ℂ)^2)+
        Complex.I*(2*((deriv A r : ℝ) : ℂ)*((deriv φ r : ℝ) : ℂ)+
          (A r : ℂ)*((deriv (deriv φ) r : ℝ) : ℂ)))*Complex.exp (Complex.I*(φ r : ℂ)) := by
  have hd : deriv (radialPolar A φ)=fun t =>
      ((((deriv A t : ℝ) : ℂ)+Complex.I*(A t : ℂ)*((deriv φ t : ℝ) : ℂ))*
        Complex.exp (Complex.I*(φ t : ℂ))) :=
    funext (fun t => (radialPolar_hasDerivAt A φ hA hφ t).deriv)
  have hZ := hDA.hasDerivAt.ofReal_comp.add
    ((((hA r).hasDerivAt.ofReal_comp).const_mul Complex.I).mul hDφ.hasDerivAt.ofReal_comp)
  have he := (hZ.mul (radialPhaseExp_hasDerivAt φ hφ r)).deriv
  rw [hd]
  change deriv (fun t => ((((deriv A t : ℝ) : ℂ)+Complex.I*(A t : ℂ)*((deriv φ t : ℝ) : ℂ))*
    Complex.exp (Complex.I*(φ t : ℂ)))) r= _ at he
  rw [he]
  dsimp only [Pi.add_apply,Pi.mul_apply]
  linear_combination ((A r : ℂ)*((deriv φ r : ℝ) : ℂ)^2*Complex.exp (Complex.I*(φ r : ℂ)))*Complex.I_sq

theorem radialPolar_norm (A φ : ℝ → ℝ) (r : ℝ) : ‖radialPolar A φ r‖=|A r| := by
  unfold radialPolar
  rw [norm_mul,Complex.norm_exp]
  simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolarJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A local first-order polar jet, requiring regularity only at the point in question. -/

namespace DefocusingNLS

theorem radialPolarJet_hasDerivAt (A D v φ : ℝ → ℝ) (r : ℝ)
    (hA : HasDerivAt A (D r) r) (hφ : HasDerivAt φ (v r) r) :
    HasDerivAt (radialPolar A φ) (radialPolarSlope A D v φ r) r := by
  have he := ((hφ.ofReal_comp.const_mul Complex.I).cexp)
  refine (hA.ofReal_comp.mul he).congr_deriv (Eq.symm ?_)
  · dsimp [radialPolarSlope]
    ring

theorem radialPolarJet_free (A D v φ : ℝ → ℝ) (r b d₁ v₁ : ℝ)
    (hA : HasDerivAt A (D r) r) (hD : HasDerivAt D d₁ r)
    (hφ : HasDerivAt φ (v r) r) (hv : HasDerivAt v v₁ r)
    (hRe : d₁+11/r*D r-A r*(v r)^2-r/2*A r*v r+b*A r=0)
    (hIm : 2*D r*v r+A r*v₁+11/r*A r*v r+r/2*D r=0) :
    HasDerivAt (radialPolarSlope A D v φ)
      (-radialFreeCoefficient r*radialPolarSlope A D v φ r-(b : ℂ)*radialPolar A φ r) r := by
  have he := ((hφ.ofReal_comp.const_mul Complex.I).cexp)
  have hZ := hD.ofReal_comp.add ((hA.ofReal_comp.const_mul Complex.I).mul hv.ofReal_comp)
  have hjet := hZ.mul he
  have hReC := congrArg (fun x : ℝ => (x : ℂ)) hRe
  have hImC := congrArg (fun x : ℝ => (x : ℂ)) hIm
  refine hjet.congr_deriv (Eq.symm ?_)
  · dsimp [radialPolar,radialPolarSlope,radialFreeCoefficient]
    push_cast at hReC hImC ⊢
    linear_combination -(Complex.exp (Complex.I*(φ r : ℂ)))*hReC-
      Complex.I*Complex.exp (Complex.I*(φ r : ℂ))*hImC-
      (A r : ℂ)*(v r : ℂ)^2*Complex.exp (Complex.I*(φ r : ℂ))*Complex.I_sq-
      ((r : ℂ)/2)*(A r : ℂ)*(v r : ℂ)*Complex.exp (Complex.I*(φ r : ℂ))*Complex.I_sq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoreComplex
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The real limiting core equations reconstruct the actual complex free equation. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_core_free_complex (R ρ b : ℝ) (hρ0 : 0 < ρ) (hρR : ρ < R)
    (A D : ℝ → ℝ) (hA : Continuous A) (hD : Continuous D)
    (hAP : ∀ r ∈ Icc 0 R, 0 < A r)
    (hcore : EqOn A (fun _ => 1) (Icc 0 ρ)) (hDρ : D ρ=0)
    (hAD : ∀ r ∈ Ioo ρ R, HasDerivAt A (D r) r)
    (hDE : ∀ r ∈ Ioo ρ R, HasDerivAt D
      (-11/r*D r-radialAmplitudePotential 6 b A r*A r) r) :
    ∃ F G : ℝ → ℂ, Continuous F ∧ Continuous G ∧ F ρ=1 ∧ G ρ=0 ∧
      (∀ r ∈ Ioo ρ R, HasDerivAt F (G r) r ∧ HasDerivAt G
        (-radialFreeCoefficient r*G r-(b : ℂ)*F r) r) ∧
      (∀ r ∈ Icc ρ R, ‖F r‖=A r) := by
  let B := radialClampedAmplitude R A
  have hR : 0 ≤ R := by linarith
  have hB : Continuous B := radialClampedAmplitude_continuous R A hA
  have hBP : ∀ r, B r ≠ 0 := fun r => (hAP _ (radialClamp_mem R r hR)).ne'
  let v := fun r => (radialVelocity 6 B r-r/2)/2
  let φ := fun r => radialPhase 6 B r-radialPhase 6 B ρ
  have hv : Continuous v := ((continuous_radialVelocity 6 B hB hBP).sub
    (continuous_id.div_const 2)).div_const 2
  have hφ : Continuous φ := (radialPhase_differentiable 6 B hB hBP).continuous.sub continuous_const
  have hec : Continuous (fun r => Complex.exp (Complex.I*(φ r : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ))
  have hF : Continuous (radialPolar B φ) := (Complex.continuous_ofReal.comp hB).mul hec
  have hG : Continuous (radialPolarSlope B D v φ) :=
    ((Complex.continuous_ofReal.comp hD).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp hB)).mul
        (Complex.continuous_ofReal.comp hv))).mul hec
  have hρI : ρ ∈ Icc 0 R := ⟨hρ0.le,hρR.le⟩
  have hBρ : B ρ=1 := (radialClampedAmplitude_eq R A ρ hρI).trans
    (hcore ⟨hρ0.le,le_rfl⟩)
  have hAv : radialAverage (fun t => (B t)^2) ρ=1/12 := by
    rw [radialAverage_congr _ (fun _ => (1 : ℝ)) ρ hρ0.le (by
      intro t ht
      have hBt : B t=1 := (radialClampedAmplitude_eq R A t ⟨ht.1,ht.2.trans hρR.le⟩).trans
        (hcore ht)
      simp only [hBt,one_pow]),radialAverage_const]
  have hvρ : v ρ=0 := by
    dsimp [v,radialVelocity,radialVelocityRatio]
    rw [hBρ,hAv]
    ring
  refine ⟨radialPolar B φ,radialPolarSlope B D v φ,hF,hG,?_,?_,?_,?_⟩
  · simp [radialPolar,φ,hBρ]
  · simp [radialPolarSlope,hDρ,hvρ]
  · intro r hr
    have hrI : r ∈ Ioo 0 R := ⟨hρ0.trans hr.1,hr.2⟩
    have hrC : r ∈ Icc 0 R := ⟨hrI.1.le,hrI.2.le⟩
    have hrne : r ≠ 0 := hrI.1.ne'
    have hBr : B r=A r := radialClampedAmplitude_eq R A r hrC
    have hAB : HasDerivAt B (D r) r := by
      apply (hAD r hr).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hrI] with t ht
      exact radialClampedAmplitude_eq R A t ⟨ht.1.le,ht.2.le⟩
    have hφr : HasDerivAt φ (v r) r := (radialPhase_hasDerivAt 6 B hB hBP r).sub_const _
    let w := radialVelocity 6 B r
    let w₁ := 6-11*radialVelocityRatio 6 B r-2*w*D r/B r
    let d₁ := -11/r*D r-radialAmplitudePotential 6 b A r*A r
    have hvr : HasDerivAt v ((w₁-1/2)/2) r :=
      ((radialVelocity_hasDerivAt_local 6 (D r) B hB r hrne (hBP r) hAB).sub
        ((hasDerivAt_id r).div_const 2)).div_const 2
    have hw : w₁=6-2*0-11/r*w-2*w*D r/A r := by
      dsimp [w₁,w]
      rw [hBr]
      dsimp [radialVelocity]
      field_simp [hrne]
      ring
    have hV : radialAmplitudePotential 6 b A r=b+r^2/16-w^2/4 := by
      dsimp [w]
      rw [radialVelocity_clamped_eq 6 R A r hrC]
      dsimp [radialAmplitudePotential,radialVelocity]
      ring
    have hRe := radialPolar_real_balance (A r) (D r) d₁ w r b 0 (by
      dsimp [d₁]
      rw [hV]
      ring)
    have hIm := radialPolar_imag_balance (A r) (D r) w w₁ r 0 (hAP r hrC).ne' hrne hw
    refine ⟨radialPolarJet_hasDerivAt B D v φ r hAB hφr,?_⟩
    apply radialPolarJet_free B D v φ r b d₁ ((w₁-1/2)/2) hAB (hDE r hr) hφr hvr
    · simpa only [hBr,v,w,zero_mul] using hRe
    · simpa only [hBr,v,w,zero_mul,add_zero] using hIm
  · intro r hr
    rw [radialPolar_norm]
    change |radialClampedAmplitude R A r|=A r
    rw [radialClampedAmplitude_eq R A r ⟨hρ0.le.trans hr.1,hr.2⟩,
      abs_of_pos (hAP r ⟨hρ0.le.trans hr.1,hr.2⟩)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoreFreeIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The limiting real core yields the free integral initial-value problem with its actual data. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_free_integral_of_derivatives (b l u : ℝ) (hl : 0 < l)
    (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (hF₀ : F l=1) (hG₀ : G l=0)
    (hDE : ∀ r ∈ Ioo l u, HasDerivAt F (G r) r ∧ HasDerivAt G
      (-radialFreeCoefficient r*G r-(b : ℂ)*F r) r) :
    (∀ r ∈ Icc l u, F r=1+∫ t in l..r, G t) ∧
    (∀ r ∈ Icc l u, G r=∫ t in l..r,
      -radialFreeCoefficient t*G t-(b : ℂ)*F t) := by
  have hforcing := (radialFreeField_continuousOn_curve b l u hl
    (fun t => (F t,G t)) (hF.prodMk hG)).snd
  constructor
  · intro r hr
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hF.continuousOn
      (fun t ht => (hDE t ⟨ht.1,ht.2.trans_le hr.2⟩).1) (hG.intervalIntegrable l r)
    rw [hF₀] at he
    linear_combination -he
  · intro r hr
    have hi : IntervalIntegrable (fun t => -radialFreeCoefficient t*G t-(b : ℂ)*F t) volume l r :=
      ContinuousOn.intervalIntegrable_of_Icc hr.1
        (hforcing.mono (fun t ht => ⟨ht.1,ht.2.trans hr.2⟩))
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hG.continuousOn
      (fun t ht => (hDE t ⟨ht.1,ht.2.trans_le hr.2⟩).2) hi
    simpa only [hG₀,sub_zero] using he.symm

theorem radial_core_free_integral (R ρ b : ℝ) (hρ0 : (3 : ℝ) ≤ ρ) (hρR : ρ < R)
    (hRu : R ≤ (10/3 : ℝ)) (hwidth : R-ρ ≤ (1/1000 : ℝ))
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (A D : ℝ → ℝ) (hA : Continuous A) (hD : Continuous D)
    (hAP : ∀ r ∈ Icc 0 R, 0 < A r)
    (hcore : EqOn A (fun _ => 1) (Icc 0 ρ)) (hDρ : D ρ=0)
    (hAD : ∀ r ∈ Ioo ρ R, HasDerivAt A (D r) r)
    (hDE : ∀ r ∈ Ioo ρ R, HasDerivAt D
      (-11/r*D r-radialAmplitudePotential 6 b A r*A r) r) :
    ∃ F G : ℝ → ℂ, Continuous F ∧ Continuous G ∧
      (∀ r ∈ Icc ρ R, F r=1+∫ t in ρ..r, G t) ∧
      (∀ r ∈ Icc ρ R, G r=∫ t in ρ..r,
        -radialFreeCoefficient t*G t-(b : ℂ)*F t) ∧
      (∀ r ∈ Icc ρ R, ‖F r‖ ≤ 2 ∧ ‖G r‖ ≤ 2) ∧
      (∀ r ∈ Icc ρ R, ‖F r‖=A r) := by
  obtain ⟨F,G,hFc,hGc,hF₀,hG₀,hder,hmod⟩ := radial_core_free_complex R ρ b (by linarith) hρR
    A D hA hD hAP hcore hDρ hAD hDE
  obtain ⟨hFI,hGI⟩ := radial_free_integral_of_derivatives b ρ R (by linarith) F G hFc hGc hF₀ hG₀ hder
  have hstate := radial_free_components_state b ρ R (by linarith) F G hFc hGc 1 0
    hFI (by simpa only [zero_add] using hGI)
  have hbound := radial_free_state_bound b ρ R hb hρ0 hRu hρR.le hwidth
    (fun t => (F t,G t)) (hFc.prodMk hGc) (1,0) hstate
  refine ⟨F,G,hFc,hGc,hFI,hGI,?_,hmod⟩
  intro r hr
  have hh : ‖(F r,G r)‖ ≤ 2 := by simpa using hbound r hr
  exact ⟨(norm_fst_le _).trans hh,(norm_snd_le _).trans hh⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPlateauPhase
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized limiting phase is exactly zero throughout the flat core. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_velocity_on_plateau (l : ℝ) (A : ℝ → ℝ)
    (hcore : EqOn A (fun _ => 1) (Icc 0 l)) (r : ℝ) (hr : r ∈ Icc 0 l) :
    radialVelocity 6 A r=r/2 := by
  have hav : radialAverage (fun t => (A t)^2) r=1/12 := by
    rw [radialAverage_congr _ (fun _ => (1 : ℝ)) r hr.1 (by
      intro t ht
      simp only [hcore ⟨ht.1,ht.2.trans hr.2⟩,one_pow]),radialAverage_const]
  dsimp [radialVelocity,radialVelocityRatio]
  rw [hcore hr,hav]
  ring

theorem radial_phase_zero_on_plateau (R l : ℝ) (_hl : 0 ≤ l) (hlR : l ≤ R)
    (A : ℝ → ℝ) (hcore : EqOn A (fun _ => 1) (Icc 0 l))
    (r : ℝ) (hr : r ∈ Icc 0 l) :
    radialPhase 6 (radialClampedAmplitude R A) r=0 := by
  let B := radialClampedAmplitude R A
  have hB (t : ℝ) (ht : t ∈ Icc 0 l) : B t=1 :=
    (radialClampedAmplitude_eq R A t ⟨ht.1,ht.2.trans hlR⟩).trans (hcore ht)
  have hv (t : ℝ) (ht : t ∈ Icc 0 l) : (radialVelocity 6 B t-t/2)/2=0 := by
    have hav : radialAverage (fun u => (B u)^2) t=1/12 := by
      rw [radialAverage_congr _ (fun _ => (1 : ℝ)) t ht.1 (by
        intro u hu
        simp only [hB u ⟨hu.1,hu.2.trans ht.2⟩,one_pow]),radialAverage_const]
    dsimp [radialVelocity,radialVelocityRatio]
    rw [hB t ht,hav]
    ring
  change (∫ t in (0 : ℝ)..r, (radialVelocity 6 B t-t/2)/2)=0
  calc
    _ = ∫ _t in (0 : ℝ)..r, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have htI : t ∈ Icc 0 r := uIcc_of_le hr.1 ▸ ht
      exact hv t ⟨htI.1,htI.2.trans hr.2⟩
    _ = 0 := intervalIntegral.integral_zero

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCorePolarEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The real limiting core equations reconstruct the actual complex free equation. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_core_polar_free (R ρ b : ℝ) (hρ0 : 0 < ρ) (hρR : ρ < R)
    (A D : ℝ → ℝ) (hA : Continuous A) (hD : Continuous D)
    (hAP : ∀ r ∈ Icc 0 R, 0 < A r)
    (hcore : EqOn A (fun _ => 1) (Icc 0 ρ)) (hDρ : D ρ=0)
    (hAD : ∀ r ∈ Ioo ρ R, HasDerivAt A (D r) r)
    (hDE : ∀ r ∈ Ioo ρ R, HasDerivAt D
      (-11/r*D r-radialAmplitudePotential 6 b A r*A r) r) :
    let F := radialPolar (radialClampedAmplitude R A) (radialPhase 6 (radialClampedAmplitude R A))
    let G := radialPolarSlope (radialClampedAmplitude R A) D
      (fun r => (radialVelocity 6 (radialClampedAmplitude R A) r-r/2)/2)
      (radialPhase 6 (radialClampedAmplitude R A))
    Continuous F ∧ Continuous G ∧ F ρ=1 ∧ G ρ=0 ∧
      (∀ r ∈ Ioo ρ R, HasDerivAt F (G r) r ∧ HasDerivAt G
        (-radialFreeCoefficient r*G r-(b : ℂ)*F r) r) ∧
      (∀ r ∈ Icc ρ R, ‖F r‖=A r) := by
  let B := radialClampedAmplitude R A
  have hR : 0 ≤ R := by linarith
  have hB : Continuous B := radialClampedAmplitude_continuous R A hA
  have hBP : ∀ r, B r ≠ 0 := fun r => (hAP _ (radialClamp_mem R r hR)).ne'
  let v := fun r => (radialVelocity 6 B r-r/2)/2
  let φ := radialPhase 6 B
  have hv : Continuous v := ((continuous_radialVelocity 6 B hB hBP).sub
    (continuous_id.div_const 2)).div_const 2
  have hφ : Continuous φ := (radialPhase_differentiable 6 B hB hBP).continuous
  have hec : Continuous (fun r => Complex.exp (Complex.I*(φ r : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ))
  have hF : Continuous (radialPolar B φ) := (Complex.continuous_ofReal.comp hB).mul hec
  have hG : Continuous (radialPolarSlope B D v φ) :=
    ((Complex.continuous_ofReal.comp hD).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp hB)).mul
        (Complex.continuous_ofReal.comp hv))).mul hec
  have hρI : ρ ∈ Icc 0 R := ⟨hρ0.le,hρR.le⟩
  have hBρ : B ρ=1 := (radialClampedAmplitude_eq R A ρ hρI).trans
    (hcore ⟨hρ0.le,le_rfl⟩)
  have hAv : radialAverage (fun t => (B t)^2) ρ=1/12 := by
    rw [radialAverage_congr _ (fun _ => (1 : ℝ)) ρ hρ0.le (by
      intro t ht
      have hBt : B t=1 := (radialClampedAmplitude_eq R A t ⟨ht.1,ht.2.trans hρR.le⟩).trans
        (hcore ht)
      simp only [hBt,one_pow]),radialAverage_const]
  have hvρ : v ρ=0 := by
    dsimp [v,radialVelocity,radialVelocityRatio]
    rw [hBρ,hAv]
    ring
  refine ⟨hF,hG,?_,?_,?_,?_⟩
  · change radialPolar B φ ρ=1
    have hφρ : φ ρ=0 := radial_phase_zero_on_plateau R ρ hρ0.le hρR.le A hcore ρ ⟨hρ0.le,le_rfl⟩
    simp [radialPolar,hφρ,hBρ]
  · change radialPolarSlope B D v φ ρ=0
    simp [radialPolarSlope,hDρ,hvρ]
  · intro r hr
    have hrI : r ∈ Ioo 0 R := ⟨hρ0.trans hr.1,hr.2⟩
    have hrC : r ∈ Icc 0 R := ⟨hrI.1.le,hrI.2.le⟩
    have hrne : r ≠ 0 := hrI.1.ne'
    have hBr : B r=A r := radialClampedAmplitude_eq R A r hrC
    have hAB : HasDerivAt B (D r) r := by
      apply (hAD r hr).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hrI] with t ht
      exact radialClampedAmplitude_eq R A t ⟨ht.1.le,ht.2.le⟩
    have hφr : HasDerivAt φ (v r) r := radialPhase_hasDerivAt 6 B hB hBP r
    let w := radialVelocity 6 B r
    let w₁ := 6-11*radialVelocityRatio 6 B r-2*w*D r/B r
    let d₁ := -11/r*D r-radialAmplitudePotential 6 b A r*A r
    have hvr : HasDerivAt v ((w₁-1/2)/2) r :=
      ((radialVelocity_hasDerivAt_local 6 (D r) B hB r hrne (hBP r) hAB).sub
        ((hasDerivAt_id r).div_const 2)).div_const 2
    have hw : w₁=6-2*0-11/r*w-2*w*D r/A r := by
      dsimp [w₁,w]
      rw [hBr]
      dsimp [radialVelocity]
      field_simp [hrne]
      ring
    have hV : radialAmplitudePotential 6 b A r=b+r^2/16-w^2/4 := by
      dsimp [w]
      rw [radialVelocity_clamped_eq 6 R A r hrC]
      dsimp [radialAmplitudePotential,radialVelocity]
      ring
    have hRe := radialPolar_real_balance (A r) (D r) d₁ w r b 0 (by
      dsimp [d₁]
      rw [hV]
      ring)
    have hIm := radialPolar_imag_balance (A r) (D r) w w₁ r 0 (hAP r hrC).ne' hrne hw
    refine ⟨radialPolarJet_hasDerivAt B D v φ r hAB hφr,?_⟩
    apply radialPolarJet_free B D v φ r b d₁ ((w₁-1/2)/2) hAB (hDE r hr) hφr hvr
    · simpa only [hBr,v,w,zero_mul] using hRe
    · simpa only [hBr,v,w,zero_mul,add_zero] using hIm
  · intro r hr
    rw [radialPolar_norm]
    rw [radialClampedAmplitude_eq R A r ⟨hρ0.le.trans hr.1,hr.2⟩,
      abs_of_pos (hAP r ⟨hρ0.le.trans hr.1,hr.2⟩)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniqueness of the actual short-shell complex integral solution. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_free_integral_unique (b l u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hl : (3 : ℝ) ≤ l)
    (hu : u ≤ (10/3 : ℝ)) (hlu : l ≤ u) (hwidth : u-l ≤ (1/1000 : ℝ))
    (X Y : ℝ → ℂ × ℂ) (hX : Continuous X) (hY : Continuous Y)
    (hXE : ∀ r ∈ Icc l u, X r=(1,0)+∫ t in l..r, radialFreeField b t (X t))
    (hYE : ∀ r ∈ Icc l u, Y r=(1,0)+∫ t in l..r, radialFreeField b t (Y t)) :
    EqOn X Y (Icc l u) := by
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu)
    (hX.sub hY).norm.continuousOn
  let M := ‖X m-Y m‖
  have hM : 0 ≤ M := norm_nonneg _
  have hInt (Z : ℝ → ℂ × ℂ) (hZ : Continuous Z) :
      IntervalIntegrable (fun t => radialFreeField b t (Z t)) volume l m :=
    ContinuousOn.intervalIntegrable_of_Icc hm.1
      ((radialFreeField_continuousOn_curve b l u (by linarith) Z hZ).mono
        (fun t ht => ⟨ht.1,ht.2.trans hm.2⟩))
  have hEq : X m-Y m=∫ t in l..m, radialFreeField b t (X t-Y t) := by
    rw [hXE m hm,hYE m hm,add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hInt X hX) (hInt Y hY)]
    apply intervalIntegral.integral_congr
    intro t _
    exact (radialFreeField_sub b t (X t) (Y t)).symm
  have hBound : M ≤ 7*M*(m-l) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
      have htI : t ∈ Icc l m := ⟨(uIoc_of_le hm.1 ▸ ht).1.le,(uIoc_of_le hm.1 ▸ ht).2⟩
      have htU : t ∈ Icc l u := ⟨htI.1,htI.2.trans hm.2⟩
      exact (radialFreeField_norm b t hb ⟨hl.trans htU.1,htU.2.trans hu⟩ (X t-Y t)).trans
        (mul_le_mul_of_nonneg_left (hmax htU) (by norm_num)))
    calc
      M = ‖∫ t in l..m, radialFreeField b t (X t-Y t)‖ := congrArg norm hEq
      _ ≤ 7*M*(m-l) := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hm.1),M,Pi.sub_apply] using hh
  have hM0 : M=0 := by
    have hlen : m-l ≤ (1/1000 : ℝ) := by linarith [hm.2]
    have hprod := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 7*M by positivity)
    nlinarith
  intro r hr
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm ((hmax hr).trans_eq hM0) (norm_nonneg _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPoissonRepresentation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Every regular radial Poisson solution has the same Green representation, including endpoint derivatives. -/

open Set
namespace DefocusingNLS

theorem radial_poisson_representation (R : ℝ) (hR : 0 < R) (hR2 : R^2 ≤ 11)
    (A f : ℝ → ℝ) (hA : Differentiable ℝ A) (hf : Continuous f)
    (hDA : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv A) r)
    (hA0 : deriv A 0=0)
    (hEq : ∀ r ∈ Ioo 0 R, deriv (deriv A) r+11/r*deriv A r=f r) :
    EqOn A (fun r => A R-radialDirichletKernel R f r) (Icc 0 R) := by
  let K := radialDirichletKernel R f
  let U := fun r => A R-K r
  have hK : Differentiable ℝ K := fun r => (hasDerivAt_radialDirichletKernel R f hf r).differentiableAt
  have hU : Differentiable ℝ U := (differentiable_const (A R)).sub hK
  have hdK : deriv K=fun r => -r*radialAverage f r :=
    funext (fun r => (hasDerivAt_radialDirichletKernel R f hf r).deriv)
  have hDK : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv K) r := by
    intro r hr
    rw [hdK]
    exact ((hasDerivAt_id r).neg.mul (hasDerivAt_radialAverage f hf r hr.1.ne')).differentiableAt
  have hdU : deriv U=fun r => r*radialAverage f r := by
    funext r
    have h := ((hasDerivAt_radialDirichletKernel R f hf r).const_sub (A R)).deriv
    simpa only [U,K,neg_mul,neg_neg] using h
  have hDU : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv U) r := by
    intro r hr
    rw [hdU]
    exact ((hasDerivAt_id r).mul (hasDerivAt_radialAverage f hf r hr.1.ne')).differentiableAt
  have hU0 : deriv U 0=0 := by rw [hdU]; simp
  have hUR : U R=A R := by simp [U,K,radialDirichletKernel]
  have hconst : deriv (fun _ : ℝ => A R)=fun _ => 0 := by funext r; simp
  have hLU : ∀ r ∈ Ioo 0 R, radialLinearOperator 0 0 U r= -f r := by
    intro r hr
    have h := radialLinearOperator_sub (0 : ℝ → ℝ) 0 (fun _ => A R) K (differentiable_const (A R)) hK r
      (by rw [hconst]; exact differentiableAt_const 0) (hDK r hr)
    change radialLinearOperator 0 0 U r=_ at h
    rw [h]
    simp only [radialLinearOperator,hconst,deriv_const,Pi.zero_apply,sub_zero,mul_zero,
      zero_add,neg_zero]
    have hk := radialDirichletKernel_poisson R f hf r hr.1.ne'
    change -deriv (deriv K) r-11/r*deriv K r=f r at hk
    linarith
  have hLA : ∀ r ∈ Ioo 0 R, radialLinearOperator 0 0 A r= -f r := by
    intro r hr
    simp only [radialLinearOperator,Pi.zero_apply,sub_self,zero_mul,add_zero]
    linarith [hEq r hr]
  have hAU := radialLinearOperator_compare R hR hR2 (0 : ℝ → ℝ) 0 A U hA hU hDA hDU hA0 hU0
    hUR.ge (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun r hr => le_of_eq ((hLA r hr).trans (hLU r hr).symm))
  have hUA := radialLinearOperator_compare R hR hR2 (0 : ℝ → ℝ) 0 U A hU hA hDU hDA hU0 hA0
    hUR.le (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun r hr => le_of_eq ((hLU r hr).trans (hLA r hr).symm))
  intro r hr
  exact le_antisymm (hAU r hr) (hUA r hr)

theorem radial_poisson_derivative (R : ℝ) (hR : 0 < R) (hR2 : R^2 ≤ 11)
    (A f : ℝ → ℝ) (hA : Differentiable ℝ A) (hf : Continuous f)
    (hDA : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv A) r)
    (hA0 : deriv A 0=0)
    (hEq : ∀ r ∈ Ioo 0 R, deriv (deriv A) r+11/r*deriv A r=f r) :
    ∀ r ∈ Icc 0 R, deriv A r=r*radialAverage f r := by
  have he := radial_poisson_representation R hR hR2 A f hA hf hDA hA0 hEq
  intro r hr
  have hU := (hasDerivAt_radialDirichletKernel R f hf r).const_sub (A R)
  have hD := derivWithin_congr he (he hr)
  have hu : UniqueDiffWithinAt ℝ (Icc 0 R) r := uniqueDiffOn_Icc hR r hr
  rw [(hA r).derivWithin hu,hU.differentiableAt.derivWithin hu,hU.deriv] at hD
  simpa only [neg_mul,neg_neg] using hD

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPotentialContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual nonsingular potential on positive amplitudes. -/

namespace DefocusingNLS

theorem continuous_radialVelocityRatio (c : ℝ) (A : ℝ → ℝ) (hA : Continuous A)
    (hAz : ∀ r, A r ≠ 0) : Continuous (radialVelocityRatio c A) :=
  (continuous_const.mul (continuous_radialAverage (fun t => (A t)^2) (hA.pow 2))).div
    (hA.pow 2) (fun r => pow_ne_zero 2 (hAz r))

theorem continuous_radialAmplitudePotential (c b : ℝ) (A : ℝ → ℝ) (hA : Continuous A)
    (hAz : ∀ r, A r ≠ 0) : Continuous (radialAmplitudePotential c b A) := by
  unfold radialAmplitudePotential
  exact (continuous_const.add ((continuous_id.pow 2).div_const 16)).sub
    (((continuous_id.pow 2).mul ((continuous_radialVelocityRatio c A hA hAz).pow 2)).div_const 4)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarDerivativeBounds
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform first and second derivative bounds from the exact radial integral equation. -/

open Set
namespace DefocusingNLS

theorem radial_scalar_first_derivative_bound (p : ℕ) (hp : 1 ≤ p) (R : ℝ) (A V : ℝ → ℝ)
    (hA : ∀ r ∈ Icc 0 R, A r ∈ Icc 0 1)
    (hP : ∀ r ∈ Icc 0 R, (A r)^(p-1) ≤ (1/2 : ℝ))
    (hV : ∀ r ∈ Icc 0 R, V r ∈ Icc (3/10 : ℝ) (1/2))
    (hInt : ∀ r ∈ Icc 0 R, deriv A r=r*radialAverage (fun t => (A t)^p-V t*A t) r) :
    ∀ r ∈ Icc 0 R, ‖deriv A r‖ ≤ r/24 := by
  intro r hr
  rw [hInt r hr,norm_mul,Real.norm_eq_abs,abs_of_nonneg hr.1]
  have h := radialAverage_norm_le (fun t => (A t)^p-V t*A t) R (1/2) r hr.1 hr.2
    (radial_scalar_forcing_bound p hp R A V hA hP hV)
  calc
    r*‖radialAverage (fun t => (A t)^p-V t*A t) r‖ ≤ r*((1/2)/12) :=
      mul_le_mul_of_nonneg_left h hr.1
    _ = r/24 := by ring

theorem radial_scalar_second_derivative_bound (p : ℕ) (hp : 1 ≤ p) (R : ℝ) (A V : ℝ → ℝ)
    (hA : ∀ r ∈ Icc 0 R, A r ∈ Icc 0 1)
    (hP : ∀ r ∈ Icc 0 R, (A r)^(p-1) ≤ (1/2 : ℝ))
    (hV : ∀ r ∈ Icc 0 R, V r ∈ Icc (3/10 : ℝ) (1/2))
    (hInt : ∀ r ∈ Icc 0 R, deriv A r=r*radialAverage (fun t => (A t)^p-V t*A t) r)
    (hEq : ∀ r ∈ Ioo 0 R,
      -deriv (deriv A) r-11/r*deriv A r+(A r)^p=V r*A r) :
    ∀ r ∈ Ioo 0 R, ‖deriv (deriv A) r‖ ≤ (23/24 : ℝ) := by
  intro r hr
  have hrC : r ∈ Icc 0 R := ⟨hr.1.le,hr.2.le⟩
  have hF := radial_scalar_forcing_bound p hp R A V hA hP hV r hrC
  have hD := radial_scalar_first_derivative_bound p hp R A V hA hP hV hInt r hrC
  have hden : ‖11/r*deriv A r‖ ≤ (11/24 : ℝ) := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (by norm_num) hr.1.le)]
    calc
      11/r*‖deriv A r‖ ≤ 11/r*(r/24) := mul_le_mul_of_nonneg_left hD (div_nonneg (by norm_num) hr.1.le)
      _ = 11/24 := by field_simp [hr.1.ne']
  have he : deriv (deriv A) r=((A r)^p-V r*A r)-11/r*deriv A r := by linarith [hEq r hr]
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact integral equation and uniform derivative bounds for the genuine coupled inner profiles. -/

open Set
namespace DefocusingNLS

theorem radial_inner_integral_and_continuity (P : RadialInnerData) (H : ℝ → ℝ)
    (hH : RadialInnerOutputSpec P.p P.R P.lo P.c P.b H H) :
    (∀ r ∈ Icc 0 P.R, deriv H r=r*radialAverage
      (fun t => (H t)^P.p-radialAmplitudePotential P.c P.b H t*H t) r) ∧
    ContinuousOn (deriv H) (Icc 0 P.R) := by
  let B := radialClampedAmplitude P.R H
  let f := fun r => (B r)^P.p-radialAmplitudePotential P.c P.b B r*B r
  have hB : Continuous B := radialClampedAmplitude_continuous P.R H hH.1.continuous
  have hBz : ∀ r, B r ≠ 0 := by
    intro r
    have h := (hH.2.2.2.2.1 _ (radialClamp_mem P.R r (by linarith [P.hR]))).1.1
    change H (radialClamp P.R r) ≠ 0
    linarith [P.lo_lower]
  have hf : Continuous f := (hB.pow P.p).sub
    ((continuous_radialAmplitudePotential P.c P.b B hB hBz).mul hB)
  have he : EqOn B H (Icc 0 P.R) := fun _ hr => radialClampedAmplitude_eq P.R H _ hr
  have hfe : EqOn f (fun r => (H r)^P.p-radialAmplitudePotential P.c P.b H r*H r) (Icc 0 P.R) := by
    intro r hr
    change (B r)^P.p-radialAmplitudePotential P.c P.b B r*B r= _
    rw [show B r=H r from he hr,radialAmplitudePotential_congr P.c P.b P.R B H he r hr]
  have hODE : ∀ r ∈ Ioo 0 P.R, deriv (deriv H) r+11/r*deriv H r=f r := by
    intro r hr
    rw [hfe ⟨hr.1.le,hr.2.le⟩]
    linarith [hH.2.2.2.2.2 r hr]
  have hD := radial_poisson_derivative P.R (by linarith [P.hR]) P.hR2 H f hH.1 hf hH.2.1
    hH.2.2.2.1.deriv hODE
  constructor
  · intro r hr
    rw [hD r hr]
    congr 1
    exact radialAverage_congr f _ r hr.1 (fun t ht => hfe ⟨ht.1,ht.2.trans hr.2⟩)
  · exact (continuous_id.mul (continuous_radialAverage f hf)).continuousOn.congr
      (fun r hr => hD r hr)


theorem radial_inner_integral_formula (P : RadialInnerData) (H : ℝ → ℝ)
    (hH : RadialInnerOutputSpec P.p P.R P.lo P.c P.b H H) :
    ∀ r ∈ Icc 0 P.R, deriv H r=r*radialAverage
      (fun t => (H t)^P.p-radialAmplitudePotential P.c P.b H t*H t) r :=
  (radial_inner_integral_and_continuity P H hH).1

theorem radial_inner_derivative_bounds (P : RadialInnerData) (H : ℝ → ℝ)
    (hH : RadialInnerOutputSpec P.p P.R P.lo P.c P.b H H) :
    (∀ r ∈ Icc 0 P.R, ‖deriv H r‖ ≤ r/24) ∧
    (∀ r ∈ Ioo 0 P.R, ‖deriv (deriv H) r‖ ≤ (23/24 : ℝ)) := by
  have hHI : ∀ r ∈ Icc 0 P.R, H r ∈ Icc 0 1 := by
    intro r hr
    have h := (hH.2.2.2.2.1 r hr).1
    exact ⟨by linarith [h.1,P.lo_lower],h.2⟩
  have hV : ∀ r ∈ Icc 0 P.R, radialAmplitudePotential P.c P.b H r ∈ Icc (3/10 : ℝ) (1/2) := by
    intro r hr
    exact radialAmplitudePotential_bounds P.c P.b P.R P.hc P.hb P.hR2 H hH.1.continuous
      (fun t ht => ⟨P.lo_lower.trans (hH.2.2.2.2.1 t ht).1.1,(hH.2.2.2.2.1 t ht).1.2⟩) r hr
  have hp : 1 ≤ P.p := by have := P.hp; omega
  have hInt := radial_inner_integral_formula P H hH
  exact ⟨radial_scalar_first_derivative_bound P.p hp P.R H (radialAmplitudePotential P.c P.b H)
      hHI (fun r hr => (hH.2.2.2.2.1 r hr).2) hV hInt,
    radial_scalar_second_derivative_bound P.p hp P.R H (radialAmplitudePotential P.c P.b H)
      hHI (fun r hr => (hH.2.2.2.2.1 r hr).2) hV hInt hH.2.2.2.2.2⟩

theorem radial_inner_derivative_lipschitz (P : RadialInnerData) (H : ℝ → ℝ)
    (hH : RadialInnerOutputSpec P.p P.R P.lo P.c P.b H H) :
    LipschitzOnWith 1 (deriv H) (Icc 0 P.R) := by
  have hL : LipschitzOnWith 1 (deriv H) (Ioo 0 P.R) :=
    (convex_Ioo (0 : ℝ) P.R).lipschitzOnWith_of_nnnorm_deriv_le hH.2.1 (by
      intro r hr
      change ‖deriv (deriv H) r‖₊ ≤ (1 : NNReal)
      exact_mod_cast ((radial_inner_derivative_bounds P H hH).2 r hr).trans (by norm_num))
  have hc : ContinuousOn (deriv H) (closure (Ioo 0 P.R)) := by
    rw [closure_Ioo (by linarith [P.hR] : (0 : ℝ) ≠ P.R)]
    exact (radial_inner_integral_and_continuity P H hH).2
  have h := LipschitzOnWith.closure hc hL
  rwa [closure_Ioo (by linarith [P.hR] : (0 : ℝ) ≠ P.R)] at h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPotentialParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform dependence of the actual amplitude potential on c and b. -/

open Set
namespace DefocusingNLS

theorem radialVelocityRatio_parameter_difference (c d R : ℝ) (A : ℝ → ℝ)
    (hA : Continuous A) (hAI : ∀ t ∈ Icc 0 R, A t ∈ Icc (999/1000 : ℝ) 1)
    (r : ℝ) (hr : r ∈ Icc 0 R) :
    |radialVelocityRatio c A r-radialVelocityRatio d A r| ≤ |c-d|/10 := by
  have ha := hAI r hr
  have hs : (9/10 : ℝ) ≤ (A r)^2 := by nlinarith [ha.1]
  have hsq : 0 < (A r)^2 := by linarith
  have hav := radialAverage_unit_square_bounds R A hA hAI r hr
  have hq : radialAverage (fun t => (A t)^2) r/(A r)^2 ≤ (1/10 : ℝ) :=
    (div_le_iff₀ hsq).2 (by linarith [hav.2])
  have he : radialVelocityRatio c A r-radialVelocityRatio d A r=
      (c-d)*(radialAverage (fun t => (A t)^2) r/(A r)^2) := by
    unfold radialVelocityRatio
    ring
  rw [he,abs_mul,abs_of_nonneg (div_nonneg hav.1 hsq.le)]
  have h := mul_le_mul_of_nonneg_left hq (abs_nonneg (c-d))
  linarith

theorem radialAmplitudePotential_parameter_difference (c d b e R : ℝ)
    (hc : c ∈ Icc (599/100 : ℝ) 6) (hd : d ∈ Icc (599/100 : ℝ) 6)
    (hR : R^2 ≤ 11) (A : ℝ → ℝ) (hA : Continuous A)
    (hAI : ∀ t ∈ Icc 0 R, A t ∈ Icc (999/1000 : ℝ) 1)
    (r : ℝ) (hr : r ∈ Icc 0 R) :
    |radialAmplitudePotential c b A r-radialAmplitudePotential d e A r| ≤ |b-e|+|c-d| := by
  have hcρ := radialVelocityRatio_bounds c R hc A hA hAI r hr
  have hdρ := radialVelocityRatio_bounds d R hd A hA hAI r hr
  have hdiff := radialVelocityRatio_parameter_difference c d R A hA hAI r hr
  have hs : |(radialVelocityRatio d A r)^2-(radialVelocityRatio c A r)^2| ≤
      (102/1000 : ℝ)*|c-d| := by
    rw [sq_sub_sq,abs_mul,abs_sub_comm,
      abs_of_nonneg (by linarith [hcρ.1,hdρ.1] : 0 ≤ radialVelocityRatio d A r+radialVelocityRatio c A r)]
    have h := mul_le_mul hdiff (by linarith [hcρ.2,hdρ.2] :
      radialVelocityRatio d A r+radialVelocityRatio c A r ≤ (102/100 : ℝ))
      (by linarith [hcρ.1,hdρ.1]) (by positivity : 0 ≤ |c-d|/10)
    linarith
  have hrR : r^2 ≤ 11 := ((sq_le_sq₀ hr.1 (hr.1.trans hr.2)).2 hr.2).trans hR
  have hp : |r^2/4*((radialVelocityRatio d A r)^2-(radialVelocityRatio c A r)^2)| ≤ |c-d| := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ r^2/4)]
    have h := mul_le_mul (by linarith : r^2/4 ≤ (11/4 : ℝ)) hs
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 11/4)
    nlinarith [abs_nonneg (c-d)]
  have he : radialAmplitudePotential c b A r-radialAmplitudePotential d e A r=
      (b-e)+r^2/4*((radialVelocityRatio d A r)^2-(radialVelocityRatio c A r)^2) := by
    unfold radialAmplitudePotential
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hp)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPotentialConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Joint uniform continuity of the actual potential along convergent inner amplitudes. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radialAmplitudePotential_uniform_convergence (R : ℝ) (hR : R^2 ≤ 11)
    (c b : ℕ → ℝ) (c₀ b₀ : ℝ) (hc : ∀ n, c n ∈ Icc (599/100 : ℝ) 6)
    (hc₀ : c₀ ∈ Icc (599/100 : ℝ) 6)
    (hcT : Tendsto c atTop (𝓝 c₀)) (hbT : Tendsto b atTop (𝓝 b₀))
    (H : ℕ → ℝ → ℝ) (A : ℝ → ℝ) (hH : ∀ n, Continuous (H n)) (hA : Continuous A)
    (hHI : ∀ n r, r ∈ Icc 0 R → H n r ∈ Icc (999/1000 : ℝ) 1)
    (hAI : ∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1)
    (hT : TendstoUniformlyOn H A atTop (Icc 0 R)) :
    TendstoUniformlyOn (fun n => radialAmplitudePotential (c n) (b n) (H n))
      (radialAmplitudePotential c₀ b₀ A) atTop (Icc 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0 < ε/12 := by positivity
  have hHt := (Metric.tendstoUniformlyOn_iff.mp hT) (ε/12) hδ
  have hct : ∀ᶠ n in atTop, |c n-c₀| < ε/12 := by
    have h := (Metric.tendsto_nhds.mp hcT) (ε/12) hδ
    simpa only [Real.dist_eq] using h
  have hbt : ∀ᶠ n in atTop, |b n-b₀| < ε/12 := by
    have h := (Metric.tendsto_nhds.mp hbT) (ε/12) hδ
    simpa only [Real.dist_eq] using h
  filter_upwards [hHt,hct,hbt] with n hn hcn hbn r hr
  have h1 := radialAmplitudePotential_difference (c n) (b n) R (ε/12) (hc n) hR hδ.le
    (H n) A (hH n) hA (hHI n) hAI (by
      intro t ht
      have h := hn t ht
      rw [Real.dist_eq,abs_sub_comm] at h
      exact h.le) r hr
  have h2 := radialAmplitudePotential_parameter_difference (c n) c₀ (b n) b₀ R
    (hc n) hc₀ hR A hA hAI r hr
  rw [Real.dist_eq,abs_sub_comm]
  have htriangle := abs_sub_le (radialAmplitudePotential (c n) (b n) (H n) r)
    (radialAmplitudePotential (c n) (b n) A r) (radialAmplitudePotential c₀ b₀ A r)
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPotentialLocalContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual potential only needs positivity on the inner interval. -/

open Set
namespace DefocusingNLS

theorem continuousOn_radialAmplitudePotential (c b R : ℝ) (A : ℝ → ℝ) (hA : Continuous A)
    (hAz : ∀ r ∈ Icc 0 R, A r ≠ 0) :
    ContinuousOn (radialAmplitudePotential c b A) (Icc 0 R) := by
  have hρ : ContinuousOn (radialVelocityRatio c A) (Icc 0 R) :=
    (continuous_const.mul (continuous_radialAverage (fun t => (A t)^2) (hA.pow 2))).continuousOn.div
      (hA.pow 2).continuousOn (fun r hr => pow_ne_zero 2 (hAz r hr))
  exact (continuous_const.add ((continuous_id.pow 2).div_const 16)).continuousOn.sub
    (((continuous_id.pow 2).continuousOn.mul (hρ.pow 2)).div_const 4)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVelocityConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the nonsingular velocity ratio along the actual amplitudes. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radialVelocityRatio_uniform_convergence (R : ℝ)
    (c : ℕ → ℝ) (c₀ : ℝ) (hc : ∀ n, c n ∈ Icc (599/100 : ℝ) 6)
    (hcT : Tendsto c atTop (𝓝 c₀))
    (H : ℕ → ℝ → ℝ) (A : ℝ → ℝ) (hH : ∀ n, Continuous (H n)) (hA : Continuous A)
    (hHI : ∀ n r, r ∈ Icc 0 R → H n r ∈ Icc (999/1000 : ℝ) 1)
    (hAI : ∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1)
    (hT : TendstoUniformlyOn H A atTop (Icc 0 R)) :
    TendstoUniformlyOn (fun n => radialVelocityRatio (c n) (H n))
      (radialVelocityRatio c₀ A) atTop (Icc 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0 < ε/12 := by positivity
  have hHt := (Metric.tendstoUniformlyOn_iff.mp hT) (ε/12) hδ
  have hct : ∀ᶠ n in atTop, |c n-c₀| < ε/12 := by
    have h := (Metric.tendsto_nhds.mp hcT) (ε/12) hδ
    simpa only [Real.dist_eq] using h
  filter_upwards [hHt,hct] with n hn hcn r hr
  have h1 := radialVelocityRatio_difference (c n) R (ε/12) (hc n) hδ.le
    (H n) A (hH n) hA (hHI n) hAI (by
      intro t ht
      have h := hn t ht
      rw [Real.dist_eq,abs_sub_comm] at h
      exact h.le) r hr
  have h2 := radialVelocityRatio_parameter_difference (c n) c₀ R A hA hAI r hr
  rw [Real.dist_eq,abs_sub_comm]
  have htriangle := abs_sub_le (radialVelocityRatio (c n) (H n) r)
    (radialVelocityRatio (c n) A r) (radialVelocityRatio c₀ A r)
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhaseConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the phase and its actual first derivative. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

noncomputable def radialPhaseSpeed (c : ℝ) (A : ℝ → ℝ) (r : ℝ) : ℝ :=
  (radialVelocity c A r-r/2)/2

theorem radial_phase_speed_continuousOn (c R : ℝ) (A : ℝ → ℝ) (hR : 0 ≤ R)
    (hA : Continuous A) (hAz : ∀ r ∈ Icc 0 R, A r ≠ 0) :
    ContinuousOn (radialPhaseSpeed c A) (Icc 0 R) := by
  have hc := continuous_radialVelocity c (radialClampedAmplitude R A)
    (radialClampedAmplitude_continuous R A hA)
    (fun r => hAz _ (radialClamp_mem R r hR))
  apply ((hc.sub (continuous_id.div_const 2)).div_const 2).continuousOn.congr
  intro r hr
  dsimp [radialPhaseSpeed]
  rw [radialVelocity_clamped_eq c R A r hr]

theorem radial_phase_speed_uniform (R : ℝ) (c : ℕ → ℝ) (c₀ : ℝ)
    (hc : ∀ n, c n ∈ Icc (599/100 : ℝ) 6) (hcT : Tendsto c atTop (𝓝 c₀))
    (H : ℕ → ℝ → ℝ) (A : ℝ → ℝ) (hH : ∀ n, Continuous (H n)) (hA : Continuous A)
    (hHI : ∀ n r, r ∈ Icc 0 R → H n r ∈ Icc (999/1000 : ℝ) 1)
    (hAI : ∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1)
    (hT : TendstoUniformlyOn H A atTop (Icc 0 R)) :
    TendstoUniformlyOn (fun n => radialPhaseSpeed (c n) (H n))
      (radialPhaseSpeed c₀ A) atTop (Icc 0 R) := by
  have hρ := radialVelocityRatio_uniform_convergence R c c₀ hc hcT H A hH hA hHI hAI hT
  have hid : TendstoUniformlyOn (fun _ : ℕ => fun r : ℝ => r) (fun r => r) atTop (Icc 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => Eventually.of_forall (fun _ _ _ => by simpa only [dist_self] using hε)
  have hρc : ContinuousOn (radialVelocityRatio c₀ A) (Icc 0 R) := by
    exact ((continuous_const.mul (continuous_radialAverage (fun r => (A r)^2) (hA.pow 2))).continuousOn.div
      (hA.pow 2).continuousOn (fun r hr => pow_ne_zero 2
        (ne_of_gt (lt_of_lt_of_le (by norm_num) (hAI r hr).1))))
  have hw := radial_uniform_product R _ _ _ _ hid hρ continuous_id.continuousOn hρc
  have hh : TendstoUniformlyOn (fun _ : ℕ => fun r : ℝ => r/2) (fun r => r/2) atTop (Icc 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => Eventually.of_forall (fun _ _ _ => by simpa only [dist_self] using hε)
  have hhalf : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℝ => (1/2 : ℝ)) (fun _ => (1/2 : ℝ))
      atTop (Icc 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => Eventually.of_forall (fun _ _ _ => by simpa only [dist_self] using hε)
  have hv := radial_uniform_product R _ _ _ _ (hw.sub hh) hhalf
    ((continuous_id.continuousOn.mul hρc).sub (continuous_id.div_const 2).continuousOn) continuousOn_const
  change TendstoUniformlyOn
    (fun n r => (r*radialVelocityRatio (c n) (H n) r-r/2)/2)
    (fun r => (r*radialVelocityRatio c₀ A r-r/2)/2) atTop (Icc 0 R)
  simpa only [div_eq_mul_inv,one_mul,Pi.sub_apply] using hv

theorem radial_phase_clamped_uniform (R : ℝ) (hR : 0 ≤ R) (c : ℕ → ℝ) (c₀ : ℝ)
    (hc : ∀ n, c n ∈ Icc (599/100 : ℝ) 6) (hcT : Tendsto c atTop (𝓝 c₀))
    (H : ℕ → ℝ → ℝ) (A : ℝ → ℝ) (hH : ∀ n, Continuous (H n)) (hA : Continuous A)
    (hHI : ∀ n r, r ∈ Icc 0 R → H n r ∈ Icc (999/1000 : ℝ) 1)
    (hAI : ∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1)
    (hT : TendstoUniformlyOn H A atTop (Icc 0 R)) :
    TendstoUniformlyOn (fun n => radialPhase (c n) (radialClampedAmplitude R (H n)))
      (radialPhase c₀ (radialClampedAmplitude R A)) atTop (Icc 0 R) := by
  have hs := radial_phase_speed_uniform R c c₀ hc hcT H A hH hA hHI hAI hT
  have hi := radial_integral_uniform R hR _ _
    (fun n => radial_phase_speed_continuousOn (c n) R (H n) hR (hH n)
      (fun r hr => ne_of_gt (lt_of_lt_of_le (by norm_num) (hHI n r hr).1)))
    (radial_phase_speed_continuousOn c₀ R A hR hA
      (fun r hr => ne_of_gt (lt_of_lt_of_le (by norm_num) (hAI r hr).1))) hs
  have heq (d : ℝ) (B : ℝ → ℝ) (r : ℝ) (hr : r ∈ Icc 0 R) :
      (∫ t in (0 : ℝ)..r, radialPhaseSpeed d B t)=radialPhase d (radialClampedAmplitude R B) r := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htI : t ∈ Icc 0 r := uIcc_of_le hr.1 ▸ ht
    dsimp [radialPhaseSpeed]
    rw [radialVelocity_clamped_eq d R B t ⟨htI.1,htI.2.trans hr.2⟩]
  exact (hi.congr (Eventually.of_forall (fun n r hr => heq (c n) (H n) r hr))).congr_right
    (fun r hr => heq c₀ A r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCorePolarIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The origin-normalized polar limit is the prescribed complex free IVP, with its phase. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_core_polar_identification (R l b : ℝ) (hl : (3 : ℝ) ≤ l) (hlR : l < R)
    (hRu : R ≤ (10/3 : ℝ)) (hwidth : R-l ≤ (1/1000 : ℝ))
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (A D : ℝ → ℝ) (hA : Continuous A) (hD : Continuous D)
    (hAP : ∀ r ∈ Icc 0 R, 0 < A r)
    (hcore : EqOn A (fun _ => 1) (Icc 0 l)) (hDl : D l=0)
    (hAD : ∀ r ∈ Ioo l R, HasDerivAt A (D r) r)
    (hDE : ∀ r ∈ Ioo l R, HasDerivAt D
      (-11/r*D r-radialAmplitudePotential 6 b A r*A r) r)
    (F G : ℝ → ℂ) (hFc : Continuous F) (hGc : Continuous G)
    (hFI : ∀ r ∈ Icc l R, F r=1+∫ t in l..r, G t)
    (hGI : ∀ r ∈ Icc l R, G r=∫ t in l..r,
      -radialFreeCoefficient t*G t-(b : ℂ)*F t) :
    EqOn (radialPolar A (radialPhase 6 (radialClampedAmplitude R A))) F (Icc l R) ∧
    EqOn (radialPolarSlope A D (radialPhaseSpeed 6 A)
      (radialPhase 6 (radialClampedAmplitude R A))) G (Icc l R) := by
  let B := radialClampedAmplitude R A
  let φ := radialPhase 6 B
  let v := fun r => (radialVelocity 6 B r-r/2)/2
  let F₀ := radialPolar B φ
  let G₀ := radialPolarSlope B D v φ
  obtain ⟨hF₀,hG₀,hF₀l,hG₀l,hder,_⟩ := radial_core_polar_free R l b (by linarith) hlR
    A D hA hD hAP hcore hDl hAD hDE
  obtain ⟨hF₀I,hG₀I⟩ := radial_free_integral_of_derivatives b l R (by linarith)
    F₀ G₀ hF₀ hG₀ hF₀l hG₀l hder
  have hx₀ := radial_free_components_state b l R (by linarith) F₀ G₀ hF₀ hG₀ 1 0
    hF₀I (by simpa only [zero_add] using hG₀I)
  have hx := radial_free_components_state b l R (by linarith) F G hFc hGc 1 0
    hFI (by simpa only [zero_add] using hGI)
  have he := radial_free_integral_unique b l R hb hl hRu hlR.le hwidth
    (fun r => (F₀ r,G₀ r)) (fun r => (F r,G r)) (hF₀.prodMk hG₀) (hFc.prodMk hGc) hx₀ hx
  constructor
  · intro r hr
    have hh := congrArg Prod.fst (he hr)
    change radialPolar B φ r=F r at hh
    simpa only [radialPolar,B,radialClampedAmplitude_eq R A r ⟨by linarith [hr.1],hr.2⟩] using hh
  · intro r hr
    have hh := congrArg Prod.snd (he hr)
    change radialPolarSlope B D v φ r=G r at hh
    have hrI : r ∈ Icc 0 R := ⟨by linarith [hr.1],hr.2⟩
    simpa only [radialPolarSlope,B,v,radialClampedAmplitude_eq R A r hrI,
      radialVelocity_clamped_eq 6 R A r hrI,radialPhaseSpeed] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeLinearTaylor
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative Taylor propagation for arbitrary complex initial data. -/

open Set MeasureTheory Filter
namespace DefocusingNLS

theorem radial_free_linear_taylor (b l u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hl : (3 : ℝ) ≤ l)
    (hu : u ≤ (10/3 : ℝ)) (hlu : l ≤ u) (hwidth : u-l ≤ (1/1000 : ℝ))
    (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) (f₀ g₀ : ℂ)
    (heF : ∀ r ∈ Icc l u, F r=f₀+∫ t in l..r, G t)
    (heG : ∀ r ∈ Icc l u, G r=g₀+∫ t in l..r,
      -radialFreeCoefficient t*G t-(b : ℂ)*F t) :
    ∀ r ∈ Icc l u,
      ‖G r-g₀‖ ≤ 14*‖(f₀,g₀)‖*(r-l) ∧
      ‖F r-f₀-g₀*((r-l : ℝ) : ℂ)‖ ≤ 7*‖(f₀,g₀)‖*(r-l)^2 := by
  have hX := radial_free_components_state b l u (by linarith) F G hF hG f₀ g₀ heF heG
  have hbound := radial_free_state_bound b l u hb hl hu hlu hwidth
    (fun t => (F t,G t)) (hF.prodMk hG) (f₀,g₀) hX
  have hGb : ∀ r ∈ Icc l u, ‖G r-g₀‖ ≤ 14*‖(f₀,g₀)‖*(r-l) := by
    intro r hr
    have he : G r-g₀=∫ t in l..r, -radialFreeCoefficient t*G t-(b : ℂ)*F t := by
      rw [heG r hr]; ring
    rw [he]
    apply radial_complex_integral_bound l r _ hr.1
    intro t ht
    exact (norm_snd_le (radialFreeField b t (F t,G t))).trans
      ((radialFreeField_norm b t hb ⟨hl.trans ht.1,ht.2.trans (hr.2.trans hu)⟩ (F t,G t)).trans
        (by nlinarith [hbound t ⟨ht.1,ht.2.trans hr.2⟩]))
  intro r hr
  refine ⟨hGb r hr,?_⟩
  have he : F r-f₀-g₀*((r-l : ℝ) : ℂ)=∫ t in l..r, G t-g₀ := by
    rw [intervalIntegral.integral_sub (f := G) (g := fun _ : ℝ => g₀)
      (hG.intervalIntegrable l r) (continuous_const.intervalIntegrable l r),
      intervalIntegral.integral_const,Complex.real_smul,heF r hr]
    ring
  rw [he]
  have hi : (∫ t in l..r, 14*‖(f₀,g₀)‖*(t-l))=7*‖(f₀,g₀)‖*(r-l)^2 := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (f := fun t : ℝ => t) (g := fun _ : ℝ => l)
      (continuous_id.intervalIntegrable l r) (continuous_const.intervalIntegrable l r),
      integral_id,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [← hi]
  exact intervalIntegral.norm_integral_le_of_norm_le hr.1
    (Eventually.of_forall (fun t ht => hGb t ⟨ht.1.le,ht.2.trans hr.2⟩))
    ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable l r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeDifference
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Dependence on the starting radius, proved by comparing actual integral solutions. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_free_start_difference (b l₁ l₂ u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hl : (3 : ℝ) ≤ l₁)
    (hu : u ≤ (10/3 : ℝ)) (h₁₂ : l₁ ≤ l₂) (h₂u : l₂ ≤ u)
    (hwidth : u-l₁ ≤ (1/1000 : ℝ))
    (F₁ G₁ F₂ G₂ : ℝ → ℂ)
    (hF₁ : Continuous F₁) (hG₁ : Continuous G₁)
    (hF₂ : Continuous F₂) (hG₂ : Continuous G₂)
    (heF₁ : ∀ r ∈ Icc l₁ u, F₁ r=1+∫ t in l₁..r, G₁ t)
    (heG₁ : ∀ r ∈ Icc l₁ u, G₁ r=∫ t in l₁..r,
      -radialFreeCoefficient t*G₁ t-(b : ℂ)*F₁ t)
    (heF₂ : ∀ r ∈ Icc l₂ u, F₂ r=1+∫ t in l₂..r, G₂ t)
    (heG₂ : ∀ r ∈ Icc l₂ u, G₂ r=∫ t in l₂..r,
      -radialFreeCoefficient t*G₂ t-(b : ℂ)*F₂ t)
    (hB₁ : ∀ r ∈ Icc l₁ u, ‖F₁ r‖ ≤ 2 ∧ ‖G₁ r‖ ≤ 2) :
    ∀ r ∈ Icc l₂ u,
      ‖F₁ r-F₂ r+(b : ℂ)/2*((l₂-l₁ : ℝ) : ℂ)^2+
        (b : ℂ)*((l₂-l₁ : ℝ) : ℂ)*((r-l₂ : ℝ) : ℂ)‖ ≤
          (6/1000 : ℝ)*(l₂-l₁)*(r-l₁) := by
  have h₁u : l₁ ≤ u := h₁₂.trans h₂u
  have hl₂ : (3 : ℝ) ≤ l₂ := hl.trans h₁₂
  have hw₂ : u-l₂ ≤ (1/1000 : ℝ) := by linarith
  have hstate₁ := radial_free_components_state b l₁ u (by linarith) F₁ G₁ hF₁ hG₁ 1 0
    heF₁ (by simpa only [zero_add] using heG₁)
  have hstate₂ := radial_free_components_state b l₂ u (by linarith) F₂ G₂ hF₂ hG₂ 1 0
    heF₂ (by simpa only [zero_add] using heG₂)
  have hre := radial_free_state_restart b l₁ u l₂ (by linarith) ⟨h₁₂,h₂u⟩
    (fun t => (F₁ t,G₁ t)) (hF₁.prodMk hG₁) (1,0) hstate₁
  have hsub := radial_free_state_sub b l₂ u (by linarith)
    (fun t => (F₁ t,G₁ t)) (fun t => (F₂ t,G₂ t))
    (hF₁.prodMk hG₁) (hF₂.prodMk hG₂) (F₁ l₂,G₁ l₂) (1,0) hre hstate₂
  have hcomp := radial_free_state_components b l₂ u (by linarith)
    (fun t => (F₁ t,G₁ t)-(F₂ t,G₂ t)) ((hF₁.prodMk hG₁).sub (hF₂.prodMk hG₂))
    ((F₁ l₂,G₁ l₂)-(1,0)) hsub
  have hlin := radial_free_linear_taylor b l₂ u hb hl₂ hu h₂u hw₂
    (fun t => F₁ t-F₂ t) (fun t => G₁ t-G₂ t) (hF₁.sub hF₂) (hG₁.sub hG₂)
    (F₁ l₂-1) (G₁ l₂) hcomp.1 (by simpa only [Prod.fst_sub,Prod.snd_sub,sub_zero] using hcomp.2)
  have hT := radial_free_taylor b l₁ u hb hl hu h₁u hwidth F₁ G₁ hF₁ hG₁ heF₁ heG₁ hB₁ l₂ ⟨h₁₂,h₂u⟩
  have hs := radial_free_short_bounds b l₁ u hb hl hu h₁u hwidth F₁ G₁ heF₁ heG₁ hB₁ l₂ ⟨h₁₂,h₂u⟩
  have hδ : 0 ≤ l₂-l₁ := sub_nonneg.mpr h₁₂
  have hδu : l₂-l₁ ≤ (1/1000 : ℝ) := by linarith
  have hN : ‖(F₁ l₂-1,G₁ l₂)‖ ≤ (35/100 : ℝ)*(l₂-l₁) := by
    rw [Prod.norm_mk]
    apply max_le _ hs.1
    have hsq := mul_le_mul_of_nonneg_left hδu hδ
    nlinarith [hs.2]
  intro r hr
  have hv : 0 ≤ r-l₂ := sub_nonneg.mpr hr.1
  have hvu : r-l₂ ≤ (1/1000 : ℝ) := by linarith [hr.2]
  have he : F₁ r-F₂ r+(b : ℂ)/2*((l₂-l₁ : ℝ) : ℂ)^2+
      (b : ℂ)*((l₂-l₁ : ℝ) : ℂ)*((r-l₂ : ℝ) : ℂ)=
      (F₁ r-F₂ r-(F₁ l₂-1)-G₁ l₂*((r-l₂ : ℝ) : ℂ))+
        (F₁ l₂-1+(b : ℂ)/2*((l₂-l₁ : ℝ) : ℂ)^2)+
        (G₁ l₂+(b : ℂ)*((l₂-l₁ : ℝ) : ℂ))*((r-l₂ : ℝ) : ℂ) := by ring
  rw [he]
  have hgn : ‖(G₁ l₂+(b : ℂ)*((l₂-l₁ : ℝ) : ℂ))*((r-l₂ : ℝ) : ℂ)‖ ≤
      (3/1000 : ℝ)*(l₂-l₁)*(r-l₂) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_right hT.1 hv
  have hh : ‖(F₁ r-F₂ r-(F₁ l₂-1)-G₁ l₂*((r-l₂ : ℝ) : ℂ))+
        (F₁ l₂-1+(b : ℂ)/2*((l₂-l₁ : ℝ) : ℂ)^2)+
        (G₁ l₂+(b : ℂ)*((l₂-l₁ : ℝ) : ℂ))*((r-l₂ : ℝ) : ℂ)‖ ≤
      7*‖(F₁ l₂-1,G₁ l₂)‖*(r-l₂)^2+(3/2000 : ℝ)*(l₂-l₁)^2+
        (3/1000 : ℝ)*(l₂-l₁)*(r-l₂) :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hlin r hr).2 hT.2)) hgn)
  have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 7)) (sq_nonneg (r-l₂))
  have hvv : (r-l₂)^2 ≤ (r-l₂)/1000 := by nlinarith [mul_le_mul_of_nonneg_left hvu hv]
  have hprod := mul_le_mul_of_nonneg_left hvv hδ
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialBoundaryMonotonicity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The free endpoint modulus strictly increases with its starting radius. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_free_boundary_strict_mono (b l₁ l₂ u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hl : (3 : ℝ) ≤ l₁)
    (hu : u ≤ (10/3 : ℝ)) (h₁₂ : l₁ < l₂) (h₂u : l₂ ≤ u)
    (hwidth : u-l₁ ≤ (1/1000 : ℝ))
    (F₁ G₁ F₂ G₂ : ℝ → ℂ)
    (hF₁ : Continuous F₁) (hG₁ : Continuous G₁)
    (hF₂ : Continuous F₂) (hG₂ : Continuous G₂)
    (heF₁ : ∀ r ∈ Icc l₁ u, F₁ r=1+∫ t in l₁..r, G₁ t)
    (heG₁ : ∀ r ∈ Icc l₁ u, G₁ r=∫ t in l₁..r,
      -radialFreeCoefficient t*G₁ t-(b : ℂ)*F₁ t)
    (heF₂ : ∀ r ∈ Icc l₂ u, F₂ r=1+∫ t in l₂..r, G₂ t)
    (heG₂ : ∀ r ∈ Icc l₂ u, G₂ r=∫ t in l₂..r,
      -radialFreeCoefficient t*G₂ t-(b : ℂ)*F₂ t)
    (hB₁ : ∀ r ∈ Icc l₁ u, ‖F₁ r‖ ≤ 2 ∧ ‖G₁ r‖ ≤ 2)
    (hB₂ : ∀ r ∈ Icc l₂ u, ‖F₂ r‖ ≤ 2 ∧ ‖G₂ r‖ ≤ 2) :
    ‖F₁ u‖ < ‖F₂ u‖ := by
  have hδ : 0 < l₂-l₁ := sub_pos.mpr h₁₂
  have hv : 0 ≤ u-l₂ := sub_nonneg.mpr h₂u
  have hs : 0 < u-l₁ := by linarith
  have hδsmall : l₂-l₁ ≤ (1/1000 : ℝ) := by linarith
  have hx : 0 < (l₂-l₁)*(u-l₁) := mul_pos hδ hs
  have hxsmall : (l₂-l₁)*(u-l₁) ≤ (1/1000 : ℝ) := by
    have hh := mul_le_mul hδsmall hwidth hs.le (by norm_num : (0 : ℝ) ≤ 1/1000)
    nlinarith
  have he := radial_free_start_difference b l₁ l₂ u hb hl hu h₁₂.le h₂u hwidth
    F₁ G₁ F₂ G₂ hF₁ hG₁ hF₂ hG₂ heF₁ heG₁ heF₂ heG₂ hB₁ u ⟨h₂u,le_rfl⟩
  have hd := radial_free_difference_direction b (l₂-l₁) (u-l₂) (F₁ u-F₂ u) hb hδ.le hv
    (by convert he using 1; ring)
  have hw₂ : u-l₂ ≤ (1/1000 : ℝ) := by linarith
  have hf := (radial_free_short_bounds b l₂ u hb (hl.trans h₁₂.le) hu h₂u hw₂
    F₂ G₂ heF₂ heG₂ hB₂ u ⟨h₂u,le_rfl⟩).2
  have hnear : ‖F₂ u-1‖ ≤ (1/1000 : ℝ) := by
    have hh := pow_le_pow_left₀ hv hw₂ 2
    nlinarith
  have hdec := complex_norm_decrease_of_small_left_direction (F₂ u) (F₁ u-F₂ u)
    ((l₂-l₁)*(u-l₁)) hx hxsmall hnear
    (by convert hd.1 using 1; ring) (by convert hd.2 using 1; ring)
  simpa only [add_sub_cancel] using hdec

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoreRadius
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The boundary modulus determines the plateau endpoint of the limiting core. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_core_radius_identification (R ρ l b : ℝ)
    (hρ0 : (3 : ℝ) ≤ ρ) (hl0 : (3 : ℝ) ≤ l) (hρR : ρ < R) (hlR : l ≤ R)
    (hRu : R ≤ (10/3 : ℝ)) (hρwidth : R-ρ ≤ (1/1000 : ℝ))
    (hlwidth : R-l ≤ (1/1000 : ℝ)) (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (A D : ℝ → ℝ) (hA : Continuous A) (hD : Continuous D)
    (hAP : ∀ r ∈ Icc 0 R, 0 < A r)
    (hcore : EqOn A (fun _ => 1) (Icc 0 ρ)) (hDρ : D ρ=0)
    (hAD : ∀ r ∈ Ioo ρ R, HasDerivAt A (D r) r)
    (hDE : ∀ r ∈ Ioo ρ R, HasDerivAt D
      (-11/r*D r-radialAmplitudePotential 6 b A r*A r) r)
    (F G : ℝ → ℂ) (hFc : Continuous F) (hGc : Continuous G)
    (hFI : ∀ r ∈ Icc l R, F r=1+∫ t in l..r, G t)
    (hGI : ∀ r ∈ Icc l R, G r=∫ t in l..r,
      -radialFreeCoefficient t*G t-(b : ℂ)*F t)
    (hB : ∀ r ∈ Icc l R, ‖F r‖ ≤ 2 ∧ ‖G r‖ ≤ 2)
    (hboundary : A R=‖F R‖) : ρ=l := by
  obtain ⟨F₀,G₀,hF₀c,hG₀c,hF₀I,hG₀I,hB₀,hmod⟩ := radial_core_free_integral R ρ b hρ0 hρR
    hRu hρwidth hb A D hA hD hAP hcore hDρ hAD hDE
  have heq : ‖F₀ R‖=‖F R‖ := (hmod R ⟨hρR.le,le_rfl⟩).trans hboundary
  rcases lt_trichotomy ρ l with hlt | he | hgt
  · have hn := radial_free_boundary_strict_mono b ρ l R hb hρ0 hRu hlt hlR hρwidth
      F₀ G₀ F G hF₀c hG₀c hFc hGc hF₀I hG₀I hFI hGI hB₀ hB
    exact False.elim ((ne_of_lt hn) heq)
  · exact he
  · have hn := radial_free_boundary_strict_mono b l ρ R hb hl0 hRu hgt hρR.le hlwidth
      F G F₀ G₀ hFc hGc hF₀c hG₀c hFI hGI hF₀I hG₀I hB hB₀
    exact False.elim ((ne_of_lt hn) heq.symm)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerCoreLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact core level tends to one; every limit of the actual inner profiles is flat there. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_inner_core_lower (P : RadialInnerData) (H : ℝ → ℝ)
    (hH : RadialInnerOutputSpec P.p P.R P.lo P.c P.b H H) :
    ∀ r ∈ Icc 0 P.R, r ≤ P.R-7/10000 → P.m ≤ H r := by
  have hV : ∀ r ∈ Ioo 0 P.R, radialAmplitudePotential P.c P.b H r ∈ Icc (3/10 : ℝ) (1/2) := by
    intro r hr
    exact radialAmplitudePotential_bounds P.c P.b P.R P.hc P.hb P.hR2 H hH.1.continuous
      (fun t ht => ⟨P.lo_lower.trans (hH.2.2.2.2.1 t ht).1.1,(hH.2.2.2.2.1 t ht).1.2⟩)
      r ⟨hr.1.le,hr.2.le⟩
  exact radial_scalar_core_lower P.p (by have := P.hp; omega) P.R P.m P.lo
    P.hR P.hR2 P.hm P.hm1 P.hmp P.hlo H (radialAmplitudePotential P.c P.b H)
    hH.1 hH.2.1 hH.2.2.2.1.deriv hH.2.2.1
    (fun r hr => by have h := (hH.2.2.2.2.1 r hr).1.1; linarith [P.lo_lower]) hV hH.2.2.2.2.2

theorem radial_core_level_tendsto (P : ℕ → RadialInnerData)
    (hp : Tendsto (fun n => (P n).p) atTop atTop) :
    Tendsto (fun n => (P n).m) atTop (𝓝 1) := by
  have hN : Tendsto (fun n => (P n).p-1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hp
  have hR : Tendsto (fun n => (((P n).p-1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have h := (Real.continuous_const_rpow (by norm_num : (1/5 : ℝ) ≠ 0)).tendsto 0 |>.comp
    (tendsto_inv_atTop_zero.comp hR)
  change Tendsto (fun n => (1/5 : ℝ)^(((P n).p-1 : ℕ) : ℝ)⁻¹) atTop
    (𝓝 ((1/5 : ℝ)^(0 : ℝ))) at h
  simpa only [← RadialInnerData.coreLevel_eq,Real.rpow_zero] using h

theorem radial_inner_limit_plateau (R : ℝ) (P : ℕ → RadialInnerData)
    (hR : ∀ n, (P n).R=R) (H : ℕ → ℝ → ℝ)
    (hH : ∀ n, RadialInnerOutputSpec (P n).p R (P n).lo (P n).c (P n).b (H n) (H n))
    (hp : Tendsto (fun n => (P n).p) atTop atTop) (A : ℝ → ℝ)
    (hT : ∀ r ∈ Icc 0 R, Tendsto (fun n => H n r) atTop (𝓝 (A r))) :
    EqOn A (fun _ => 1) (Icc 0 (R-7/10000)) := by
  intro r hr
  have hrR : r ∈ Icc 0 R := ⟨hr.1,by linarith [hr.2]⟩
  have hlo : ∀ n, (P n).m ≤ H n r := by
    intro n
    have hs : RadialInnerOutputSpec (P n).p (P n).R (P n).lo (P n).c (P n).b (H n) (H n) := by
      simpa only [hR n] using hH n
    apply radial_inner_core_lower (P n) (H n) hs
    · simpa only [hR n] using hrR
    · simpa only [hR n] using hr.2
  have hhi : ∀ n, H n r ≤ 1 := fun n => ((hH n).2.2.2.2.1 r hrR).1.2
  have ht : Tendsto (fun n => H n r) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (radial_core_level_tendsto P hp)
      tendsto_const_nhds hlo hhi
  exact tendsto_nhds_unique (hT r hrR) ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Genuine coupled inner profiles have C¹ convergent subsequences on the fixed inner ball. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_coupled_C1_subsequence (R : ℝ) (P : ℕ → RadialInnerData)
    (hR : ∀ n, (P n).R=R) (H : ℕ → ℝ → ℝ)
    (hH : ∀ n, RadialInnerOutputSpec (P n).p R (P n).lo (P n).c (P n).b (H n) (H n)) :
    ∃ A D : ℝ → ℝ, Continuous A ∧ Continuous D ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ TendstoUniformlyOn (fun n => H (φ n)) A atTop (Icc 0 R) ∧
      TendstoUniformlyOn (fun n => deriv (H (φ n))) D atTop (Icc 0 R) ∧
      (∀ r ∈ Ioo 0 R, HasDerivAt A (D r) r) ∧ D 0=0 := by
  have hSpec : ∀ n, RadialInnerOutputSpec (P n).p (P n).R (P n).lo (P n).c (P n).b (H n) (H n) := by
    intro n
    simpa only [hR n] using hH n
  have hR1 : 1 ≤ R := by simpa only [hR 0] using (P 0).hR
  have hR2 : R^2 ≤ 11 := by simpa only [hR 0] using (P 0).hR2
  have hDC : ∀ n, ContinuousOn (deriv (H n)) (Icc 0 R) := by
    intro n
    simpa only [hR n] using (radial_inner_integral_and_continuity (P n) (H n) (hSpec n)).2
  have hB : ∀ n r, r ∈ Icc 0 R → ‖H n r‖ ≤ 1 ∧ ‖deriv (H n) r‖ ≤ r/24 := by
    intro n r hr
    have hrP : r ∈ Icc 0 (P n).R := by simpa only [hR n] using hr
    have hb := ((hH n).2.2.2.2.1 r hr).1
    have hn : 0 ≤ H n r := by linarith [hb.1,(P n).lo_lower]
    exact ⟨by simpa only [Real.norm_eq_abs,abs_of_nonneg hn] using hb.2,
      (radial_inner_derivative_bounds (P n) (H n) (hSpec n)).1 r hrP⟩
  have hL : ∀ n, LipschitzOnWith 1 (deriv (H n)) (Icc 0 R) := by
    intro n
    simpa only [hR n] using radial_inner_derivative_lipschitz (P n) (H n) (hSpec n)
  obtain ⟨J,φ,hφ,hT⟩ := radial_inner_jet_subsequence R hR1 hR2 H (fun n => (hH n).1) hDC hB hL
  let cR : ℝ → Icc (0 : ℝ) R := fun r => ⟨radialClamp R r,radialClamp_mem R r (by linarith)⟩
  have hcR : Continuous cR := (continuous_radialClamp R).subtype_mk _
  let A : ℝ → ℝ := fun r => (J (cR r)).1
  let D : ℝ → ℝ := fun r => (J (cR r)).2
  have hTA : TendstoUniformlyOn (fun n => H (φ n)) A atTop (Icc 0 R) := by
    have h := (uniformContinuous_fst.comp_tendstoUniformly (hT.comp cR)).tendstoUniformlyOn (s := Icc 0 R)
    apply h.congr
    filter_upwards [] with n r hr
    change H (φ n) (radialClamp R r)=H (φ n) r
    rw [radialClamp_eq R r hr]
  have hTD : TendstoUniformlyOn (fun n => deriv (H (φ n))) D atTop (Icc 0 R) := by
    have h := (uniformContinuous_snd.comp_tendstoUniformly (hT.comp cR)).tendstoUniformlyOn (s := Icc 0 R)
    apply h.congr
    filter_upwards [] with n r hr
    change deriv (H (φ n)) (radialClamp R r)=deriv (H (φ n)) r
    rw [radialClamp_eq R r hr]
  refine ⟨A,D,(J.continuous.comp hcR).fst,(J.continuous.comp hcR).snd,φ,hφ,hTA,hTD,?_,?_⟩
  · intro r hr
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hTD.mono Ioo_subset_Icc_self)
      (Eventually.of_forall (fun n r _ => ((hH (φ n)).1 r).hasDerivAt))
      (fun r hr => hTA.tendsto_at ⟨hr.1.le,hr.2.le⟩) hr
  · have h := hTD.tendsto_at (show (0 : ℝ) ∈ Icc 0 R from ⟨le_rfl,by linarith⟩)
    have hz : (fun n => deriv (H (φ n)) 0)=(fun _ : ℕ => (0 : ℝ)) := by
      funext n
      exact (hH (φ n)).2.2.2.1.deriv
    rw [hz] at h
    exact (tendsto_nhds_unique h tendsto_const_nhds)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoreCompactness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! C¹ compactness and a nonempty flat core for the actual coupled inner profiles. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_coupled_core_subsequence (R : ℝ) (P : ℕ → RadialInnerData)
    (hR : ∀ n, (P n).R=R) (H : ℕ → ℝ → ℝ)
    (hH : ∀ n, RadialInnerOutputSpec (P n).p R (P n).lo (P n).c (P n).b (H n) (H n))
    (hp : Tendsto (fun n => (P n).p) atTop atTop) :
    ∃ A D : ℝ → ℝ, Continuous A ∧ Continuous D ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ TendstoUniformlyOn (fun n => H (φ n)) A atTop (Icc 0 R) ∧
      TendstoUniformlyOn (fun n => deriv (H (φ n))) D atTop (Icc 0 R) ∧
      (∀ r ∈ Ioo 0 R, HasDerivAt A (D r) r) ∧ D 0=0 ∧
      EqOn A (fun _ => 1) (Icc 0 (R-7/10000)) ∧
      (∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1 ∧ ‖D r‖ ≤ r/24) := by
  obtain ⟨A,D,hA,hD,φ,hφ,hTA,hTD,hDeriv,hD0⟩ := radial_coupled_C1_subsequence R P hR H hH
  refine ⟨A,D,hA,hD,φ,hφ,hTA,hTD,hDeriv,hD0,?_,?_⟩
  · exact radial_inner_limit_plateau R (fun n => P (φ n)) (fun n => hR (φ n))
      (fun n => H (φ n)) (fun n => hH (φ n)) (hp.comp hφ.tendsto_atTop)
      A (fun r hr => hTA.tendsto_at hr)
  · intro r hr
    have hlow : ∀ n, (999/1000 : ℝ) ≤ H (φ n) r := fun n =>
      (P (φ n)).lo_lower.trans ((hH (φ n)).2.2.2.2.1 r hr).1.1
    have hupp : ∀ n, H (φ n) r ≤ 1 := fun n => ((hH (φ n)).2.2.2.2.1 r hr).1.2
    refine ⟨⟨ge_of_tendsto' (hTA.tendsto_at hr) hlow,
      le_of_tendsto' (hTA.tendsto_at hr) hupp⟩,?_⟩
    apply le_of_tendsto' (hTD.tendsto_at hr).norm
    intro n
    have hs : RadialInnerOutputSpec (P (φ n)).p (P (φ n)).R (P (φ n)).lo
        (P (φ n)).c (P (φ n)).b (H (φ n)) (H (φ n)) := by
      simpa only [hR (φ n)] using hH (φ n)
    apply (radial_inner_derivative_bounds (P (φ n)) (H (φ n)) hs).1
    simpa only [hR (φ n)] using hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialLimitFreeEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The C¹ limit solves the free amplitude equation wherever it stays strictly below one. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_inner_limit_free_equation_on (R : ℝ) (P : ℕ → RadialInnerData)
    (hR : ∀ n, (P n).R=R) (H : ℕ → ℝ → ℝ)
    (hH : ∀ n, RadialInnerOutputSpec (P n).p R (P n).lo (P n).c (P n).b (H n) (H n))
    (hp : Tendsto (fun n => (P n).p) atTop atTop)
    (c b : ℝ) (hc : c ∈ Icc (599/100 : ℝ) 6)
    (hcT : Tendsto (fun n => (P n).c) atTop (𝓝 c))
    (hbT : Tendsto (fun n => (P n).b) atTop (𝓝 b))
    (A D : ℝ → ℝ) (hA : Continuous A) (hD : Continuous D)
    (hAI : ∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1)
    (hTA : TendstoUniformlyOn H A atTop (Icc 0 R))
    (hTD : TendstoUniformlyOn (fun n => deriv (H n)) D atTop (Icc 0 R))
    (U : Set ℝ) (hU : IsOpen U) (hUR : U ⊆ Ioo 0 R)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hqA : ∀ r ∈ U, A r ≤ q) :
    ∀ r ∈ U, HasDerivAt A (D r) r ∧ HasDerivAt D
      (-11/r*D r-radialAmplitudePotential c b A r*A r) r := by
  have hUC : U ⊆ Icc 0 R := hUR.trans Ioo_subset_Icc_self
  have hHI : ∀ n r, r ∈ Icc 0 R → H n r ∈ Icc (999/1000 : ℝ) 1 := by
    intro n r hr
    exact ⟨(P n).lo_lower.trans ((hH n).2.2.2.2.1 r hr).1.1,
      ((hH n).2.2.2.2.1 r hr).1.2⟩
  have hP : TendstoUniformlyOn (fun n r => (H n r)^((P n).p-1)) (fun _ => 0) atTop U :=
    radial_pressure_uniform_decay (fun n => (P n).p) hp H A
      (fun n r hr => le_trans (by norm_num) (hHI n r (hUC hr)).1)
      (hTA.mono hUC) q hq0 hq1 hqA
  let V := radialAmplitudePotential c b A
  let Vn := fun n => radialAmplitudePotential (P n).c (P n).b (H n)
  have hV : TendstoUniformlyOn Vn V atTop (Icc 0 R) :=
    radialAmplitudePotential_uniform_convergence R (by simpa only [hR 0] using (P 0).hR2)
      (fun n => (P n).c) (fun n => (P n).b) c b (fun n => (P n).hc) hc hcT hbT
      H A (fun n => (hH n).1.continuous) hA hHI hAI hTA
  have hVc : ContinuousOn V U :=
    (continuousOn_radialAmplitudePotential c b R A hA
      (fun r hr => ne_of_gt (lt_of_lt_of_le (by norm_num) (hAI r hr).1))).mono hUC
  have hC : ContinuousOn (fun r : ℝ => 11/r) U :=
    continuousOn_const.div continuousOn_id (fun r hr => (hUR hr).1.ne')
  let Fn := fun n r => ((H n r)^((P n).p-1)-Vn n r)*H n r-(11/r)*deriv (H n) r
  have hFT : TendstoLocallyUniformlyOn Fn (fun r => -V r*A r-(11/r)*D r) atTop U := by
    have hPV := hP.tendstoLocallyUniformlyOn.sub (hV.mono hUC).tendstoLocallyUniformlyOn
    have hPA := hPV.mul₀ (hTA.mono hUC).tendstoLocallyUniformlyOn
      (continuousOn_const.sub hVc) hA.continuousOn
    have hCt : TendstoUniformlyOn (fun _ : ℕ => fun r : ℝ => 11/r)
        (fun r : ℝ => 11/r) atTop U := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall (fun _ _ _ => by simpa only [dist_self] using hε)
    have hCD := hCt.tendstoLocallyUniformlyOn.mul₀
        (hTD.mono hUC).tendstoLocallyUniformlyOn hC hD.continuousOn
    have ht := hPA.sub hCD
    change TendstoLocallyUniformlyOn Fn (fun r => (0-V r)*A r-(11/r)*D r) atTop U at ht
    simpa only [zero_sub] using ht
  have hFn : ∀ n r, r ∈ U → HasDerivAt (deriv (H n)) (Fn n r) r := by
    intro n r hr
    have hd := ((hH n).2.1 r (hUR hr)).hasDerivAt
    have he := (hH n).2.2.2.2.2 r (hUR hr)
    have hp1 : 1 ≤ (P n).p := by have := (P n).hp; omega
    have hpw : (H n r)^((P n).p)=(H n r)^((P n).p-1)*H n r := by
      rw [← pow_succ]
      congr 1
      omega
    apply hd.congr_deriv
    dsimp [Fn,Vn]
    rw [hpw] at he
    linarith
  intro r hr
  constructor
  · exact hasDerivAt_of_tendstoUniformlyOn hU (hTD.mono hUC)
      (Eventually.of_forall (fun n r _ => ((hH n).1 r).hasDerivAt))
      (fun r hr => hTA.tendsto_at (hUC hr)) hr
  · have hd := hasDerivAt_of_tendstoLocallyUniformlyOn hU hFT
      (Eventually.of_forall hFn) (fun r hr => hTD.tendsto_at (hUC hr)) hr
    convert! hd using 1
    all_goals try with_reducible_and_instances rfl
    ring

/-- No pressure remains at any interior point of the limiting nonunit region. -/
theorem radial_inner_limit_free_equation (R : ℝ) (P : ℕ → RadialInnerData)
    (hR : ∀ n, (P n).R=R) (H : ℕ → ℝ → ℝ)
    (hH : ∀ n, RadialInnerOutputSpec (P n).p R (P n).lo (P n).c (P n).b (H n) (H n))
    (hp : Tendsto (fun n => (P n).p) atTop atTop)
    (c b : ℝ) (hc : c ∈ Icc (599/100 : ℝ) 6)
    (hcT : Tendsto (fun n => (P n).c) atTop (𝓝 c))
    (hbT : Tendsto (fun n => (P n).b) atTop (𝓝 b))
    (A D : ℝ → ℝ) (hA : Continuous A) (hD : Continuous D)
    (hAI : ∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1)
    (hTA : TendstoUniformlyOn H A atTop (Icc 0 R))
    (hTD : TendstoUniformlyOn (fun n => deriv (H n)) D atTop (Icc 0 R)) :
    ∀ r ∈ Ioo 0 R, A r < 1 → HasDerivAt A (D r) r ∧ HasDerivAt D
      (-11/r*D r-radialAmplitudePotential c b A r*A r) r := by
  intro r hr hAr
  let q := (A r+1)/2
  let U := Ioo 0 R ∩ {t | A t < q}
  have hq0 : 0 ≤ q := by
    have h := (hAI r ⟨hr.1.le,hr.2.le⟩).1
    dsimp [q]
    linarith
  have hq1 : q < 1 := by dsimp [q] <;> linarith
  have hU : IsOpen U := isOpen_Ioo.inter (hA.isOpen_preimage _ isOpen_Iio)
  have hru : r ∈ U := ⟨hr,by dsimp [q] <;> linarith⟩
  exact radial_inner_limit_free_equation_on R P hR H hH hp c b hc hcT hbT A D hA hD hAI hTA hTD
    U hU (fun _ ht => ht.1) q hq0 hq1 (fun _ ht => ht.2.le) r hru

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialNoReturn
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A positive limiting free amplitude cannot leave and then return to its unit plateau. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_subunit_no_return (R : ℝ) (A D V : ℝ → ℝ) (hA : Continuous A)
    (hAI : ∀ r ∈ Icc 0 R, A r ∈ Ioc 0 1)
    (hAD : ∀ r ∈ Ioo 0 R, HasDerivAt A (D r) r)
    (hDE : ∀ r ∈ Ioo 0 R, A r < 1 → HasDerivAt D (-11/r*D r-V r*A r) r)
    (hV : ∀ r ∈ Ioo 0 R, 0 < V r)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ R)
    (hAa : A a=1) (hAb : A b=1) : ∀ r ∈ Icc a b, A r=1 := by
  intro r hr
  have hrR : r ∈ Icc 0 R := ⟨ha.trans hr.1,hr.2.trans hb⟩
  by_contra hne
  have hr1 : A r < 1 := lt_of_le_of_ne (hAI r hrR).2 hne
  obtain ⟨c,hc,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hA.continuousOn
  have hc1 : A c < 1 := (hmin hr).trans_lt hr1
  have hac : a < c := lt_of_le_of_ne hc.1 (by intro he; subst c; linarith)
  have hcb : c < b := lt_of_le_of_ne hc.2 (by intro he; subst c; linarith)
  have hcR : c ∈ Ioo 0 R := ⟨ha.trans_lt hac,hcb.trans_le hb⟩
  have hlocal : IsLocalMin A c := hmin.isLocalMin (Icc_mem_nhds hac hcb)
  have hD0 : D c=0 := by rw [← (hAD c hcR).deriv]; exact hlocal.deriv_eq_zero
  have he : deriv A =ᶠ[𝓝 c] D := by
    filter_upwards [Ioo_mem_nhds hcR.1 hcR.2] with t ht
    exact (hAD t ht).deriv
  have hsecond := radial_local_min_second_nonneg A c hA.continuousAt hlocal
  rw [he.deriv_eq,(hDE c hcR hc1).deriv,hD0] at hsecond
  have hprod := mul_pos (hV c hcR) (hAI c ⟨hcR.1.le,hcR.2.le⟩).1
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTransition
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The limiting amplitude has one plateau and one nonunit exterior component. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_limit_single_transition (R r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (A D V : ℝ → ℝ) (hA : Continuous A)
    (hAI : ∀ r ∈ Icc 0 R, A r ∈ Ioc 0 1)
    (hAD : ∀ r ∈ Ioo 0 R, HasDerivAt A (D r) r)
    (hDE : ∀ r ∈ Ioo 0 R, A r < 1 → HasDerivAt D (-11/r*D r-V r*A r) r)
    (hV : ∀ r ∈ Ioo 0 R, 0 < V r)
    (hcore : EqOn A (fun _ => 1) (Icc 0 r₀)) (hAR : A R < 1) :
    ∃ ρ ∈ Ico r₀ R, EqOn A (fun _ => 1) (Icc 0 ρ) ∧
      (∀ r ∈ Ioc ρ R, A r < 1) ∧ D ρ=0 := by
  let S := Icc 0 R ∩ A ⁻¹' {1}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hA)
  have hr₀S : r₀ ∈ S := ⟨⟨hr₀.le,hr₀R.le⟩,hcore ⟨hr₀.le,le_rfl⟩⟩
  obtain ⟨ρ,hρ⟩ := hS.exists_isGreatest ⟨r₀,hr₀S⟩
  have hρR : ρ < R := lt_of_le_of_ne hρ.1.1.2 (by
    intro he
    have h := hρ.1.2
    change A ρ=1 at h
    rw [he] at h
    linarith)
  have hr₀ρ : r₀ ≤ ρ := hρ.2 hr₀S
  have hρ0 : 0 < ρ := hr₀.trans_le hr₀ρ
  have hρA : A ρ=1 := hρ.1.2
  refine ⟨ρ,⟨hr₀ρ,hρR⟩,?_,?_,?_⟩
  · exact radial_subunit_no_return R A D V hA hAI hAD hDE hV 0 ρ le_rfl hρ0 hρR.le
      (hcore ⟨le_rfl,hr₀.le⟩) hρA
  · intro r hr
    have hrR : r ∈ Icc 0 R := ⟨hρ0.le.trans hr.1.le,hr.2⟩
    apply lt_of_le_of_ne (hAI r hrR).2
    intro he
    have hrS : r ∈ S := ⟨hrR,he⟩
    exact hr.1.not_ge (hρ.2 hrS)
  · have hm : IsLocalMax A ρ := by
      filter_upwards [Ioo_mem_nhds hρ0 hρR] with r hr
      show A r ≤ A ρ
      rw [hρA]
      exact (hAI r ⟨hr.1.le,hr.2.le⟩).2
    rw [← (hAD ρ ⟨hρ0,hρR⟩).deriv]
    exact hm.deriv_eq_zero

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoreShape
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual large-power inner profiles limit to one plateau and one decreasing free tail. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_coupled_core_shape (R : ℝ) (P : ℕ → RadialInnerData)
    (hR : ∀ n, (P n).R=R) (H : ℕ → ℝ → ℝ)
    (hH : ∀ n, RadialInnerOutputSpec (P n).p R (P n).lo (P n).c (P n).b (H n) (H n))
    (hp : Tendsto (fun n => (P n).p) atTop atTop)
    (c b h₀ : ℝ) (hc : c ∈ Icc (599/100 : ℝ) 6) (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (hcT : Tendsto (fun n => (P n).c) atTop (𝓝 c))
    (hbT : Tendsto (fun n => (P n).b) atTop (𝓝 b))
    (hloT : Tendsto (fun n => (P n).lo) atTop (𝓝 h₀)) (hlo1 : h₀ < 1) :
    ∃ A D : ℝ → ℝ, Continuous A ∧ Continuous D ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ TendstoUniformlyOn (fun n => H (φ n)) A atTop (Icc 0 R) ∧
      TendstoUniformlyOn (fun n => deriv (H (φ n))) D atTop (Icc 0 R) ∧
      A R=h₀ ∧ ∃ ρ ∈ Ico (R-7/10000) R,
        EqOn A (fun _ => 1) (Icc 0 ρ) ∧ D ρ=0 ∧
        (∀ r ∈ Ioc ρ R, A r < 1) ∧ StrictAntiOn A (Icc ρ R) ∧
        (∀ r ∈ Ioo ρ R, HasDerivAt A (D r) r ∧ HasDerivAt D
          (-11/r*D r-radialAmplitudePotential c b A r*A r) r) := by
  obtain ⟨A,D,hA,hD,φ,hφ,hTA,hTD,hAD,hD0,hcore,hBounds⟩ :=
    radial_coupled_core_subsequence R P hR H hH hp
  have hR1 : 1 ≤ R := by simpa only [hR 0] using (P 0).hR
  have hR2 : R^2 ≤ 11 := by simpa only [hR 0] using (P 0).hR2
  have hAR : A R=h₀ := by
    have hleft := hTA.tendsto_at (show R ∈ Icc 0 R from ⟨by linarith,le_rfl⟩)
    have hright := hloT.comp hφ.tendsto_atTop
    have heq : (fun n => H (φ n) R)=(fun n => (P (φ n)).lo) :=
      funext (fun n => (hH (φ n)).2.2.1)
    change Tendsto (fun n => (P (φ n)).lo) atTop (𝓝 h₀) at hright
    rw [← heq] at hright
    exact tendsto_nhds_unique hleft hright
  let V := radialAmplitudePotential c b A
  have hAI : ∀ r ∈ Icc 0 R, A r ∈ Ioc 0 1 := by
    intro r hr
    have h := (hBounds r hr).1
    exact ⟨lt_of_lt_of_le (by norm_num) h.1,h.2⟩
  have hV : ∀ r ∈ Ioo 0 R, 0 < V r := by
    intro r hr
    have h := radialAmplitudePotential_bounds c b R hc hb hR2 A hA
      (fun t ht => (hBounds t ht).1) r ⟨hr.1.le,hr.2.le⟩
    exact lt_of_lt_of_le (by norm_num) h.1
  have hFree := radial_inner_limit_free_equation R (fun n => P (φ n)) (fun n => hR (φ n))
    (fun n => H (φ n)) (fun n => hH (φ n)) (hp.comp hφ.tendsto_atTop)
    c b hc (hcT.comp hφ.tendsto_atTop) (hbT.comp hφ.tendsto_atTop)
    A D hA hD (fun r hr => (hBounds r hr).1) hTA hTD
  obtain ⟨ρ,hρ,hplat,hsub,hDρ⟩ := radial_limit_single_transition R (R-7/10000)
    (by linarith) (by linarith) A D V hA hAI hAD
    (fun r hr hlt => (hFree r hr hlt).2) hV hcore (by rw [hAR]; exact hlo1)
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have htail := radial_free_tail_decreasing ρ R hρ0 hρ.2 A D V hA hD
    (fun r hr => (hAI r ⟨by linarith [hr.1],hr.2.le⟩).1)
    (fun r hr => hV r ⟨by linarith [hr.1],hr.2⟩)
    (fun r hr => hAD r ⟨by linarith [hr.1],hr.2⟩)
    (fun r hr => (hFree r ⟨by linarith [hr.1],hr.2⟩ (hsub r ⟨hr.1,hr.2.le⟩)).2) hDρ
  refine ⟨A,D,hA,hD,φ,hφ,hTA,hTD,hAR,ρ,hρ,hplat,hDρ,hsub,htail.2,?_⟩
  intro r hr
  exact hFree r ⟨by linarith [hr.1],hr.2⟩ (hsub r ⟨hr.1,hr.2.le⟩)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoreIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual large-power inner profiles converge along subsequences to the prescribed free tail. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_coupled_identified_subsequence (R l b : ℝ)
    (hRlow : (3+7/10000 : ℝ) ≤ R) (hRu : R ≤ (10/3 : ℝ))
    (hl : (3 : ℝ) ≤ l) (hlR : l ≤ R) (hlwidth : R-l ≤ (1/1000 : ℝ))
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (F G : ℝ → ℂ) (hFc : Continuous F) (hGc : Continuous G)
    (hFI : ∀ r ∈ Icc l R, F r=1+∫ t in l..r, G t)
    (hGI : ∀ r ∈ Icc l R, G r=∫ t in l..r,
      -radialFreeCoefficient t*G t-(b : ℂ)*F t)
    (hB : ∀ r ∈ Icc l R, ‖F r‖ ≤ 2 ∧ ‖G r‖ ≤ 2) (hmod1 : ‖F R‖ < 1)
    (P : ℕ → RadialInnerData) (hR : ∀ n, (P n).R=R) (H : ℕ → ℝ → ℝ)
    (hH : ∀ n, RadialInnerOutputSpec (P n).p R (P n).lo (P n).c (P n).b (H n) (H n))
    (hp : Tendsto (fun n => (P n).p) atTop atTop)
    (hcT : Tendsto (fun n => (P n).c) atTop (𝓝 6))
    (hbT : Tendsto (fun n => (P n).b) atTop (𝓝 b))
    (hloT : Tendsto (fun n => (P n).lo) atTop (𝓝 ‖F R‖)) :
    ∃ A D : ℝ → ℝ, Continuous A ∧ Continuous D ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ TendstoUniformlyOn (fun n => H (φ n)) A atTop (Icc 0 R) ∧
      TendstoUniformlyOn (fun n => deriv (H (φ n))) D atTop (Icc 0 R) ∧
      EqOn A (fun _ => 1) (Icc 0 l) ∧ D l=0 ∧
      EqOn A (fun r => ‖F r‖) (Icc l R) := by
  obtain ⟨A,D,hA,hD,φ,hφ,hTA,hTD,hAR,ρ,hρ,hcore,hDρ,hsub,hanti,hfree⟩ :=
    radial_coupled_core_shape R P hR H hH hp 6 b ‖F R‖ (by norm_num) hb hcT hbT hloT hmod1
  have hρ0 : (3 : ℝ) ≤ ρ := by linarith [hρ.1]
  have hρwidth : R-ρ ≤ (1/1000 : ℝ) := by linarith [hρ.1]
  have hAP : ∀ r ∈ Icc 0 R, 0 < A r := by
    intro r hr
    have hlow : (999/1000 : ℝ) ≤ A r := ge_of_tendsto' (hTA.tendsto_at hr) (fun n =>
      (P (φ n)).lo_lower.trans ((hH (φ n)).2.2.2.2.1 r hr).1.1)
    linarith
  have heq : ρ=l := radial_core_radius_identification R ρ l b hρ0 hl hρ.2 hlR hRu hρwidth
    hlwidth hb A D hA hD hAP hcore hDρ (fun r hr => (hfree r hr).1)
    (fun r hr => (hfree r hr).2) F G hFc hGc hFI hGI hB hAR
  subst ρ
  obtain ⟨F₀,G₀,hF₀c,hG₀c,hF₀I,hG₀I,_,hF₀norm⟩ := radial_core_free_integral R l b hρ0 hρ.2
    hRu hρwidth hb A D hA hD hAP hcore hDρ
    (fun r hr => (hfree r hr).1) (fun r hr => (hfree r hr).2)
  have hX₀ := radial_free_components_state b l R (by linarith) F₀ G₀ hF₀c hG₀c 1 0
    hF₀I (by simpa only [zero_add] using hG₀I)
  have hX := radial_free_components_state b l R (by linarith) F G hFc hGc 1 0
    hFI (by simpa only [zero_add] using hGI)
  have huniq := radial_free_integral_unique b l R hb hl hRu hlR hlwidth
    (fun r => (F₀ r,G₀ r)) (fun r => (F r,G r)) (hF₀c.prodMk hG₀c) (hFc.prodMk hGc) hX₀ hX
  refine ⟨A,D,hA,hD,φ,hφ,hTA,hTD,hcore,hDρ,?_⟩
  intro r hr
  have hpoint : F₀ r=F r := congrArg Prod.fst (huniq hr)
  exact (hF₀norm r hr).symm.trans (congrArg norm hpoint)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoreConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Full C1 convergence of the actual inner amplitudes from uniqueness of all subsequential limits. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_coupled_C1_core_convergence (R l b : ℝ)
    (hRlow : (3+7/10000 : ℝ) ≤ R) (hRu : R ≤ (10/3 : ℝ))
    (hl : (3 : ℝ) ≤ l) (hlR : l ≤ R) (hlwidth : R-l ≤ (1/1000 : ℝ))
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (F G : ℝ → ℂ) (hFc : Continuous F) (hGc : Continuous G)
    (hFI : ∀ r ∈ Icc l R, F r=1+∫ t in l..r, G t)
    (hGI : ∀ r ∈ Icc l R, G r=∫ t in l..r,
      -radialFreeCoefficient t*G t-(b : ℂ)*F t)
    (hB : ∀ r ∈ Icc l R, ‖F r‖ ≤ 2 ∧ ‖G r‖ ≤ 2) (hmod1 : ‖F R‖ < 1)
    (P : ℕ → RadialInnerData) (hR : ∀ n, (P n).R=R) (H : ℕ → ℝ → ℝ)
    (hH : ∀ n, RadialInnerOutputSpec (P n).p R (P n).lo (P n).c (P n).b (H n) (H n))
    (hp : Tendsto (fun n => (P n).p) atTop atTop)
    (hcT : Tendsto (fun n => (P n).c) atTop (𝓝 6))
    (hbT : Tendsto (fun n => (P n).b) atTop (𝓝 b))
    (hloT : Tendsto (fun n => (P n).lo) atTop (𝓝 ‖F R‖)) :
    ∃ A D : ℝ → ℝ, Continuous A ∧ Continuous D ∧
      TendstoUniformlyOn H A atTop (Icc 0 R) ∧
      TendstoUniformlyOn (fun n => deriv (H n)) D atTop (Icc 0 R) ∧
      EqOn A (fun _ => 1) (Icc 0 l) ∧ D l=0 ∧
      EqOn A (fun r => ‖F r‖) (Icc l R) := by
  obtain ⟨A,D,hA,hD,φ,hφ,hTA,hTD,hcore,hDl,htail⟩ :=
    radial_coupled_identified_subsequence R l b hRlow hRu hl hlR hlwidth hb F G hFc hGc hFI hGI hB hmod1
      P hR H hH hp hcT hbT hloT
  have hAD : ∀ r ∈ Ioo 0 R, HasDerivAt A (D r) r := by
    intro r hr
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hTD.mono Ioo_subset_Icc_self)
      (Eventually.of_forall (fun n t _ => ((hH (φ n)).1 t).hasDerivAt))
      (fun t ht => hTA.tendsto_at ⟨ht.1.le,ht.2.le⟩) hr
  have hsub : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ,
      TendstoUniformlyOn (fun n => H (ns (ms n))) A atTop (Icc 0 R) ∧
      TendstoUniformlyOn (fun n => deriv (H (ns (ms n)))) D atTop (Icc 0 R) := by
    intro ns hns
    obtain ⟨A',D',hA',hD',ψ,hψ,hTA',hTD',hcore',_,htail'⟩ :=
      radial_coupled_identified_subsequence R l b hRlow hRu hl hlR hlwidth hb F G hFc hGc hFI hGI hB hmod1
        (fun n => P (ns n)) (fun n => hR (ns n)) (fun n => H (ns n)) (fun n => hH (ns n))
        (hp.comp hns) (hcT.comp hns) (hbT.comp hns) (hloT.comp hns)
    have hAA : EqOn A' A (Icc 0 R) := by
      intro r hr
      by_cases hrl : r ≤ l
      · exact (hcore' ⟨hr.1,hrl⟩).trans (hcore ⟨hr.1,hrl⟩).symm
      · exact (htail' ⟨(not_le.mp hrl).le,hr.2⟩).trans (htail ⟨(not_le.mp hrl).le,hr.2⟩).symm
    have hA'D' : ∀ r ∈ Ioo 0 R, HasDerivAt A' (D' r) r := by
      intro r hr
      exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hTD'.mono Ioo_subset_Icc_self)
        (Eventually.of_forall (fun n t _ => ((hH (ns (ψ n))).1 t).hasDerivAt))
        (fun t ht => hTA'.tendsto_at ⟨ht.1.le,ht.2.le⟩) hr
    have hDD := radial_derivative_limit_unique R (by linarith) A' A D' D hD' hD hAA hA'D' hAD
    exact ⟨ψ,hTA'.congr_right hAA,hTD'.congr_right hDD⟩
  refine ⟨A,D,hA,hD,?_,?_,hcore,hDl,htail⟩
  · exact radial_uniform_limit_of_subsequences H A (fun ns hns => by
      obtain ⟨ms,hms,_⟩ := hsub ns hns
      exact ⟨ms,hms⟩)
  · exact radial_uniform_limit_of_subsequences (fun n => deriv (H n)) D (fun ns hns => by
      obtain ⟨ms,_,hms⟩ := hsub ns hns
      exact ⟨ms,hms⟩)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeSubunit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual free tail is strictly subunit immediately after its initial radius. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_free_modulus_lt_one (b l u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hl : (3 : ℝ) ≤ l)
    (hu : u ≤ (10/3 : ℝ)) (hlu : l ≤ u) (hwidth : u-l ≤ (1/1000 : ℝ))
    (F G : ℝ → ℂ) (hFc : Continuous F) (hGc : Continuous G)
    (hF : ∀ r ∈ Icc l u, F r=1+∫ t in l..r, G t)
    (hG : ∀ r ∈ Icc l u, G r=∫ t in l..r, -radialFreeCoefficient t*G t-(b : ℂ)*F t)
    (hB : ∀ r ∈ Icc l u, ‖F r‖ ≤ 2 ∧ ‖G r‖ ≤ 2) :
    ∀ r ∈ Ioc l u, ‖F r‖ < 1 := by
  intro r hr
  have ht := (radial_free_taylor b l u hb hl hu hlu hwidth F G hFc hGc hF hG hB r ⟨hr.1.le,hr.2⟩).2
  have hδ : 0 < r-l := sub_pos.mpr hr.1
  have hδu : r-l ≤ (1/1000 : ℝ) := by linarith [hr.2]
  have hδsq : (r-l)^2 ≤ (1/1000 : ℝ)^2 := pow_le_pow_left₀ hδ.le hδu 2
  have hprod := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg (r-l))
  have hbase : 0 ≤ 1-b/2*(r-l)^2 := by nlinarith
  have heq : F r-((1-b/2*(r-l)^2 : ℝ) : ℂ)=
      F r-1+(b : ℂ)/2*((r-l : ℝ) : ℂ)^2 := by push_cast <;> ring
  have hn := norm_sub_norm_le (F r) (((1-b/2*(r-l)^2 : ℝ) : ℂ))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hbase,heq] at hn
  have hbδ := mul_le_mul_of_nonneg_right hb.1 (sq_nonneg (r-l))
  nlinarith [sq_pos_of_pos hδ]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the actual complex amplitude-phase jets. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_polar_jet_uniform (R : ℝ) (H J v φ : ℕ → ℝ → ℝ) (A D w ψ : ℝ → ℝ)
    (hA : Continuous A) (hD : Continuous D) (hw : ContinuousOn w (Icc 0 R)) (hψ : Continuous ψ)
    (hH : TendstoUniformlyOn H A atTop (Icc 0 R))
    (hJ : TendstoUniformlyOn J D atTop (Icc 0 R))
    (hv : TendstoUniformlyOn v w atTop (Icc 0 R))
    (hφ : TendstoUniformlyOn φ ψ atTop (Icc 0 R)) :
    TendstoUniformlyOn (fun n => radialPolar (H n) (φ n)) (radialPolar A ψ) atTop (Icc 0 R) ∧
    TendstoUniformlyOn (fun n => radialPolarSlope (H n) (J n) (v n) (φ n))
      (radialPolarSlope A D w ψ) atTop (Icc 0 R) := by
  have he := radial_uniform_phase_exp φ ψ hφ
  have hEc : Continuous (fun r => Complex.exp (Complex.I*(ψ r : ℂ))) := by fun_prop
  have hAc : Continuous (fun r => (A r : ℂ)) := Complex.continuous_ofReal.comp hA
  have hDc : Continuous (fun r => (D r : ℂ)) := Complex.continuous_ofReal.comp hD
  have hwc : ContinuousOn (fun r => (w r : ℂ)) (Icc 0 R) := Complex.continuous_ofReal.comp_continuousOn hw
  have hI : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℝ => Complex.I) (fun _ => Complex.I)
      atTop (Icc 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => Eventually.of_forall (fun _ _ _ => by simpa only [dist_self] using hε)
  have hIA := radial_uniform_complex_product R _ _ _ _ hI (radial_uniform_ofReal H A hH)
    continuousOn_const hAc.continuousOn
  have hIAw := radial_uniform_complex_product R _ _ _ _ hIA (radial_uniform_ofReal v w hv)
    (continuous_const.mul hAc).continuousOn hwc
  exact ⟨radial_uniform_complex_product R _ _ _ _ (radial_uniform_ofReal H A hH) he
      hAc.continuousOn hEc.continuousOn,
    radial_uniform_complex_product R _ _ _ _ ((radial_uniform_ofReal J D hJ).add hIAw) he
      (hDc.continuousOn.add ((continuous_const.mul hAc).continuousOn.mul hwc)) hEc.continuousOn⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialReconstructionConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! C1 convergence of the genuine reconstructed inner profiles, including the origin. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_reconstruction_C1_convergence (R : ℝ) (hR : 0 ≤ R)
    (c : ℕ → ℝ) (c₀ : ℝ) (hc : ∀ n, c n ∈ Icc (599/100 : ℝ) 6)
    (hcT : Tendsto c atTop (𝓝 c₀))
    (H : ℕ → ℝ → ℝ) (A D : ℝ → ℝ) (hH : ∀ n, Differentiable ℝ (H n))
    (hA : Continuous A) (hD : Continuous D)
    (hHI : ∀ n r, r ∈ Icc 0 R → H n r ∈ Icc (999/1000 : ℝ) 1)
    (hTA : TendstoUniformlyOn H A atTop (Icc 0 R))
    (hTD : TendstoUniformlyOn (fun n => deriv (H n)) D atTop (Icc 0 R)) :
    TendstoUniformlyOn
      (fun n => radialPolar (H n) (radialPhase (c n) (radialClampedAmplitude R (H n))))
      (radialPolar A (radialPhase c₀ (radialClampedAmplitude R A))) atTop (Icc 0 R) ∧
    TendstoUniformlyOn
      (fun n => deriv (radialPolar (H n) (radialPhase (c n) (radialClampedAmplitude R (H n)))))
      (radialPolarSlope A D (radialPhaseSpeed c₀ A)
        (radialPhase c₀ (radialClampedAmplitude R A))) atTop (Icc 0 R) := by
  have hAI : ∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1 := by
    intro r hr
    exact ⟨ge_of_tendsto' (hTA.tendsto_at hr) (fun n => (hHI n r hr).1),
      le_of_tendsto' (hTA.tendsto_at hr) (fun n => (hHI n r hr).2)⟩
  have hAz : ∀ r, radialClampedAmplitude R A r ≠ 0 := fun r =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (hAI _ (radialClamp_mem R r hR)).1)
  have hHc : ∀ n, Continuous (H n) := fun n => (hH n).continuous
  have hHnz (n : ℕ) : ∀ r, radialClampedAmplitude R (H n) r ≠ 0 := fun r =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (hHI n _ (radialClamp_mem R r hR)).1)
  have hφ := radial_phase_clamped_uniform R hR c c₀ hc hcT H A hHc hA hHI hAI hTA
  have hv := radial_phase_speed_uniform R c c₀ hc hcT H A hHc hA hHI hAI hTA
  have hψ : Continuous (radialPhase c₀ (radialClampedAmplitude R A)) :=
    (radialPhase_differentiable c₀ _ (radialClampedAmplitude_continuous R A hA) hAz).continuous
  have hw := radial_phase_speed_continuousOn c₀ R A hR hA
    (fun r hr => ne_of_gt (lt_of_lt_of_le (by norm_num) (hAI r hr).1))
  obtain ⟨hQ,hJ⟩ := radial_polar_jet_uniform R H (fun n => deriv (H n))
    (fun n => radialPhaseSpeed (c n) (H n))
    (fun n => radialPhase (c n) (radialClampedAmplitude R (H n)))
    A D (radialPhaseSpeed c₀ A) (radialPhase c₀ (radialClampedAmplitude R A))
    hA hD hw hψ hTA hTD hv hφ
  refine ⟨hQ,hJ.congr (Eventually.of_forall (fun n r hr => ?_))⟩
  have hPh := radialPhase_differentiable (c n) _
    (radialClampedAmplitude_continuous R (H n) (hHc n)) (hHnz n)
  have hDPh := (radialPhase_hasDerivAt (c n) _
    (radialClampedAmplitude_continuous R (H n) (hHc n)) (hHnz n) r).deriv
  rw [radialVelocity_clamped_eq (c n) R (H n) r hr] at hDPh
  have hd := (radialPolar_hasDerivAt (H n) _ (hH n) hPh r).deriv
  rw [hd,hDPh]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoupledComplexParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual complex inner boundary jet at a fixed power. -/

open Set Filter
namespace DefocusingNLS

theorem radial_coupled_polar_deriv (P : RadialInnerData) (H : ℝ → ℝ)
    (hH : RadialInnerOutputSpec P.p P.R P.lo P.c P.b H H) (r : ℝ) (hr : r ∈ Icc 0 P.R) :
    deriv (radialPolar H (radialPhase P.c (radialClampedAmplitude P.R H))) r=
      radialPolarSlope H (deriv H) (radialPhaseSpeed P.c H)
        (radialPhase P.c (radialClampedAmplitude P.R H)) r := by
  have hC := radialClampedAmplitude_continuous P.R H hH.1.continuous
  have hn : ∀ t, radialClampedAmplitude P.R H t ≠ 0 := by
    intro t
    have hi := (hH.2.2.2.2.1 (radialClamp P.R t)
      (radialClamp_mem P.R t (by linarith [P.hR]))).1.1
    change H (radialClamp P.R t) ≠ 0
    linarith [P.lo_lower]
  have hph := radialPhase_differentiable P.c _ hC hn
  have hdph := (radialPhase_hasDerivAt P.c _ hC hn r).deriv
  rw [radialVelocity_clamped_eq P.c P.R H r hr] at hdph
  rw [(radialPolar_hasDerivAt H _ hH.1 hph r).deriv,hdph]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerShootingFamily
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The canonical nonlinear inner family and its continuous complex boundary map. -/

open Set Filter
namespace DefocusingNLS

theorem radialShootingInnerData_p (n : ℕ) (w : RadialShootingDisk) :
    (radialShootingInnerData n w).p=2*(n+radialInnerShootingThreshold)+1 :=
  (Classical.choose_spec (radialInnerShootingData_exists n w)).1

theorem radialShootingInnerData_R (n : ℕ) (w : RadialShootingDisk) :
    (radialShootingInnerData n w).R=innerBoundaryRadius :=
  (Classical.choose_spec (radialInnerShootingData_exists n w)).2.1

theorem radialShootingInnerData_lo (n : ℕ) (w : RadialShootingDisk) :
    (radialShootingInnerData n w).lo=‖(radialFreeInnerJet w innerBoundaryRadius).1‖ :=
  (Classical.choose_spec (radialInnerShootingData_exists n w)).2.2.1

theorem radialShootingInnerData_c (n : ℕ) (w : RadialShootingDisk) :
    (radialShootingInnerData n w).c=6-1/((n+radialInnerShootingThreshold : ℕ) : ℝ) :=
  (Classical.choose_spec (radialInnerShootingData_exists n w)).2.2.2.1

theorem radialShootingInnerData_b (n : ℕ) (w : RadialShootingDisk) :
    (radialShootingInnerData n w).b=radialShootingB w :=
  (Classical.choose_spec (radialInnerShootingData_exists n w)).2.2.2.2

theorem radialShootingInnerAmplitude_spec (n : ℕ) (w : RadialShootingDisk) :
    let P := radialShootingInnerData n w
    let H := radialShootingInnerAmplitude n w
    RadialInnerOutputSpec P.p P.R P.lo P.c P.b H H :=
  Classical.choose_spec (exists_radial_coupled_profile (radialShootingInnerData n w))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerShootingLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the actual nonlinear inner boundary jet on the shooting disk. -/

open Set Filter
namespace DefocusingNLS

theorem innerBoundaryRadius_lower : (3+7/10000 : ℝ) ≤ innerBoundaryRadius := by
  have hz : (27/10 : ℝ) ≤ (ProfileCertificate.centerZ : ℝ) := by
    norm_num [ProfileCertificate.centerZ]
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (ProfileCertificate.centerZ : ℝ) by linarith)
  have hs := Real.sqrt_nonneg (ProfileCertificate.centerZ : ℝ)
  have hl : (8/5 : ℝ) ≤ Real.sqrt (ProfileCertificate.centerZ : ℝ) := by nlinarith
  unfold innerBoundaryRadius
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeMatchingWronskian
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact free logarithmic mismatch at the fixed matching radius. -/

open Set MeasureTheory Filter
namespace DefocusingNLS

theorem radialFreeInner_boundary_ne_zero (w : RadialShootingDisk) :
    (radialFreeInnerJet w innerBoundaryRadius).1 ≠ 0 := by
  apply norm_pos_iff.mp
  have h := (radialFreeInnerJet_spec w).2.2.2.2.1
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual physical inner and outer boundary values and derivatives agree. -/

open Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialPhysicalExterior_hasDerivAt (ν : ℂ) (n : ℕ) (Z : ℝ → ℂ × ℂ)
    (r : ℝ) (hr : 0 < r)
    (hZ : HasDerivAt Z (radialExteriorODEField ν n (Real.log r) (Z (Real.log r))) (Real.log r)) :
    HasDerivAt (radialPhysicalExterior ν Z) (radialPhysicalExteriorSlope ν Z r) r := by
  have hlog := Real.hasDerivAt_log hr.ne'
  have he := (hlog.ofReal_comp.const_mul ν).cexp
  have hz₀ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (Real.log r) hZ
  change HasDerivAt (fun t => (Z t).1) (Z (Real.log r)).2 (Real.log r) at hz₀
  have hz : HasDerivAt (fun t => (Z (Real.log t)).1)
      ((Z (Real.log r)).2*r⁻¹) r := by
    simpa only [Function.comp_def,Complex.real_smul,mul_comm] using! hz₀.scomp r hlog
  refine (he.mul hz).congr_deriv (Eq.symm ?_)
  · simp only [radialPhysicalExteriorSlope]
    push_cast
    ring

theorem radialShootingExteriorProfile_ne_zero (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (r : ℝ) (hr : innerBoundaryRadius ≤ r) : radialShootingExteriorProfile n z r ≠ 0 := by
  apply mul_ne_zero (Complex.exp_ne_zero _)
  exact ((radialExteriorCanonical_spec hX).2.2 (Real.log r)
    (Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) hr)).1

theorem radialShootingExteriorProfile_differentiableAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (r : ℝ) (hr : innerBoundaryRadius ≤ r) :
    DifferentiableAt ℝ (radialShootingExteriorProfile n z) r := by
  exact (radialPhysicalExterior_hasDerivAt _ _ _ r (by linarith [innerBoundaryRadius_bounds.1])
    ((radialExteriorCanonical_spec hX).2.2 (Real.log r)
      (Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) hr)).2).differentiableAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolarEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Scalar real and imaginary balances imply the stationary complex radial equation. -/

namespace DefocusingNLS

theorem radialPolar_stationary_of_balances (A φ : ℝ → ℝ) (hA : Differentiable ℝ A)
    (hφ : Differentiable ℝ φ) (r a b P : ℝ)
    (hDA : DifferentiableAt ℝ (deriv A) r) (hDφ : DifferentiableAt ℝ (deriv φ) r)
    (hRe : deriv (deriv A) r+11/r*deriv A r-A r*(deriv φ r)^2-
      r/2*A r*deriv φ r+b*A r=P*A r)
    (hIm : 2*deriv A r*deriv φ r+A r*deriv (deriv φ) r+
      11/r*A r*deriv φ r+r/2*deriv A r+a*A r=0) :
    deriv (deriv (radialPolar A φ)) r+(11/r : ℝ)*deriv (radialPolar A φ) r+
      Complex.I*((r/2 : ℝ)*deriv (radialPolar A φ) r+(a : ℂ)*radialPolar A φ r)+
        (b : ℂ)*radialPolar A φ r=(P : ℂ)*radialPolar A φ r := by
  rw [radialPolar_second_derivative A φ hA hφ r hDA hDφ,
    (radialPolar_hasDerivAt A φ hA hφ r).deriv]
  unfold radialPolar
  have hReC := congrArg (fun x : ℝ => (x : ℂ)) hRe
  have hImC := congrArg (fun x : ℝ => (x : ℂ)) hIm
  push_cast at hReC hImC ⊢
  linear_combination Complex.exp (Complex.I*(φ r : ℂ))*hReC+
    Complex.I*Complex.exp (Complex.I*(φ r : ℂ))*hImC+
    ((r : ℂ)/2)*(A r : ℂ)*((deriv φ r : ℝ) : ℂ)*Complex.exp (Complex.I*(φ r : ℂ))*Complex.I_sq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialStationaryReconstruction
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coupled positive inner amplitude reconstructs an actual complex stationary solution. -/

open Set
namespace DefocusingNLS

noncomputable def radialInnerPhase (R a : ℝ) (A : ℝ → ℝ) : ℝ → ℝ :=
  radialPhase (6-2*a) (radialClampedAmplitude R A)

noncomputable def radialInnerComplex (R a : ℝ) (A : ℝ → ℝ) : ℝ → ℂ :=
  radialPolar A (radialInnerPhase R a A)

theorem radialInnerComplex_stationary (p : ℕ) (hp : 1 ≤ p) (R a b : ℝ) (hR : 0 ≤ R)
    (A : ℝ → ℝ) (hA : Differentiable ℝ A)
    (hAP : ∀ r ∈ Icc 0 R, 0 < A r)
    (hDA : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv A) r)
    (hEq : ∀ r ∈ Ioo 0 R, -deriv (deriv A) r-11/r*deriv A r+(A r)^p=
      radialAmplitudePotential (6-2*a) b A r*A r) :
    ∀ r ∈ Ioo 0 R,
      deriv (deriv (radialInnerComplex R a A)) r+
      (11/r : ℝ)*deriv (radialInnerComplex R a A) r+
      Complex.I*((r/2 : ℝ)*deriv (radialInnerComplex R a A) r+
        (a : ℂ)*radialInnerComplex R a A r)+
      (b : ℂ)*radialInnerComplex R a A r=
        ((A r)^(p-1) : ℝ)*radialInnerComplex R a A r := by
  let B := radialClampedAmplitude R A
  let φ := radialInnerPhase R a A
  have hB : Continuous B := radialClampedAmplitude_continuous R A hA.continuous
  have hBP : ∀ t, B t ≠ 0 := by
    intro t
    exact (hAP _ (radialClamp_mem R t hR)).ne'
  have hφ : Differentiable ℝ φ := radialPhase_differentiable (6-2*a) B hB hBP
  intro r hr
  have hrne : r ≠ 0 := hr.1.ne'
  have hrC : r ∈ Icc 0 R := ⟨hr.1.le,hr.2.le⟩
  have hAr : A r ≠ 0 := (hAP r hrC).ne'
  let w := radialVelocity (6-2*a) B r
  let w₁ := 6-2*a-11*radialVelocityRatio (6-2*a) B r-2*w*deriv A r/A r
  have hBr : B r=A r := radialClampedAmplitude_eq R A r hrC
  have hφ₁ : deriv φ r=(w-r/2)/2 := (radialPhase_hasDerivAt (6-2*a) B hB hBP r).deriv
  have hφ₂ : HasDerivAt (deriv φ) ((w₁-1/2)/2) r := by
    have h := radialPhase_deriv_hasDerivAt (6-2*a) (deriv A r) B hB hBP r hrne
      (radialClampedAmplitude_hasDerivAt R A hA r hr)
    change HasDerivAt (deriv (radialPhase (6-2*a) B))
      ((6-2*a-11*radialVelocityRatio (6-2*a) B r-
        2*radialVelocity (6-2*a) B r*deriv A r/A r-1/2)/2) r
    simpa only [hBr] using h
  have hw : w₁=6-2*a-11/r*w-2*w*deriv A r/A r := by
    dsimp only [w₁,w,radialVelocity]
    field_simp [hrne]
  have hV : radialAmplitudePotential (6-2*a) b A r=b+r^2/16-w^2/4 := by
    dsimp only [w]
    rw [radialVelocity_clamped_eq (6-2*a) R A r hrC]
    unfold radialAmplitudePotential radialVelocity
    ring
  have hpow : (A r)^p=(A r)^(p-1)*A r := by
    rw [← pow_succ]
    congr 1
    omega
  have hReal := radialPolar_real_balance (A r) (deriv A r) (deriv (deriv A) r) w r b ((A r)^(p-1)) (by
    have h := hEq r hr
    rwa [hV,hpow] at h)
  have hImag := radialPolar_imag_balance (A r) (deriv A r) w w₁ r a hAr hrne hw
  apply radialPolar_stationary_of_balances A φ hA hφ r a b ((A r)^(p-1)) (hDA r hr)
    hφ₂.differentiableAt
  · rwa [hφ₁]
  · rwa [hφ₁,hφ₂.deriv]

theorem radialInnerComplex_norm (R a : ℝ) (A : ℝ → ℝ) (r : ℝ) (hA : 0 ≤ A r) :
    ‖radialInnerComplex R a A r‖=A r := by
  rw [radialInnerComplex,radialPolar_norm,abs_of_nonneg hA]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingInnerEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The selected shooting profile solves the actual stationary equation on the inner ball. -/

open Set
namespace DefocusingNLS

theorem radialShootingInner_power_pos (n : ℕ) (w : RadialShootingDisk) :
    0 < n+radialInnerShootingThreshold := by
  have h := (radialShootingInnerData n w).hp
  rw [radialShootingInnerData_p] at h
  omega

theorem radialShootingInner_c_eq (n : ℕ) (w : RadialShootingDisk) :
    (radialShootingInnerData n w).c=6-2*radialShootingA n := by
  rw [radialShootingInnerData_c]
  unfold radialShootingA
  field_simp

theorem radialShootingInnerComplex_eq (n : ℕ) (w : RadialShootingDisk) :
    radialShootingInnerComplex n w=
      radialInnerComplex innerBoundaryRadius (radialShootingA n) (radialShootingInnerAmplitude n w) := by
  unfold radialShootingInnerComplex radialInnerComplex radialInnerPhase
  rw [radialShootingInner_c_eq]

theorem radialShootingInner_positive (n : ℕ) (w : RadialShootingDisk) (r : ℝ)
    (hr : r ∈ Icc 0 innerBoundaryRadius) : 0 < radialShootingInnerAmplitude n w r := by
  have hh := (radialShootingInnerAmplitude_spec n w).2.2.2.2.1 r
    (by simpa only [radialShootingInnerData_R] using hr)
  linarith [(radialShootingInnerData n w).lo_lower,hh.1.1]

theorem radialShootingInner_differentiable (n : ℕ) (w : RadialShootingDisk) :
    Differentiable ℝ (radialShootingInnerComplex n w) := by
  have hH := (radialShootingInnerAmplitude_spec n w).1
  have hφ := radialPhase_differentiable (radialShootingInnerData n w).c
    (radialClampedAmplitude innerBoundaryRadius (radialShootingInnerAmplitude n w))
    (radialClampedAmplitude_continuous _ _ hH.continuous)
    (fun r => (radialShootingInner_positive n w _
      (radialClamp_mem innerBoundaryRadius r (by linarith [innerBoundaryRadius_bounds.1]))).ne')
  exact fun r => (radialPolar_hasDerivAt _ _ hH hφ r).differentiableAt

theorem radialShootingInner_norm (n : ℕ) (w : RadialShootingDisk) (r : ℝ)
    (hr : r ∈ Icc 0 innerBoundaryRadius) :
    ‖radialShootingInnerComplex n w r‖=radialShootingInnerAmplitude n w r := by
  rw [radialShootingInnerComplex_eq]
  exact radialInnerComplex_norm _ _ _ _ (radialShootingInner_positive n w r hr).le

theorem radialShootingInner_stationary (n : ℕ) (w : RadialShootingDisk) :
    ∀ r ∈ Ioo 0 innerBoundaryRadius,
      deriv (deriv (radialShootingInnerComplex n w)) r+
        (11/r : ℝ)*deriv (radialShootingInnerComplex n w) r+
        Complex.I*((r/2 : ℝ)*deriv (radialShootingInnerComplex n w) r+
          (radialShootingA n : ℂ)*radialShootingInnerComplex n w r)+
        (radialShootingB w : ℂ)*radialShootingInnerComplex n w r=
      (‖radialShootingInnerComplex n w r‖^(2*(n+radialInnerShootingThreshold)) : ℝ)*
        radialShootingInnerComplex n w r := by
  let P := radialShootingInnerData n w
  have hH := radialShootingInnerAmplitude_spec n w
  have hEq := hH.2.2.2.2.2
  simp only [radialShootingInnerData_R,radialShootingInner_c_eq,radialShootingInnerData_b] at hEq
  have hD := hH.2.1
  simp only [radialShootingInnerData_R] at hD
  have hh := radialInnerComplex_stationary P.p (by have := P.hp; omega)
    innerBoundaryRadius (radialShootingA n) (radialShootingB w)
    (by linarith [innerBoundaryRadius_bounds.1]) (radialShootingInnerAmplitude n w) hH.1
    (radialShootingInner_positive n w) hD hEq
  intro r hr
  rw [radialShootingInner_norm n w r ⟨hr.1.le,hr.2.le⟩,radialShootingInnerComplex_eq]
  simpa only [P,radialShootingInnerData_p,Nat.add_sub_cancel] using hh r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialProfileSplice
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A globally differentiable, nonvanishing radial profile from actual matched boundary data. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedProfile_ne_zero (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (r : ℝ) (hr : 0 ≤ r) : radialMatchedProfile n z r ≠ 0 := by
  unfold radialMatchedProfile
  split_ifs with h
  · have hn := radialShootingInner_norm n (profileMatchingParameter z) r ⟨hr,h⟩
    apply norm_pos_iff.mp
    rw [hn]
    exact radialShootingInner_positive n (profileMatchingParameter z) r ⟨hr,h⟩
  · exact radialShootingExteriorProfile_ne_zero n z hX r (not_le.mp h).le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhysicalScaling
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact odd-power scaling for the physical radial exterior. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingNu_physical (n : ℕ) (z : ProfileMatchingBall) :
    radialShootingNu (n+radialInnerShootingThreshold) z=
      -2*(radialShootingA n : ℂ)+2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ) := by
  unfold radialShootingNu radialShootingQ radialShootingA
  push_cast
  field_simp
  ring

theorem radialShootingA_power (n : ℕ) (w : RadialShootingDisk) :
    2*radialShootingA n*((n+radialInnerShootingThreshold : ℕ) : ℝ)=1 := by
  have hn : ((n+radialInnerShootingThreshold : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (radialShootingInner_power_pos n w))
  unfold radialShootingA
  field_simp

theorem radialPhysicalFactor_oddPower (k : ℕ) (hk : 0 < k) (b r : ℝ) (hr : 0 < r) (f : ℂ) :
    oddPowerNonlinearity k (Complex.exp ((-1/(k : ℂ)+2*Complex.I*(b : ℂ))*(Real.log r : ℂ))*f)=
      Complex.exp ((-1/(k : ℂ)+2*Complex.I*(b : ℂ))*(Real.log r : ℂ))/(r : ℂ)^2*
        oddPowerNonlinearity k f := by
  rw [oddPowerNonlinearity_eq,oddPowerNonlinearity_eq,norm_mul,mul_pow,
    radialPhysicalFactor_norm_power k hk b r hr]
  push_cast
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhysicalJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The logarithmic exterior equation transforms into the actual radial stationary equation. -/

namespace DefocusingNLS

noncomputable def radialPhysicalJet (ν : ℂ) (Z : ℝ → ℂ × ℂ) (r : ℝ) : ℂ × ℂ :=
  (radialPhysicalExterior ν Z r,radialPhysicalExteriorSlope ν Z r)

theorem radialPhysicalJet_hasDerivAt (k : ℕ) (hk : 0 < k) (b r : ℝ) (hr : 0 < r)
    (Z : ℝ → ℂ × ℂ)
    (hZ : HasDerivAt Z
      (radialExteriorODEField (-1/(k : ℂ)+2*Complex.I*(b : ℂ)) k (Real.log r) (Z (Real.log r))) (Real.log r)) :
    let ν := -1/(k : ℂ)+2*Complex.I*(b : ℂ)
    let W := radialPhysicalJet ν Z
    HasDerivAt W
      ((W r).2,-(11/r : ℝ)*(W r).2-
        Complex.I*((r/2 : ℝ)*(W r).2+(1/(2*(k : ℝ)) : ℝ)*(W r).1)-
        (b : ℂ)*(W r).1+oddPowerNonlinearity k (W r).1) r := by
  intro ν W
  let A := Complex.exp (ν*(Real.log r : ℂ))
  let f := (Z (Real.log r)).1
  let g := (Z (Real.log r)).2
  let g' := -(2*ν+10+Complex.I*(Real.exp (2*Real.log r)/2 : ℝ))*g-
    ν*(ν+10)*f+oddPowerNonlinearity k f
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  have hlog := Real.hasDerivAt_log hr.ne'
  have hA := (hlog.ofReal_comp.const_mul ν).cexp
  have hF := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (Real.log r) hZ
  have hG := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (Real.log r) hZ
  change HasDerivAt (fun t => (Z t).1) g (Real.log r) at hF
  change HasDerivAt (fun t => (Z t).2) g' (Real.log r) at hG
  have hfr : HasDerivAt (fun t => (Z (Real.log t)).1) (g/(r : ℂ)) r := by
    simpa only [Function.comp_def,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_inv,mul_comm] using!
      hF.scomp r hlog
  have hgr : HasDerivAt (fun t => (Z (Real.log t)).2) (g'/(r : ℂ)) r := by
    simpa only [Function.comp_def,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_inv,mul_comm] using!
      hG.scomp r hlog
  have hfac : HasDerivAt (fun t : ℝ => Complex.exp (ν*(Real.log t : ℂ))/(t : ℂ))
      (A*(ν-1)/(r : ℂ)^2) r := by
    refine (hA.div (hasDerivAt_id r).ofReal_comp hrC).congr_deriv (Eq.symm ?_)
    · dsimp only [A,id_eq]
      push_cast
      field_simp
  have hbr := (hfr.const_mul ν).add hgr
  have hout := (radialPhysicalExterior_hasDerivAt ν k Z r hr hZ).prodMk (hfac.mul hbr)
  change HasDerivAt W _ r at hout
  apply hout.congr_deriv
  apply Prod.ext
  · rfl
  · have hN : oddPowerNonlinearity k (A*f)=A/(r : ℂ)^2*oddPowerNonlinearity k f :=
      radialPhysicalFactor_oddPower k hk b r hr f
    have he : Real.exp (2*Real.log r)=r^2 := by
      rw [two_mul,Real.exp_add,Real.exp_log hr]
      ring
    dsimp only [W,radialPhysicalJet,radialPhysicalExterior,radialPhysicalExteriorSlope]
    change A*(ν-1)/(r : ℂ)^2*(ν*f+g)+(A/(r : ℂ))*(ν*(g/(r : ℂ))+g'/(r : ℂ))=
      -(11/r : ℝ)*(A/(r : ℂ)*(ν*f+g))-
        Complex.I*((r/2 : ℝ)*(A/(r : ℂ)*(ν*f+g))+(1/(2*(k : ℝ)) : ℝ)*(A*f))-
        (b : ℂ)*(A*f)+oddPowerNonlinearity k (A*f)
    rw [hN]
    dsimp only [g']
    rw [he]
    dsimp only [ν]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerSlopeContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual inner radial derivative up to the matching boundary. -/

open Set
namespace DefocusingNLS

theorem radialShootingInner_derivative_continuousOn (n : ℕ) (w : RadialShootingDisk) :
    ContinuousOn (deriv (radialShootingInnerComplex n w)) (Icc 0 innerBoundaryRadius) := by
  let P := radialShootingInnerData n w
  let H := radialShootingInnerAmplitude n w
  have hH := radialShootingInnerAmplitude_spec n w
  have hD := (radial_inner_integral_and_continuity P H hH).2
  rw [radialShootingInnerData_R] at hD
  have hR : 0 ≤ innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
  have hn (r : ℝ) (hr : r ∈ Icc 0 innerBoundaryRadius) : H r ≠ 0 :=
    (radialShootingInner_positive n w r hr).ne'
  have hHC : Continuous H := hH.1.continuous
  have hB := radialClampedAmplitude_continuous innerBoundaryRadius H hHC
  have hBn (r : ℝ) : radialClampedAmplitude innerBoundaryRadius H r ≠ 0 :=
    hn _ (radialClamp_mem innerBoundaryRadius r hR)
  have hφ := (radialPhase_differentiable P.c _ hB hBn).continuous
  have hv := radial_phase_speed_continuousOn P.c innerBoundaryRadius H hR hHC hn
  have hc : ContinuousOn (radialPolarSlope H (deriv H) (radialPhaseSpeed P.c H)
      (radialPhase P.c (radialClampedAmplitude innerBoundaryRadius H))) (Icc 0 innerBoundaryRadius) := by
    unfold radialPolarSlope
    fun_prop
  apply hc.congr
  intro r hr
  have hh := radial_coupled_polar_deriv P H hH r (by
    simpa only [P,radialShootingInnerData_R] using hr)
  simpa only [P,H,radialShootingInnerData_R,radialShootingInnerComplex] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolarRegularity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Second differentiability of the amplitude-phase reconstruction. -/

open Set
namespace DefocusingNLS

theorem radialPolar_deriv_differentiableAt (A φ : ℝ → ℝ) (hA : Differentiable ℝ A)
    (hφ : Differentiable ℝ φ) (r : ℝ)
    (hDA : DifferentiableAt ℝ (deriv A) r) (hDφ : DifferentiableAt ℝ (deriv φ) r) :
    DifferentiableAt ℝ (deriv (radialPolar A φ)) r := by
  have hd : deriv (radialPolar A φ)=fun t =>
      ((((deriv A t : ℝ) : ℂ)+Complex.I*(A t : ℂ)*((deriv φ t : ℝ) : ℂ))*
        Complex.exp (Complex.I*(φ t : ℂ))) :=
    funext (fun t => (radialPolar_hasDerivAt A φ hA hφ t).deriv)
  rw [hd]
  exact ((hDA.hasDerivAt.ofReal_comp.add
    ((((hA r).hasDerivAt.ofReal_comp).const_mul Complex.I).mul hDφ.hasDerivAt.ofReal_comp)).mul
      (radialPhaseExp_hasDerivAt φ hφ r)).differentiableAt

theorem radialInnerComplex_deriv_differentiableAt (R a : ℝ) (hR : 0 ≤ R)
    (A : ℝ → ℝ) (hA : Differentiable ℝ A)
    (hAP : ∀ t ∈ Icc 0 R, 0 < A t) (r : ℝ) (hr : r ∈ Ioo 0 R)
    (hDA : DifferentiableAt ℝ (deriv A) r) :
    DifferentiableAt ℝ (deriv (radialInnerComplex R a A)) r := by
  let B := radialClampedAmplitude R A
  have hB : Continuous B := radialClampedAmplitude_continuous R A hA.continuous
  have hn : ∀ t, B t ≠ 0 := fun t => (hAP _ (radialClamp_mem R t hR)).ne'
  have hφ := radialPhase_differentiable (6-2*a) B hB hn
  have hφ' := radialPhase_deriv_hasDerivAt (6-2*a) (deriv A r) B hB hn r hr.1.ne'
    (radialClampedAmplitude_hasDerivAt R A hA r hr)
  exact radialPolar_deriv_differentiableAt A _ hA hφ r hDA hφ'.differentiableAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialStationaryField
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The smooth first-order stationary radial field away from the origin. -/

open scoped ContDiff
open Set
namespace DefocusingNLS

noncomputable def radialStationaryField (k : ℕ) (a b r : ℝ) (W : ℂ × ℂ) : ℂ × ℂ :=
  (W.2,-(11/r : ℝ)*W.2-Complex.I*((r/2 : ℝ)*W.2+(a : ℂ)*W.1)-
    (b : ℂ)*W.1+oddPowerNonlinearity k W.1)

theorem radialStationaryField_contDiffAt (k : ℕ) (a b : ℝ) (x : ℝ × (ℂ × ℂ))
    (hx : x.1 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (radialStationaryField k a b)) x := by
  have hN := ((contDiff_oddPowerNonlinearity k).of_le (show (∞ : WithTop ℕ∞) ≤ ⊤ from le_top)).contDiffAt.comp x
    (contDiffAt_snd.fst : ContDiffAt ℝ ∞ (fun t : ℝ × (ℂ × ℂ) => t.2.1) x)
  have hQ : ContDiffAt ℝ ∞ (fun t : ℝ × (ℂ × ℂ) => ((11/t.1 : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.div contDiffAt_fst hx)
  have hR : ContDiffAt ℝ ∞ (fun t : ℝ × (ℂ × ℂ) => ((t.1/2 : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_fst.div_const 2)
  have hF : ContDiffAt ℝ ∞ (fun t : ℝ × (ℂ × ℂ) => t.2.1) x := contDiffAt_snd.fst
  have hD : ContDiffAt ℝ ∞ (fun t : ℝ × (ℂ × ℂ) => t.2.2) x := contDiffAt_snd.snd
  have hI : ContDiffAt ℝ ∞ (fun t : ℝ × (ℂ × ℂ) =>
      Complex.I*((t.1/2 : ℝ)*(t.2.2)+(a : ℂ)*t.2.1)) x :=
    contDiffAt_const.mul ((hR.mul hD).add (contDiffAt_const.mul hF))
  unfold Function.uncurry radialStationaryField
  exact hD.prodMk ((((hQ.neg.mul hD).sub hI).sub (contDiffAt_const.mul hF)).add hN)

theorem radialStationaryField_contDiffOn (k : ℕ) (a b : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (radialStationaryField k a b))
      ((Ioi 0) ×ˢ (univ : Set (ℂ × ℂ))) := by
  intro x hx
  exact (radialStationaryField_contDiffAt k a b x hx.1.ne').contDiffWithinAt

theorem radialStationarySolution_contDiffOn (k : ℕ) (a b : ℝ) (W : ℝ → ℂ × ℂ)
    (hW : ∀ r, 0 < r → HasDerivAt W (radialStationaryField k a b r (W r)) r) :
    ContDiffOn ℝ ∞ W (Ioi 0) := by
  intro r hr
  change 0 < r at hr
  have hI : Icc (r/2) (r+1) ⊆ Ioi 0 := fun t ht => by
    change 0 < t
    linarith [ht.1]
  have hF := (radialStationaryField_contDiffOn k a b).mono
    (Set.prod_mono hI (Subset.refl _))
  have hh := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤) hF
    (fun t ht => (hW t (hI ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
  exact (hh r ⟨by linarith,by linarith⟩).contDiffAt
    (Icc_mem_nhds (by linarith) (by linarith)) |>.contDiffWithinAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingInnerJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual inner value/derivative pair satisfies the first-order stationary ODE. -/

open Set
namespace DefocusingNLS

noncomputable def radialShootingInnerJet (n : ℕ) (w : RadialShootingDisk) (r : ℝ) : ℂ × ℂ :=
  (radialShootingInnerComplex n w r,deriv (radialShootingInnerComplex n w) r)

theorem radialShootingInnerJet_continuousOn (n : ℕ) (w : RadialShootingDisk) :
    ContinuousOn (radialShootingInnerJet n w) (Icc 0 innerBoundaryRadius) :=
  (radialShootingInner_differentiable n w).continuous.continuousOn.prodMk
    (radialShootingInner_derivative_continuousOn n w)

theorem radialShootingInnerJet_hasDerivAt (n : ℕ) (w : RadialShootingDisk) (r : ℝ)
    (hr : r ∈ Ioo 0 innerBoundaryRadius) :
    HasDerivAt (radialShootingInnerJet n w)
      (radialStationaryField (n+radialInnerShootingThreshold) (radialShootingA n)
        (radialShootingB w) r (radialShootingInnerJet n w r)) r := by
  have hH := radialShootingInnerAmplitude_spec n w
  have hDA := hH.2.1 r (by simpa only [radialShootingInnerData_R] using hr)
  have hD := radialInnerComplex_deriv_differentiableAt innerBoundaryRadius
    (radialShootingA n) (by linarith [innerBoundaryRadius_bounds.1])
    (radialShootingInnerAmplitude n w) hH.1 (radialShootingInner_positive n w) r hr hDA
  rw [← radialShootingInnerComplex_eq] at hD
  have hh := ((radialShootingInner_differentiable n w r).hasDerivAt).prodMk hD.hasDerivAt
  apply hh.congr_deriv
  apply Prod.ext
  · rfl
  · have he := radialShootingInner_stationary n w r hr
    rw [← oddPowerNonlinearity_eq] at he
    dsimp only [radialStationaryField,radialShootingInnerJet]
    linear_combination he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingPhysicalJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing exterior jet in physical radial coordinates. -/

namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialShootingPhysicalJet (n : ℕ) (z : ProfileMatchingBall) : ℝ → ℂ × ℂ :=
  radialPhysicalJet (radialShootingNu (n+radialInnerShootingThreshold) z)
    (radialExteriorCanonical (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))

theorem radialShootingPhysicalJet_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (r : ℝ) (hr : innerBoundaryRadius ≤ r) :
    HasDerivAt (radialShootingPhysicalJet n z)
      (radialStationaryField (n+radialInnerShootingThreshold) (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) r (radialShootingPhysicalJet n z r)) r := by
  have hr0 : 0 < r := lt_of_lt_of_le (by linarith [innerBoundaryRadius_bounds.1]) hr
  let Z := radialExteriorCanonical (radialShootingNu (n+radialInnerShootingThreshold) z)
    (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius)
  have hν : radialShootingNu (n+radialInnerShootingThreshold) z=
      -1/((n+radialInnerShootingThreshold : ℕ) : ℂ)+
        2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ) := by
    unfold radialShootingNu radialShootingQ
    ring
  have hZ := ((radialExteriorCanonical_spec hX).2.2 (Real.log r)
    (Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) hr)).2
  change HasDerivAt Z (radialExteriorODEField
    (radialShootingNu (n+radialInnerShootingThreshold) z) _ (Real.log r) (Z (Real.log r))) _ at hZ
  rw [hν] at hZ
  have hh := radialPhysicalJet_hasDerivAt (n+radialInnerShootingThreshold)
    (radialShootingInner_power_pos n (profileMatchingParameter z))
    (radialShootingB (profileMatchingParameter z)) r hr0 Z hZ
  dsimp only at hh
  rw [← hν] at hh
  exact hh

theorem radialShootingPhysicalJet_snd (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (r : ℝ) (hr : innerBoundaryRadius ≤ r) :
    (radialShootingPhysicalJet n z r).2=deriv (radialShootingExteriorProfile n z) r := by
  exact ((radialPhysicalExterior_hasDerivAt _ _ _ r
    (lt_of_lt_of_le (by linarith [innerBoundaryRadius_bounds.1]) hr)
    ((radialExteriorCanonical_spec hX).2.2 (Real.log r)
      (Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) hr)).2).deriv).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedSmooth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The matched radial profile is smooth and stationary at every positive radius. -/

open scoped ContDiff
open Set Filter
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedJet (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) : ℂ × ℂ :=
  if r ≤ innerBoundaryRadius then radialShootingInnerJet n (profileMatchingParameter z) r
  else radialShootingPhysicalJet n z r

theorem radialMatchedJet_fst (n : ℕ) (z : ProfileMatchingBall) :
    (fun r => (radialMatchedJet n z r).1)=radialMatchedProfile n z := by
  funext r
  dsimp only [radialMatchedJet,radialMatchedProfile]
  split_ifs <;> rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The regular complex radial flux identity, including its vanishing endpoint at zero. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def radialComplexSource (k : ℕ) (a b : ℝ) (z : ℂ) : ℂ :=
  oddPowerNonlinearity k z-((b : ℂ)+Complex.I*(a : ℂ))*z

theorem radialComplexFlux_hasDerivAt (k : ℕ) (a b r : ℝ) (hr : 0 < r)
    (Q : ℝ → ℂ) (hD : DifferentiableAt ℝ (deriv Q) r)
    (hEq : deriv (deriv Q) r+(11/r : ℝ)*deriv Q r+
      Complex.I*((r/2 : ℝ)*deriv Q r+(a : ℂ)*Q r)+(b : ℂ)*Q r=
        oddPowerNonlinearity k (Q r)) :
    HasDerivAt (radialComplexFlux Q)
      ((r : ℂ)^11*Complex.exp (Complex.I*(r^2/4 : ℝ))*radialComplexSource k a b (Q r)) r := by
  have hs : HasDerivAt (fun t : ℝ => t^2/4) (r/2) r := by
    refine (((hasDerivAt_id r).pow 2).div_const 4).congr_deriv (Eq.symm ?_)
    · dsimp only [id_eq]
      ring
  have he := (hs.ofReal_comp.const_mul Complex.I).cexp
  have hh := (((hasDerivAt_id r).ofReal_comp.pow 11).mul he).mul hD.hasDerivAt
  change HasDerivAt (radialComplexFlux Q) _ r at hh
  apply hh.congr_deriv
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hEq' : deriv (deriv Q) r=radialComplexSource k a b (Q r)-
      (11/r : ℝ)*deriv Q r-Complex.I*(r/2 : ℝ)*deriv Q r := by
    unfold radialComplexSource
    linear_combination hEq
  rw [hEq']
  dsimp only [Pi.pow_apply,Pi.mul_apply,id_eq]
  push_cast
  field_simp
  ring

theorem radialComplexFlux_integral (k : ℕ) (a b R : ℝ) (hR : 0 < R)
    (Q : ℝ → ℂ) (hQ : ContinuousOn Q (Icc 0 R))
    (hD : ContinuousOn (deriv Q) (Icc 0 R))
    (hDD : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv Q) r)
    (hEq : ∀ r ∈ Ioo 0 R,
      deriv (deriv Q) r+(11/r : ℝ)*deriv Q r+
        Complex.I*((r/2 : ℝ)*deriv Q r+(a : ℂ)*Q r)+(b : ℂ)*Q r=
          oddPowerNonlinearity k (Q r)) :
    radialComplexFlux Q R=
      ∫ r in 0..R, (r : ℂ)^11*Complex.exp (Complex.I*(r^2/4 : ℝ))*
        radialComplexSource k a b (Q r) := by
  have hF : ContinuousOn (radialComplexFlux Q) (Icc 0 R) := by
    unfold radialComplexFlux
    fun_prop
  have hS : ContinuousOn (fun r : ℝ => (r : ℂ)^11*Complex.exp (Complex.I*(r^2/4 : ℝ))*
      radialComplexSource k a b (Q r)) (Icc 0 R) := by
    have hN := (contDiff_oddPowerNonlinearity k).continuous.comp_continuousOn hQ
    unfold radialComplexSource
    fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF
    (fun r hr => radialComplexFlux_hasDerivAt k a b r hr.1 Q (hDD r hr) (hEq r hr))
    (ContinuousOn.intervalIntegrable_of_Icc hR.le hS)
  simpa only [radialComplexFlux,Complex.ofReal_zero,zero_pow (by norm_num : 11 ≠ 0),zero_mul,sub_zero] using hh.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexAverage
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonsingular average form of the complex radial derivative. -/

open Set MeasureTheory intervalIntegral
namespace DefocusingNLS

noncomputable def radialComplexAverage (k : ℕ) (a b : ℝ) (Q : ℝ → ℂ) (r : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (t : ℂ)^11*
    Complex.exp (Complex.I*(r^2*(t^2-1)/4 : ℝ))*radialComplexSource k a b (Q (r*t))

theorem radialComplexAverage_continuous (k : ℕ) (a b : ℝ) (Q : ℝ → ℂ)
    (hQ : Continuous Q) : Continuous (radialComplexAverage k a b Q) := by
  have hN := (contDiff_oddPowerNonlinearity k).continuous
  apply continuous_parametric_intervalIntegral_of_continuous' _ 0 1
  unfold Function.uncurry radialComplexSource
  fun_prop

theorem radialComplexAverage_zero (k : ℕ) (a b : ℝ) (Q : ℝ → ℂ) :
    radialComplexAverage k a b Q 0=radialComplexSource k a b (Q 0)/12 := by
  simp only [radialComplexAverage,zero_pow (by norm_num : 2 ≠ 0),zero_mul,zero_div,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  rw [intervalIntegral.integral_mul_const]
  have hi : (∫ t in (0 : ℝ)..1, (t : ℂ)^11)=(1/12 : ℂ) := by
    simp_rw [← Complex.ofReal_pow]
    rw [intervalIntegral.integral_ofReal]
    norm_num [integral_pow]
  rw [hi]
  ring

theorem radialComplexAverage_scaling (k : ℕ) (a b r : ℝ) (Q : ℝ → ℂ) :
    (r : ℂ)^12*Complex.exp (Complex.I*(r^2/4 : ℝ))*radialComplexAverage k a b Q r=
      ∫ t in (0 : ℝ)..r, (t : ℂ)^11*Complex.exp (Complex.I*(t^2/4 : ℝ))*
        radialComplexSource k a b (Q t) := by
  let F : ℝ → ℂ := fun t => (t : ℂ)^11*Complex.exp (Complex.I*(t^2/4 : ℝ))*
    radialComplexSource k a b (Q t)
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) F r
  simp only [mul_zero,mul_one,Complex.real_smul] at hs
  have hfun : (fun t => F (r*t))=fun t : ℝ =>
      ((r : ℂ)^11*Complex.exp (Complex.I*(r^2/4 : ℝ)))*
        ((t : ℂ)^11*Complex.exp (Complex.I*(r^2*(t^2-1)/4 : ℝ))*
          radialComplexSource k a b (Q (r*t))) := by
    funext t
    have he : Complex.exp (Complex.I*((r*t)^2/4 : ℝ))=
        Complex.exp (Complex.I*(r^2/4 : ℝ))*
          Complex.exp (Complex.I*(r^2*(t^2-1)/4 : ℝ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    dsimp only [F]
    rw [he]
    push_cast
    ring
  rw [hfun,intervalIntegral.integral_const_mul] at hs
  rw [← hs]
  dsimp only [radialComplexAverage]
  ring

theorem radialComplexDerivative_average (k : ℕ) (a b R : ℝ) (hR : 0 < R)
    (Q : ℝ → ℂ) (hQ : ContinuousOn Q (Icc 0 R))
    (hD : ContinuousOn (deriv Q) (Icc 0 R))
    (hDD : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv Q) r)
    (hEq : ∀ r ∈ Ioo 0 R,
      deriv (deriv Q) r+(11/r : ℝ)*deriv Q r+
        Complex.I*((r/2 : ℝ)*deriv Q r+(a : ℂ)*Q r)+(b : ℂ)*Q r=
          oddPowerNonlinearity k (Q r)) :
    deriv Q R=(R : ℂ)*radialComplexAverage k a b Q R := by
  have hh := (radialComplexFlux_integral k a b R hR Q hQ hD hDD hEq).trans
    (radialComplexAverage_scaling k a b R Q).symm
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hn : (R : ℂ)^11*Complex.exp (Complex.I*(R^2/4 : ℝ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hR0) (Complex.exp_ne_zero _)
  apply mul_left_cancel₀ hn
  change radialComplexFlux Q R=_
  rw [hh]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingInnerAverage
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual inner profile obeys the regular complex derivative integral. -/

open Set
namespace DefocusingNLS

theorem radialShootingInner_derivative_average (n : ℕ) (w : RadialShootingDisk)
    (r : ℝ) (hr : 0 < r) (hrR : r ≤ innerBoundaryRadius) :
    deriv (radialShootingInnerComplex n w) r=(r : ℂ)*
      radialComplexAverage (n+radialInnerShootingThreshold) (radialShootingA n)
        (radialShootingB w) (radialShootingInnerComplex n w) r := by
  apply radialComplexDerivative_average _ _ _ r hr
  · exact (radialShootingInner_differentiable n w).continuous.continuousOn
  · exact (radialShootingInner_derivative_continuousOn n w).mono
      (fun _ ht => ⟨ht.1,ht.2.trans hrR⟩)
  · intro t ht
    exact (radialShootingInnerJet_hasDerivAt n w t ⟨ht.1,lt_of_lt_of_le ht.2 hrR⟩).differentiableAt.snd
  · intro t ht
    simpa only [oddPowerNonlinearity_eq] using
      radialShootingInner_stationary n w t ⟨ht.1,lt_of_lt_of_le ht.2 hrR⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSquareRegularity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The squared-radius profile has a regular first derivative at the origin. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def radialSquareSlope (k : ℕ) (a b : ℝ) (Q : ℝ → ℂ) (x : ℝ) : ℂ :=
  radialComplexAverage k a b Q (Real.sqrt x)/2

theorem radialSquareSlope_continuous (k : ℕ) (a b : ℝ) (Q : ℝ → ℂ)
    (hQ : Continuous Q) : Continuous (radialSquareSlope k a b Q) :=
  ((radialComplexAverage_continuous k a b Q hQ).comp Real.continuous_sqrt).div_const 2

theorem radialSquareProfile_hasDerivAt (k : ℕ) (a b R : ℝ) (hR : 0 < R)
    (Q : ℝ → ℂ) (hQ : Differentiable ℝ Q)
    (hd : ∀ r ∈ Ioc 0 R, deriv Q r=(r : ℂ)*radialComplexAverage k a b Q r)
    (x : ℝ) (hx : x ∈ Ioc 0 (R^2)) :
    HasDerivAt (radialSquareProfile Q) (radialSquareSlope k a b Q x) x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
  have hsC : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsR : Real.sqrt x ≤ R := (Real.sqrt_le_left hR.le).2 hx.2
  have hh := ((hQ (Real.sqrt x)).hasDerivAt).scomp x (Real.hasDerivAt_sqrt hx.1.ne')
  rw [hd _ ⟨hs,hsR⟩] at hh
  apply hh.congr_deriv
  change (1/(2*Real.sqrt x) : ℝ) •
    ((Real.sqrt x : ℂ)*radialComplexAverage k a b Q (Real.sqrt x))=
      radialComplexAverage k a b Q (Real.sqrt x)/2
  rw [Complex.real_smul]
  push_cast
  field_simp [hsC]

theorem radialSquareProfile_hasDerivWithinAt_zero (k : ℕ) (a b R : ℝ) (hR : 0 < R)
    (Q : ℝ → ℂ) (hQ : Differentiable ℝ Q)
    (hd : ∀ r ∈ Ioc 0 R, deriv Q r=(r : ℂ)*radialComplexAverage k a b Q r) :
    HasDerivWithinAt (radialSquareProfile Q) (radialComplexSource k a b (Q 0)/24)
      (Ici 0) 0 := by
  have h0 : 0 < R^2 := sq_pos_of_pos hR
  have hc : Continuous (radialSquareProfile Q) := hQ.continuous.comp Real.continuous_sqrt
  have hs := radialSquareSlope_continuous k a b Q hQ.continuous
  have hlim : Tendsto (deriv (radialSquareProfile Q)) (nhdsWithin 0 (Ioi 0))
      (nhds (radialSquareSlope k a b Q 0)) := by
    apply hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr'
    filter_upwards [Ioo_mem_nhdsGT h0] with x hx
    exact (radialSquareProfile_hasDerivAt k a b R hR Q hQ hd x ⟨hx.1,hx.2.le⟩).deriv.symm
  have hh := hasDerivWithinAt_Ici_of_tendsto_deriv
    (s := Ioo 0 (R^2))
    (fun x hx => (radialSquareProfile_hasDerivAt k a b R hR Q hQ hd x
      ⟨hx.1,hx.2.le⟩).differentiableAt.differentiableWithinAt)
    hc.continuousAt.continuousWithinAt (Ioo_mem_nhdsGT h0) hlim
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  simp only [radialSquareSlope,Real.sqrt_zero,radialComplexAverage_zero]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCartesianFirstRegularity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! First Cartesian regularity of the actual matched profile, including the origin. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def radialMatchedCartesian (n : ℕ) (z : ProfileMatchingBall) (y : E) : ℂ :=
  radialMatchedProfile n z ‖y‖

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialRectangleIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity and first differentiation of the origin integral on a closed rectangle. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_rectangle_integral_continuousOn (R : ℝ) (hR : 0 ≤ R)
    (F : ℝ × ℝ → ℂ) (hF : ContinuousOn F (Icc 0 R ×ˢ Icc 0 1)) :
    ContinuousOn (fun x => ∫ t in Icc (0 : ℝ) 1, F (x,t)) (Icc 0 R) := by
  let G : ℝ → ℝ → ℂ := fun x t => F (radialClamp R x,radialClamp 1 t)
  have hG : Continuous (Function.uncurry G) := hF.comp_continuous
    (((continuous_radialClamp R).comp continuous_fst).prodMk
      ((continuous_radialClamp 1).comp continuous_snd))
    (fun p => ⟨radialClamp_mem R p.1 hR,radialClamp_mem 1 p.2 (by norm_num)⟩)
  have hc := continuous_parametric_integral_of_continuous (μ := volume)
    (s := Icc (0 : ℝ) 1) hG isCompact_Icc
  apply hc.continuousOn.congr
  intro x hx
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only [G]
  rw [radialClamp_eq R x hx,radialClamp_eq 1 t ht]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialIntegralRegularity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite-order smoothness of the regular origin integral, including its one-sided boundary. -/

open Set
namespace DefocusingNLS

theorem radial_rectangle_integral_contDiffOn (R : ℝ) (hR : 0 < R) (n : ℕ)
    (F : ℝ × ℝ → ℂ) (hF : ContDiffOn ℝ n F (Icc 0 R ×ˢ Icc 0 1)) :
    ContDiffOn ℝ n (fun x => ∫ t in Icc (0 : ℝ) 1, F (x,t)) (Icc 0 R) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact radial_rectangle_integral_continuousOn R hR.le F hF.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ] at hF ⊢
    let S : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc 0 1
    have hU : UniqueDiffOn ℝ (Icc 0 R) := uniqueDiffOn_Icc hR
    have hS : UniqueDiffOn ℝ S := hU.prod (uniqueDiffOn_Icc (by norm_num))
    let D : ℝ × ℝ → ℂ := fun p => fderivWithin ℝ F S p (1,0)
    have hDC : ContDiffOn ℝ n D S :=
      (hF.fderivWithin hS (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).clm_apply contDiffOn_const
    have hDF : DifferentiableOn ℝ F S := hF.differentiableOn (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    have hd (x : ℝ) (hx : x ∈ Icc 0 R) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun y => F (y,t)) (D (x,t)) (Icc 0 R) x := by
      have hp : HasDerivWithinAt (fun y : ℝ => (y,t)) (1,0) (Icc 0 R) x :=
        (hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ t)
      have hpt : (x,t) ∈ S := ⟨hx,ht⟩
      have hm : MapsTo (fun y : ℝ => (y,t)) (Icc 0 R) S := fun _ hy => ⟨hy,ht⟩
      exact (hDF (x,t) hpt).hasFDerivWithinAt.comp_hasDerivWithinAt x hp hm
    have hI := ih D hDC
    have hId (x : ℝ) (hx : x ∈ Icc 0 R) :=
      radial_rectangle_integral_hasDerivWithinAt R hR.le F D hF.continuousOn hDC.continuousOn hd x hx
    apply (contDiffOn_succ_iff_derivWithin hU).2
    refine ⟨fun x hx => (hId x hx).differentiableWithinAt,by simp,?_⟩
    apply hI.congr
    intro x hx
    exact (hId x hx).derivWithin (hU x hx)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSquareEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The nonsingular squared-radius equation used to bootstrap origin regularity. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radialSquareSlope_integral (k : ℕ) (a b x : ℝ) (hx : 0 ≤ x) (Q : ℝ → ℂ) :
    radialSquareSlope k a b Q x=
      (∫ t in (0 : ℝ)..1, (t : ℂ)^11*Complex.exp (Complex.I*(x*(t^2-1)/4 : ℝ))*
        radialComplexSource k a b (radialSquareProfile Q (x*t^2)))/2 := by
  unfold radialSquareSlope radialComplexAverage
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht0 : 0 ≤ t := (show t ∈ Icc (0 : ℝ) 1 by simpa using ht).1
  have hs : Real.sqrt (x*t^2)=Real.sqrt x*t := by
    rw [Real.sqrt_mul hx,Real.sqrt_sq ht0]
  simp only [radialSquareProfile,Real.sq_sqrt hx,hs]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSquareKernel
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smoothness preservation by the nonsingular squared-radius integral. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def radialSquareKernel (k : ℕ) (a b : ℝ) (q : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.2 : ℂ)^11*Complex.exp (Complex.I*(p.1*(p.2^2-1)/4 : ℝ))*
    radialComplexSource k a b (q (p.1*p.2^2))

noncomputable def radialSquareIntegral (k : ℕ) (a b : ℝ) (q : ℝ → ℂ) (x : ℝ) : ℂ :=
  (∫ t in Icc (0 : ℝ) 1, radialSquareKernel k a b q (x,t))/2

theorem radialSquareKernel_contDiffOn (k : ℕ) (a b R : ℝ) (n : ℕ)
    (q : ℝ → ℂ) (hq : ContDiffOn ℝ n q (Icc 0 R)) :
    ContDiffOn ℝ n (radialSquareKernel k a b q) (Icc 0 R ×ˢ Icc 0 1) := by
  let S : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc 0 1
  have hm : MapsTo (fun p : ℝ × ℝ => p.1*p.2^2) S (Icc 0 R) := by
    intro p hp
    have ht : p.2^2 ≤ 1 := by nlinarith [hp.2.1,hp.2.2]
    exact ⟨mul_nonneg hp.1.1 (sq_nonneg _),(mul_le_of_le_one_right hp.1.1 ht).trans hp.1.2⟩
  have harg : ContDiffOn ℝ n (fun p : ℝ × ℝ => p.1*p.2^2) S := by fun_prop
  have hqc := hq.comp harg hm
  have hN := ((contDiff_oddPowerNonlinearity k).of_le (show (n : WithTop ℕ∞) ≤ ⊤ from le_top)).comp_contDiffOn hqc
  have hS : ContDiffOn ℝ n (fun p : ℝ × ℝ => radialComplexSource k a b (q (p.1*p.2^2))) S :=
    hN.sub (contDiffOn_const.mul hqc)
  have ht : ContDiffOn ℝ n (fun p : ℝ × ℝ => (p.2 : ℂ)) S :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn contDiff_snd.contDiffOn
  have he0 : ContDiffOn ℝ n (fun p : ℝ × ℝ => p.1*(p.2^2-1)/4) S := by fun_prop
  have he : ContDiffOn ℝ n (fun p : ℝ × ℝ =>
      Complex.exp (Complex.I*(p.1*(p.2^2-1)/4 : ℝ))) S :=
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn he0)).cexp
  exact ((ht.pow 11).mul he).mul hS

theorem radialSquareIntegral_contDiffOn (k : ℕ) (a b R : ℝ) (hR : 0 < R) (n : ℕ)
    (q : ℝ → ℂ) (hq : ContDiffOn ℝ n q (Icc 0 R)) :
    ContDiffOn ℝ n (radialSquareIntegral k a b q) (Icc 0 R) :=
  (radial_rectangle_integral_contDiffOn R hR n _ (radialSquareKernel_contDiffOn k a b R n q hq)).div_const 2

theorem radialSquareSlope_eq_integral (k : ℕ) (a b x : ℝ) (hx : 0 ≤ x) (Q : ℝ → ℂ) :
    radialSquareSlope k a b Q x=radialSquareIntegral k a b (radialSquareProfile Q) x := by
  rw [radialSquareSlope_integral k a b x hx Q]
  rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSquareSmooth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bootstrap the regular integral equation to all orders through the origin. -/

open scoped ContDiff
open Set
namespace DefocusingNLS

theorem radialSquareProfile_hasDerivWithinAt (k : ℕ) (a b R : ℝ) (hR : 0 < R)
    (Q : ℝ → ℂ) (hQ : Differentiable ℝ Q)
    (hd : ∀ r ∈ Ioc 0 R, deriv Q r=(r : ℂ)*radialComplexAverage k a b Q r)
    (x : ℝ) (hx : x ∈ Icc 0 (R^2)) :
    HasDerivWithinAt (radialSquareProfile Q)
      (radialSquareIntegral k a b (radialSquareProfile Q) x) (Icc 0 (R^2)) x := by
  rw [← radialSquareSlope_eq_integral k a b x hx.1 Q]
  rcases hx.1.eq_or_lt with rfl | hx0
  · have hh := (radialSquareProfile_hasDerivWithinAt_zero k a b R hR Q hQ hd).mono
      (s := Icc 0 (R^2)) Icc_subset_Ici_self
    convert hh using 1
    all_goals try with_reducible_and_instances rfl
    simp only [radialSquareSlope,Real.sqrt_zero,radialComplexAverage_zero]
    ring
  · exact (radialSquareProfile_hasDerivAt k a b R hR Q hQ hd x ⟨hx0,hx.2⟩).hasDerivWithinAt

theorem radialSquareProfile_contDiffOn (k : ℕ) (a b R : ℝ) (hR : 0 < R)
    (Q : ℝ → ℂ) (hQ : Differentiable ℝ Q)
    (hd : ∀ r ∈ Ioc 0 R, deriv Q r=(r : ℂ)*radialComplexAverage k a b Q r) :
    ContDiffOn ℝ ∞ (radialSquareProfile Q) (Icc 0 (R^2)) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact (hQ.continuous.comp Real.continuous_sqrt).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ]
    have hR2 : 0 < R^2 := sq_pos_of_pos hR
    have hU := uniqueDiffOn_Icc hR2
    have hI := radialSquareIntegral_contDiffOn k a b (R^2) hR2 n (radialSquareProfile Q) ih
    apply (contDiffOn_succ_iff_derivWithin hU).2
    refine ⟨fun x hx => (radialSquareProfile_hasDerivWithinAt k a b R hR Q hQ hd x hx).differentiableWithinAt,
      by simp,?_⟩
    apply hI.congr
    intro x hx
    exact (radialSquareProfile_hasDerivWithinAt k a b R hR Q hQ hd x hx).derivWithin (hU x hx)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCartesianSmooth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Full smoothness of the actual matched Cartesian profile, including its origin. -/

open scoped ContDiff
open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingSquare_contDiffOn (n : ℕ) (w : RadialShootingDisk) :
    ContDiffOn ℝ ∞ (radialSquareProfile (radialShootingInnerComplex n w))
      (Icc 0 (innerBoundaryRadius^2)) :=
  radialSquareProfile_contDiffOn _ _ _ innerBoundaryRadius
    (by linarith [innerBoundaryRadius_bounds.1]) _ (radialShootingInner_differentiable n w)
    (fun r hr => radialShootingInner_derivative_average n w r hr.1 hr.2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicWeakLaplacian
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The angular projection of the classical Laplacian, in weak radial form

The only angular assumptions are the explicit degree-zero homogeneity and
spherical Laplacian eigenfunction identities. The function being projected
is an arbitrary C² Cartesian function.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff SchwartzMap Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def harmonicAngularCoefficient (Y F : E → ℂ) (r : ℝ) : ℂ :=
  ∫ z : PhysicalUnitSphere, Y z.1 * F (r • z.1) ∂physicalSphereMeasure

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialL2
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Completed radial derivative contractions in the exact radial measure -/

open MeasureTheory Set

namespace DefocusingNLS

noncomputable def radialTensorCoefficient (N : ℕ) (j : Fin N → Fin 12)
    (ω : PhysicalUnitSphere) : ℝ := ∏ i, (ω.1 (j i))

theorem continuous_radialTensorCoefficient (N : ℕ) (j : Fin N → Fin 12) :
    Continuous (radialTensorCoefficient N j) := by
  unfold radialTensorCoefficient
  fun_prop

theorem radialTensorCoefficient_abs_le (N : ℕ) (j : Fin N → Fin 12)
    (ω : PhysicalUnitSphere) : |radialTensorCoefficient N j ω| ≤ 1 := by
  have hnorm : ‖ω.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
  unfold radialTensorCoefficient
  rw [Finset.abs_prod]
  apply Finset.prod_le_one
  · intro i _
    positivity
  · intro i _
    simpa only [Real.norm_eq_abs, hnorm] using PiLp.norm_apply_le (ω.1) (j i)

/-- Multiplying an angular test by a radial tensor coefficient preserves L². -/
theorem memLp_radialTensor_test (N : ℕ) (j : Fin N → Fin 12)
    (h : PhysicalUnitSphere → ℂ) (hh : MemLp h 2 physicalSphereMeasure) :
    MemLp (fun ω => (radialTensorCoefficient N j ω : ℂ) * h ω)
      2 physicalSphereMeasure := by
  apply hh.of_le ((Complex.continuous_ofReal.comp (continuous_radialTensorCoefficient N j)).aestronglyMeasurable.mul
    hh.aestronglyMeasurable)
  filter_upwards [] with ω
  dsimp only [Pi.mul_apply, Function.comp_apply]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (radialTensorCoefficient_abs_le N j ω)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialMeasure
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact radial Jacobian and Schwartz radial tests in dimension twelve -/

open MeasureTheory Set LineDeriv
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

/-- Schwartz radial tests remain square-integrable against the polar Jacobian. -/
theorem memLp_radialSchwartz (ψ : 𝓢(ℝ, ℂ)) :
    MemLp (fun r : PhysicalPositiveRadius => ψ r) 2 physicalRadiusMeasure := by
  have hmeas : AEStronglyMeasurable (fun r : PhysicalPositiveRadius => ψ r)
      physicalRadiusMeasure :=
    (ψ.continuous.comp continuous_subtype_val).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  change Integrable (fun r : PhysicalPositiveRadius => ‖ψ r‖ ^ 2)
    ((volume.comap Subtype.val).withDensity
      (fun r : PhysicalPositiveRadius => ENNReal.ofReal (r.1 ^ (11 : ℕ))))
  apply (integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun r : PhysicalPositiveRadius => ENNReal.ofReal (r.1 ^ (11 : ℕ))) by
      fun_prop) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  have hi : Integrable (fun r : ℝ => ‖r‖ ^ (11 : ℕ) * ‖ψ r‖ ^ 2) := by
    apply ((ψ.integrable_pow_mul volume 11).mul_const (SchwartzMap.seminorm ℝ 0 0 ψ)).mono'
      ((continuous_norm.pow 11).mul (ψ.continuous.norm.pow 2)).aestronglyMeasurable
    filter_upwards [] with r
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg r) 11) (sq_nonneg ‖ψ r‖))]
    calc
      ‖r‖ ^ 11 * ‖ψ r‖ ^ 2 = (‖r‖ ^ 11 * ‖ψ r‖) * ‖ψ r‖ := by ring
      _ ≤ (‖r‖ ^ 11 * ‖ψ r‖) * SchwartzMap.seminorm ℝ 0 0 ψ :=
        mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ ψ r) (by positivity)
  have hs : Integrable (fun r : PhysicalPositiveRadius => ‖r.1‖ ^ 11 * ‖ψ r.1‖ ^ 2)
      (volume.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (s := Ioi (0 : ℝ)) measurableSet_Ioi).mp hi.integrableOn
  apply hs.congr
  filter_upwards [] with r
  simp only [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) 11), smul_eq_mul,
    Real.norm_of_nonneg (le_of_lt r.2)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicTransport
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Angular averaging of radial transport and multiplication

These identities use the actual physical realization. They complement the
radial Laplacian identity with the other terms of the linearized generator.
-/

open MeasureTheory Set Filter
open scoped ContDiff SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem continuous_harmonicSphere (Y : E → ℂ)
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x) :
    Continuous (fun z : PhysicalUnitSphere => Y z.1) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hz : z.1 ≠ 0 := by
    have hn : ‖z.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using z.2
    intro he
    simp [he] at hn
  exact (hY z.1 hz).continuousAt.comp continuous_subtype_val.continuousAt

theorem integrable_harmonicSphere_product (Y F : E → ℂ)
    (hY : Continuous (fun z : PhysicalUnitSphere => Y z.1)) (hF : Continuous F) (r : ℝ) :
    Integrable (fun z : PhysicalUnitSphere => Y z.1 * F (r • z.1)) physicalSphereMeasure := by
  have hc : Continuous (fun z : PhysicalUnitSphere => Y z.1 * F (r • z.1)) :=
    hY.mul (hF.comp (by fun_prop : Continuous (fun z : PhysicalUnitSphere => r • z.1)))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularTail
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward weighted integral for the two circular spectral channels. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def circularTail (κ : ℝ) (hκ : 0 < κ) (g : CircularTailSpace) : CircularTailSpace :=
  (boundedRadialExteriorTail κ hκ g.1,star (boundedRadialExteriorTail κ hκ (star g.2)))

theorem circularTail_norm (κ : ℝ) (hκ : 0 < κ) (g : CircularTailSpace) :
    ‖circularTail κ hκ g‖ ≤ ‖g‖/κ := by
  change max ‖boundedRadialExteriorTail κ hκ g.1‖
    ‖star (boundedRadialExteriorTail κ hκ (star g.2))‖ ≤ _
  apply max_le
  · exact (boundedRadialExteriorTail_norm κ hκ g.1).trans
      (div_le_div_of_nonneg_right (norm_fst_le g) hκ.le)
  · rw [norm_star]
    have h := boundedRadialExteriorTail_norm κ hκ (star g.2)
    rw [norm_star] at h
    exact h.trans (div_le_div_of_nonneg_right (norm_snd_le g) hκ.le)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularField
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual bounded part of the rescaled two-channel spectral system. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralDiagonalCoefficient_norm (m : ℕ) (q : ℂ) :
    ‖spectralDiagonalCoefficient m q‖=((m : ℝ)+1)*‖q‖^(2*m) := by
  have hpow : ‖q‖^m*‖q‖^m=‖q‖^(2*m) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _ = ‖((m+1 : ℕ) : ℂ)‖*(‖q‖^m*‖q‖^m) := by
      simp only [spectralDiagonalCoefficient,norm_mul,norm_pow,norm_star]
      ring
    _ = _ := by rw [hpow,Complex.norm_natCast]; push_cast; rfl

theorem spectralCrossCoefficient_norm (m : ℕ) (hm : 1 ≤ m) (q : ℂ) :
    ‖spectralCrossCoefficient m q‖=(m : ℝ)*‖q‖^(2*m) := by
  have hpow : ‖q‖^(m+1)*‖q‖^(m-1)=‖q‖^(2*m) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _ = ‖(m : ℂ)‖*(‖q‖^(m+1)*‖q‖^(m-1)) := by
      simp only [spectralCrossCoefficient,norm_mul,norm_pow,norm_star]
      ring
    _ = _ := by rw [hpow,Complex.norm_natCast]

theorem circularBoundedField_zero (νp νm η : ℂ) (m : ℕ) (q : ℂ) :
    circularBoundedField νp νm η m q 0=0 := by
  simp [circularBoundedField]

theorem circularBoundedField_sub (νp νm η : ℂ) (m : ℕ) (q : ℂ) (z w : E₄) :
    circularBoundedField νp νm η m q (z-w)=
      circularBoundedField νp νm η m q z-circularBoundedField νp νm η m q w := by
  apply Prod.ext <;> apply Prod.ext <;> simp only [circularBoundedField,Prod.fst_sub,Prod.snd_sub]
  all_goals ring

theorem circularBoundedField_continuous (νp νm η : ℂ) (m : ℕ) :
    Continuous (fun p : ℂ × E₄ => circularBoundedField νp νm η m p.1 p.2) := by
  unfold circularBoundedField spectralDiagonalCoefficient spectralCrossCoefficient
  fun_prop

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalCoupling
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact recovery of the coupled physical spectral equation from its normalized system. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralPhysicalCircularField (νp νm η : ℂ) (m : ℕ)
    (Q : ℂ) (r : ℝ) (V : E₄) : E₄ :=
  ((V.1.2,-(11/(r : ℂ)+Complex.I*(r : ℂ)/2)*V.1.2-
      (-Complex.I*νp/2-η/(r : ℂ)^2)*V.1.1+
      spectralDiagonalCoefficient m Q*V.1.1+spectralCrossCoefficient m Q*V.2.1),
   (V.2.2,-(11/(r : ℂ)-Complex.I*(r : ℂ)/2)*V.2.2-
      (Complex.I*νm/2-η/(r : ℂ)^2)*V.2.1+
      star (spectralDiagonalCoefficient m Q)*V.2.1+
      star (spectralCrossCoefficient m Q)*V.1.1))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoerciveInverse
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Inverting the varying weighted coercive forms in the radial limit argument. -/

open InnerProductSpace
namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem spectralCoerciveInverse_equation (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (F : StrongDual ℝ E) (v : E) : B (spectralCoerciveInverse B hB F) v=F v := by
  have h := hB.continuousLinearEquivOfBilin_apply (spectralCoerciveInverse B hB F) v
  change inner ℝ (hB.continuousLinearEquivOfBilin
    (hB.continuousLinearEquivOfBilin.symm ((toDual ℝ E).symm F))) v=_ at h
  rw [ContinuousLinearEquiv.apply_symm_apply,toDual_symm_apply] at h
  exact h.symm

theorem spectralCoerciveInverse_unique (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (F : StrongDual ℝ E) (u : E) (hu : ∀ v, B u v=F v) :
    u=spectralCoerciveInverse B hB F := by
  apply hB.continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  rw [hB.continuousLinearEquivOfBilin_apply,hB.continuousLinearEquivOfBilin_apply,
    spectralCoerciveInverse_equation,hu]

theorem spectralCoerciveInverse_norm (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (c : ℝ) (hc : 0 < c) (hbound : ∀ u, c*‖u‖^2 ≤ B u u) (F : StrongDual ℝ E) :
    ‖spectralCoerciveInverse B hB F‖ ≤ ‖F‖/c := by
  let u := spectralCoerciveInverse B hB F
  have he := spectralCoerciveInverse_equation B hB F u
  have hb := hbound u
  have hf : F u ≤ ‖F‖*‖u‖ := (le_abs_self _).trans (F.le_opNorm u)
  apply (le_div_iff₀ hc).2
  by_cases hu : ‖u‖=0
  · change ‖u‖*c ≤ ‖F‖
    rw [hu,zero_mul]
    exact norm_nonneg F
  · have hu0 := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    change ‖u‖*c ≤ ‖F‖
    nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralComplexLinear
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex linear inverse of a real coercive form compatible with multiplication by i. -/

namespace DefocusingNLS

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

attribute [local instance] OAI.DefocusingNLS.instInnerProductSpaceReal_solutions
noncomputable def spectralComplexLinearOfI (T : E →L[ℝ] E)
    (hI : ∀ u, T (Complex.I • u)=Complex.I • T u) : E →L[ℂ] E where
  toFun := T
  map_add' := T.map_add
  map_smul' := by
    intro c u
    change T (c • u)=c • T u
    calc
      T (c • u)=T (c.re • u+c.im • (Complex.I • u)) := by
        congr 1
        conv_lhs => rw [← c.re_add_im]
        simp only [add_smul,mul_smul,Complex.coe_smul]
      _=c.re • T u+c.im • (Complex.I • T u) := by
        rw [map_add,T.map_smul,T.map_smul,hI]
      _=c • T u := by
        conv_rhs => rw [← c.re_add_im]
        simp only [add_smul,mul_smul,Complex.coe_smul]
  cont := T.continuous

variable [CompleteSpace E]

noncomputable def spectralHermitianInverse (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (hI : ∀ u v, B (Complex.I • u) v = -B u (Complex.I • v)) : E →L[ℂ] E :=
  let T := (spectralCoerciveInverse B hB).comp
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  spectralComplexLinearOfI T (by
    intro f
    apply Eq.symm
    apply spectralCoerciveInverse_unique B hB
    intro v
    rw [hI]
    have he := spectralCoerciveInverse_equation B hB
      (InnerProductSpace.toDual ℝ E f) (Complex.I • v)
    change B (T f) (Complex.I • v)=inner ℝ f (Complex.I • v) at he
    change -B (T f) (Complex.I • v)=inner ℝ (Complex.I • f) v
    rw [he,spectralInner_I])

end
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureMeasure
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The dimension-twelve radial volume on the fixed inner interval. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radialPressureMeasure_integral (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) :
    (∫ r, f r ∂radialPressureMeasure R)=∫ r in (0 : ℝ)..R, f r*r^11 := by
  unfold radialPressureMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),intervalIntegral.integral_of_le hR]
  calc
    _ = ∫ r in Icc (0 : ℝ) R, f r*r^11 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      change (ENNReal.ofReal ((max r 0)^11)).toReal • f r=f r*r^11
      rw [ENNReal.toReal_ofReal (by positivity),max_eq_left hr.1]
      simp only [smul_eq_mul]
      ring
    _ = _ := integral_Icc_eq_integral_Ioc

theorem radialPressureMeasure_bound (R M : ℝ) (q : ℝ → ℝ)
    (hq : ∀ r ∈ Icc 0 R, ‖q r‖ ≤ M) :
    ∀ᵐ r ∂radialPressureMeasure R, ‖q r‖ ≤ M := by
  apply (ae_withDensity_iff (by fun_prop)).2
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr _
  exact hq r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPressureConstraint
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A zero limiting step-pressure energy imposes the core constraint. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_step_pressure_constraint (R l b : ℝ) (hb : 0 < b)
    (f : ℝ → ℂ)
    (hf : Integrable (fun r => ‖f r‖^2) (radialPressureMeasure R))
    (hz : (∫ r, (Iic l).indicator (fun _ : ℝ => b) r*‖f r‖^2
      ∂radialPressureMeasure R)=0) :
    f =ᵐ[(radialPressureMeasure R).restrict (Iic l)] 0 := by
  have he : (fun r => (Iic l).indicator (fun _ : ℝ => b) r*‖f r‖^2)=
      (Iic l).indicator (fun r => b*‖f r‖^2) := by
    funext r
    by_cases hr : r ∈ Iic l <;> simp [hr]
  rw [he,integral_indicator measurableSet_Iic,integral_const_mul] at hz
  have hzero : (∫ r in Iic l, ‖f r‖^2 ∂radialPressureMeasure R)=0 :=
    (mul_eq_zero.mp hz).resolve_left hb.ne'
  have hae := (integral_eq_zero_iff_of_nonneg (fun r => sq_nonneg ‖f r‖)
    hf.integrableOn).mp hzero
  filter_upwards [hae] with r hr
  apply norm_eq_zero.mp
  have hs : ‖f r‖^2=0 := hr
  nlinarith [norm_nonneg (f r)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPressureOperator
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded radial pressure multiplication and its exact quadratic form on L². -/

open MeasureTheory
namespace DefocusingNLS
local notation "H(" R ")" => Lp ℂ 2 (radialPressureMeasure R)

theorem pressureProduct_memLp (R : ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q (radialPressureMeasure R))
    (hqb : ∀ᵐ r ∂radialPressureMeasure R, ‖q r‖ ≤ 1) (u : H(R)) :
    MemLp (fun r => q r • u r) 2 (radialPressureMeasure R) := by
  apply (Lp.memLp u).of_le_mul (hq.smul (Lp.aestronglyMeasurable u))
  filter_upwards [hqb] with r hr
  change ‖q r • u r‖ ≤ (1 : ℝ)*‖u r‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

noncomputable def spectralPressureProduct (R : ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q (radialPressureMeasure R))
    (hqb : ∀ᵐ r ∂radialPressureMeasure R, ‖q r‖ ≤ 1) (u : H(R)) : H(R) :=
  (pressureProduct_memLp R q hq hqb u).toLp (fun r => q r • u r)

theorem spectralPressureProduct_ae (R : ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q (radialPressureMeasure R))
    (hqb : ∀ᵐ r ∂radialPressureMeasure R, ‖q r‖ ≤ 1) (u : H(R)) :
    spectralPressureProduct R q hq hqb u =ᵐ[radialPressureMeasure R] (fun r => q r • u r) :=
  MemLp.coeFn_toLp _

theorem spectralPressureProduct_norm (R : ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q (radialPressureMeasure R))
    (hqb : ∀ᵐ r ∂radialPressureMeasure R, ‖q r‖ ≤ 1) (u : H(R)) :
    ‖spectralPressureProduct R q hq hqb u‖ ≤ ‖u‖ := by
  calc
    _ ≤ 1*‖u‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [spectralPressureProduct_ae R q hq hqb u,hqb] with r he hr
      rw [he,norm_smul]
      exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
    _ = _ := one_mul _

noncomputable def spectralPressureOperator (R : ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q (radialPressureMeasure R))
    (hqb : ∀ᵐ r ∂radialPressureMeasure R, ‖q r‖ ≤ 1) : H(R) →L[ℝ] H(R) :=
  let A := spectralPressureProduct R q hq hqb
  let L : H(R) →ₗ[ℝ] H(R) :=
    { toFun := A
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [spectralPressureProduct_ae R q hq hqb (u+v),
          spectralPressureProduct_ae R q hq hqb u,spectralPressureProduct_ae R q hq hqb v,
          Lp.coeFn_add u v,Lp.coeFn_add (A u) (A v)] with r hsum hu hv hin hout
        change A (u+v) r=(A u+A v : H(R)) r
        rw [hsum,hout,hin,Pi.add_apply,Pi.add_apply,hu,hv,smul_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [spectralPressureProduct_ae R q hq hqb (c • u),
          spectralPressureProduct_ae R q hq hqb u,Lp.coeFn_smul c u,
          Lp.coeFn_smul c (A u)] with r hcu hu hin hout
        change A (c • u) r=(c • A u : H(R)) r
        rw [hcu,hout,hin,Pi.smul_apply,Pi.smul_apply,hu]
        exact smul_comm (q r) c (u r) }
  L.mkContinuous 1 (fun u => by
    change ‖spectralPressureProduct R q hq hqb u‖ ≤ 1*‖u‖
    simpa only [one_mul] using spectralPressureProduct_norm R q hq hqb u)

theorem spectralPressureOperator_norm (R : ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q (radialPressureMeasure R))
    (hqb : ∀ᵐ r ∂radialPressureMeasure R, ‖q r‖ ≤ 1) :
    ‖spectralPressureOperator R q hq hqb‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖spectralPressureProduct R q hq hqb u‖ ≤ 1*‖u‖
  simpa only [one_mul] using spectralPressureProduct_norm R q hq hqb u

theorem spectralPressureOperator_quadratic (R : ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q (radialPressureMeasure R))
    (hqb : ∀ᵐ r ∂radialPressureMeasure R, ‖q r‖ ≤ 1) (u : H(R)) :
    inner ℝ (spectralPressureOperator R q hq hqb u) u=
      ∫ r, q r*‖u r‖^2 ∂radialPressureMeasure R := by
  change (∫ r, inner ℝ (spectralPressureProduct R q hq hqb u r) (u r)
    ∂radialPressureMeasure R)=_
  apply integral_congr_ae
  filter_upwards [spectralPressureProduct_ae R q hq hqb u] with r hr
  rw [hr,real_inner_smul_left,real_inner_self_eq_norm_sq]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialEnergySpace
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The completed radial H¹ energy space on the fixed twelve-dimensional ball.

The two ambient coordinates are the radial value and its weak derivative.
Taking the closure of smooth jets keeps their compatibility in the completion.
-/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

instance spectralRadialEnergy_complete (R : ℝ) : CompleteSpace (SpectralRadialEnergy R) :=
  Submodule.topologicalClosure.completeSpace _

noncomputable def spectralRadialSmoothEmbedding (R : ℝ) :
    𝓢(ℝ,ℂ) →L[ℂ] SpectralRadialEnergy R :=
  (spectralRadialSmoothJet R).codRestrict (spectralRadialEnergySubspace R) (fun f =>
    (LinearMap.range (spectralRadialSmoothJet R).toLinearMap).le_topologicalClosure ⟨f,rfl⟩)

theorem spectralRadialSmoothEmbedding_dense (R : ℝ) :
    DenseRange (spectralRadialSmoothEmbedding R) := by
  let j := spectralRadialSmoothJet R
  let ff : 𝓢(ℝ,ℂ) → closure (range j) := inclusion subset_closure ∘ rangeFactorization j
  have h : DenseRange ff :=
    ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
      rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
  exact h

theorem spectralRadialSmoothEmbedding_value (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralRadialValue R (spectralRadialSmoothEmbedding R f)=spectralRadialSmoothValue R f := rfl

theorem spectralRadialSmoothEmbedding_derivative (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralRadialDerivative R (spectralRadialSmoothEmbedding R f)=
      spectralRadialSmoothValue R (SchwartzMap.derivCLM ℂ ℂ f) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialWeightedIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_complete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complex-valued integration against the dimension-twelve radial measure. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_radial_complex_integral (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℂ) :
    (∫ r, f r ∂radialPressureMeasure R)=∫ r in (0 : ℝ)..R, (r : ℂ)^11*f r := by
  unfold radialPressureMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    intervalIntegral.integral_of_le hR]
  calc
    _ = ∫ r in Icc (0 : ℝ) R, (r : ℂ)^11*f r := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      change (ENNReal.ofReal ((max r 0)^11)).toReal • f r=(r : ℂ)^11*f r
      rw [ENNReal.toReal_ofReal (by positivity),max_eq_left hr.1]
      simp only [Complex.real_smul,Complex.ofReal_pow]
    _ = _ := integral_Icc_eq_integral_Ioc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialTraceKernel
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded dual kernels representing the outer radial trace from an annulus. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTraceKernel_ae (R : ℝ) (hR : 0 < R) (j : Fin 2) :
    spectralTraceKernel R hR j =ᵐ[radialPressureMeasure R] spectralTraceKernelValue R j :=
  MemLp.coeFn_toLp _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialTraceEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The bounded trace agrees with evaluation on the dense smooth radial core. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralTraceKernel_integral (R : ℝ) (hR : 0 < R) (j : Fin 2) (f : ℝ → ℂ) :
    (∫ r, star (spectralTraceKernelValue R j r)*f r ∂radialPressureMeasure R)=
      ∫ r in (R/2)..R, ((r-R/2 : ℝ) : ℂ)^j.val*f r := by
  rw [spectral_radial_complex_integral R hR.le,intervalIntegral.integral_of_le hR.le]
  rw [← integral_Icc_eq_integral_Ioc]
  have hsub : Icc (R/2) R ⊆ Icc (0 : ℝ) R := by
    intro r hr
    exact ⟨(by linarith [hr.1]),hr.2⟩
  calc
    _ = ∫ r in Icc (0 : ℝ) R,
        (Icc (R/2) R).indicator (fun t => ((t-R/2 : ℝ) : ℂ)^j.val*f t) r := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r _
      by_cases hr : r ∈ Icc (R/2) R
      · have hr0 : (r : ℂ) ≠ 0 := by
          exact_mod_cast (ne_of_gt (show 0 < r by linarith [hr.1]))
        simp only [spectralTraceKernelValue,indicator_of_mem hr,map_div₀,map_pow,
          Complex.star_def,Complex.conj_ofReal]
        field_simp
      · simp [spectralTraceKernelValue,hr]
    _ = ∫ r in Icc (R/2) R, ((r-R/2 : ℝ) : ℂ)^j.val*f r := by
      rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr hsub]
    _ = _ := by
      rw [intervalIntegral.integral_of_le (by linarith : R/2 ≤ R)]
      exact integral_Icc_eq_integral_Ioc

theorem spectralRadialSmoothValue_ae (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralRadialSmoothValue R f =ᵐ[radialPressureMeasure R] f :=
  BoundedContinuousFunction.coeFn_toLp 2 (radialPressureMeasure R) ℂ
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ f)

theorem spectralTraceKernel_inner_smooth (R : ℝ) (hR : 0 < R) (j : Fin 2)
    (f : 𝓢(ℝ,ℂ)) :
    inner ℂ (spectralTraceKernel R hR j) (spectralRadialSmoothValue R f)=
      ∫ r in (R/2)..R, ((r-R/2 : ℝ) : ℂ)^j.val*f r := by
  rw [L2.inner_def]
  calc
    _ = ∫ r, star (spectralTraceKernelValue R j r)*f r ∂radialPressureMeasure R := by
      apply integral_congr_ae
      filter_upwards [spectralTraceKernel_ae R hR j,spectralRadialSmoothValue_ae R f] with r hk hf
      rw [hk,hf,RCLike.inner_apply']
      rfl
    _ = _ := spectralTraceKernel_integral R hR j f

theorem spectralRadialTrace_smooth (R : ℝ) (hR : 0 < R) (f : 𝓢(ℝ,ℂ)) :
    spectralRadialTrace R hR (spectralRadialSmoothEmbedding R f)=f R := by
  change ((2/R : ℝ) : ℂ)*
    (inner ℂ (spectralTraceKernel R hR 0) (spectralRadialValue R (spectralRadialSmoothEmbedding R f))+
     inner ℂ (spectralTraceKernel R hR 1) (spectralRadialDerivative R (spectralRadialSmoothEmbedding R f)))=f R
  rw [spectralRadialSmoothEmbedding_value,spectralRadialSmoothEmbedding_derivative,
    spectralTraceKernel_inner_smooth,spectralTraceKernel_inner_smooth]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul,SchwartzMap.derivCLM_apply]
  have h := spectral_radial_trace_identity R hR f (deriv f) f.continuous
    (SchwartzMap.derivCLM ℂ ℂ f).continuous (fun r _ => f.hasDerivAt r)
  have hg : Continuous (fun r : ℝ => (r-R/2 : ℝ) • deriv f r) :=
    (continuous_id.sub continuous_const).fun_smul (SchwartzMap.derivCLM ℂ ℂ f).continuous
  rw [intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)] at h
  simp only [Complex.real_smul] at h
  rw [← h,← mul_assoc]
  have hc : ((2/R : ℝ) : ℂ)*(R/2 : ℝ)=1 := by
    have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    push_cast
    field_simp [hR0]
  rw [hc,one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialCoreSpace
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-harmonic energy pair and its closed constrained core domain. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable instance spectralRadialEnergy_realInner (R : ℝ) :
    InnerProductSpace ℝ (SpectralRadialEnergy R) :=
  InnerProductSpace.complexToReal

theorem spectralRadialPairTrace_compact (R : ℝ) (hR : 0 < R) :
    IsCompactOperator (spectralRadialPairTrace R hR) :=
  isCompactOperator_of_locallyCompactSpace_dom _

theorem coreIndicator_bound (R l : ℝ) :
    ∀ᵐ r ∂radialPressureMeasure R, ‖(Iic l).indicator (fun _ : ℝ => (1 : ℝ)) r‖ ≤ 1 := by
  apply Filter.Eventually.of_forall
  intro r
  by_cases hr : r ∈ Iic l <;> simp [hr]

noncomputable def spectralRadialCoreMask (R l : ℝ) :
    SpectralRadialL2 R →L[ℝ] SpectralRadialL2 R :=
  spectralPressureOperator R ((Iic l).indicator (fun _ : ℝ => (1 : ℝ)))
    (coreIndicator_measurable l).aestronglyMeasurable (coreIndicator_bound R l)

theorem spectralRadialCoreMask_zero (R l : ℝ) (u : SpectralRadialL2 R) :
    spectralRadialCoreMask R l u=0 ↔
      (fun r => u r) =ᵐ[(radialPressureMeasure R).restrict (Iic l)] 0 := by
  have hm := spectralPressureProduct_ae R ((Iic l).indicator (fun _ : ℝ => (1 : ℝ)))
    (coreIndicator_measurable l).aestronglyMeasurable (coreIndicator_bound R l) u
  change (fun r => spectralRadialCoreMask R l u r) =ᵐ[radialPressureMeasure R]
    (fun r => (Iic l).indicator (fun _ : ℝ => (1 : ℝ)) r • u r) at hm
  change spectralRadialCoreMask R l u=0 ↔
    ∀ᵐ r ∂(radialPressureMeasure R).restrict (Iic l), u r=0
  rw [ae_restrict_iff' measurableSet_Iic]
  constructor
  · intro hz
    have hz' := (Lp.ext_iff.mp hz).trans (Lp.coeFn_zero ℂ 2 (radialPressureMeasure R))
    filter_upwards [hm,hz'] with r hr hz hrmem
    simpa only [indicator_of_mem hrmem,one_smul,Pi.zero_apply] using hr.symm.trans hz
  · intro hz
    apply Lp.ext
    filter_upwards [hm,hz,Lp.coeFn_zero ℂ 2 (radialPressureMeasure R)] with r hr hz hzero
    rw [hr,hzero]
    by_cases hrmem : r ∈ Iic l
    · simp only [indicator_of_mem hrmem,one_smul,hz hrmem,Pi.zero_apply]
    · simp only [indicator_of_notMem hrmem,zero_smul,Pi.zero_apply]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialPrimitiveKernel
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted Volterra kernels for reconstructing a radial H¹ value from its derivative. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralPrimitiveKernel (R r : ℝ) (hr : 0 < r) : SpectralRadialL2 R :=
  (MemLp.of_bound (spectralPrimitiveKernelValue_measurable R r).aestronglyMeasurable
    ((r^11)⁻¹) (Filter.Eventually.of_forall (spectralPrimitiveKernelValue_bound R r hr))).toLp
      (spectralPrimitiveKernelValue R r)

theorem spectralPrimitiveKernel_ae (R r : ℝ) (hr : 0 < r) :
    spectralPrimitiveKernel R r hr =ᵐ[radialPressureMeasure R] spectralPrimitiveKernelValue R r :=
  MemLp.coeFn_toLp _

theorem spectralPrimitiveKernel_norm_sq (R r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    ‖spectralPrimitiveKernel R r hr‖^2 = ∫ s in r..R, (s^11)⁻¹ := by
  have hR : 0 ≤ R := hr.le.trans hrR
  calc
    _ = ∫ s, ‖spectralPrimitiveKernelValue R r s‖^2 ∂radialPressureMeasure R := by
      rw [← real_inner_self_eq_norm_sq]
      change (∫ s, inner ℝ (spectralPrimitiveKernel R r hr s) (spectralPrimitiveKernel R r hr s)
        ∂radialPressureMeasure R)=_
      apply integral_congr_ae
      filter_upwards [spectralPrimitiveKernel_ae R r hr] with s hs
      rw [hs,real_inner_self_eq_norm_sq]
    _ = ∫ s in Icc (0 : ℝ) R, ‖spectralPrimitiveKernelValue R r s‖^2*s^11 := by
      rw [radialPressureMeasure_integral R hR,intervalIntegral.integral_of_le hR,
        integral_Icc_eq_integral_Ioc]
    _ = ∫ s in Icc (0 : ℝ) R, (Icc r R).indicator (fun t => (t^11)⁻¹) s := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s _
      by_cases hs : s ∈ Icc r R
      · have hs0 : 0 < s := hr.trans_le hs.1
        simp only [spectralPrimitiveKernelValue,indicator_of_mem hs,norm_inv,norm_pow,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs0]
        field_simp
      · simp [spectralPrimitiveKernelValue,hs]
    _ = ∫ s in Icc r R, (s^11)⁻¹ := by
      rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
      have hi : Icc r R ∩ Icc (0 : ℝ) R=Icc r R :=
        inter_eq_left.mpr (fun _ hs => ⟨hr.le.trans hs.1,hs.2⟩)
      rw [hi]
    _ = _ := by
      rw [intervalIntegral.integral_of_le hrR]
      exact integral_Icc_eq_integral_Ioc

theorem spectralPrimitiveKernel_norm_sq_bound (R r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    ‖spectralPrimitiveKernel R r hr‖^2 ≤ (r^10)⁻¹/10 := by
  rw [spectralPrimitiveKernel_norm_sq R r hr hrR]
  have hzero : (0 : ℝ) ∉ uIcc r R := by
    rw [uIcc_of_le hrR]
    intro h
    exact (not_le_of_gt hr) h.1
  have he := integral_zpow (a := r) (b := R) (n := (-11 : ℤ))
    (Or.inr ⟨by norm_num,hzero⟩)
  norm_num only [show (-11 : ℤ)+1 = -10 by norm_num,Int.cast_neg,Int.cast_ofNat,
    zpow_neg,zpow_ofNat] at he
  rw [he]
  have hnonneg : 0 ≤ (R^10)⁻¹ := inv_nonneg.mpr (pow_nonneg (hr.le.trans hrR) _)
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialPrimitiveEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded positive-radius evaluation and the weighted Volterra reconstruction. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralPrimitiveKernel_integral (R r : ℝ) (hr : 0 < r) (hrR : r ≤ R)
    (f : ℝ → ℂ) :
    (∫ s, star (spectralPrimitiveKernelValue R r s)*f s ∂radialPressureMeasure R)=
      ∫ s in r..R, f s := by
  rw [spectral_radial_complex_integral R (hr.le.trans hrR),
    intervalIntegral.integral_of_le (hr.le.trans hrR),← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ s in Icc (0 : ℝ) R, (Icc r R).indicator f s := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s _
      by_cases hs : s ∈ Icc r R
      · have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (hr.trans_le hs.1).ne'
        simp only [spectralPrimitiveKernelValue,indicator_of_mem hs,map_inv₀,map_pow,
          Complex.star_def,Complex.conj_ofReal]
        field_simp
      · simp [spectralPrimitiveKernelValue,hs]
    _ = ∫ s in Icc r R, f s := by
      rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
      have hi : Icc r R ∩ Icc (0 : ℝ) R=Icc r R :=
        inter_eq_left.mpr (fun _ hs => ⟨hr.le.trans hs.1,hs.2⟩)
      rw [hi]
    _ = _ := by
      rw [intervalIntegral.integral_of_le hrR]
      exact integral_Icc_eq_integral_Ioc

theorem spectralPrimitiveKernel_inner_smooth (R r : ℝ) (hr : 0 < r) (hrR : r ≤ R)
    (f : 𝓢(ℝ,ℂ)) :
    inner ℂ (spectralPrimitiveKernel R r hr) (spectralRadialSmoothValue R f)=
      ∫ s in r..R, f s := by
  rw [L2.inner_def]
  calc
    _ = ∫ s, star (spectralPrimitiveKernelValue R r s)*f s ∂radialPressureMeasure R := by
      apply integral_congr_ae
      filter_upwards [spectralPrimitiveKernel_ae R r hr,spectralRadialSmoothValue_ae R f] with s hk hf
      rw [hk,hf,RCLike.inner_apply']
      rfl
    _ = _ := spectralPrimitiveKernel_integral R r hr hrR f

noncomputable def spectralRadialPointValue (R : ℝ) (hR : 0 < R) (r : ℝ) (hr : 0 < r) :
    SpectralRadialEnergy R →L[ℂ] ℂ :=
  spectralRadialTrace R hR-
    (innerSL ℂ (spectralPrimitiveKernel R r hr)).comp (spectralRadialDerivative R)

theorem spectralRadialPointValue_smooth (R : ℝ) (hR : 0 < R) (r : ℝ)
    (hr : 0 < r) (hrR : r ≤ R) (f : 𝓢(ℝ,ℂ)) :
    spectralRadialPointValue R hR r hr (spectralRadialSmoothEmbedding R f)=f r := by
  change spectralRadialTrace R hR (spectralRadialSmoothEmbedding R f)-
    inner ℂ (spectralPrimitiveKernel R r hr)
      (spectralRadialDerivative R (spectralRadialSmoothEmbedding R f))=f r
  rw [spectralRadialTrace_smooth,spectralRadialSmoothEmbedding_derivative,
    spectralPrimitiveKernel_inner_smooth R r hr hrR]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrR
    f.continuous.continuousOn (fun s _ => f.hasDerivAt s)
    ((SchwartzMap.derivCLM ℂ ℂ f).continuous.intervalIntegrable r R)
  change (∫ s in r..R, (SchwartzMap.derivCLM ℂ ℂ f) s)=f R-f r at h
  rw [h]
  abel

theorem spectralRadialPointValue_difference_bound (R : ℝ) (hR : 0 < R)
    (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) (u : SpectralRadialEnergy R) :
    ‖spectralRadialPointValue R hR r hr u-spectralRadialTrace R hR u‖^2 ≤
      ((r^10)⁻¹/10)*‖spectralRadialDerivative R u‖^2 := by
  have hn := norm_inner_le_norm (𝕜 := ℂ) (spectralPrimitiveKernel R r hr) (spectralRadialDerivative R u)
  have hk := spectralPrimitiveKernel_norm_sq_bound R r hr hrR
  change ‖(spectralRadialTrace R hR u-
    inner ℂ (spectralPrimitiveKernel R r hr) (spectralRadialDerivative R u))-
      spectralRadialTrace R hR u‖^2 ≤ _
  rw [sub_sub_cancel_left,norm_neg]
  calc
    _ ≤ (‖spectralPrimitiveKernel R r hr‖*‖spectralRadialDerivative R u‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = ‖spectralPrimitiveKernel R r hr‖^2*‖spectralRadialDerivative R u‖^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (sq_nonneg _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialDominatingWeight
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An integrable bound for the squared positive-radius evaluation norm. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectral_radial_inverse_tenth_integrable (R : ℝ) :
    Integrable (fun r : ℝ => (r^10)⁻¹) (radialPressureMeasure R) := by
  unfold radialPressureMeasure
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hi : Integrable (fun r : ℝ => r) (volume.restrict (Icc 0 R)) :=
    continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [ENNReal.toReal_ofReal (by positivity),max_eq_left hr.1]
  change r=r^11*(r^10)⁻¹
  by_cases h : r=0
  · simp [h]
  · field_simp

noncomputable def spectralRadialEvaluationWeight (R : ℝ) (hR : 0 < R) (r : ℝ) : ℝ :=
  2*‖spectralRadialTrace R hR‖^2+(r^10)⁻¹/5

theorem spectralRadialEvaluationWeight_integrable (R : ℝ) (hR : 0 < R) :
    Integrable (spectralRadialEvaluationWeight R hR) (radialPressureMeasure R) :=
  (integrable_const _).add ((spectral_radial_inverse_tenth_integrable R).div_const 5)

theorem spectralRadialPointValue_sq_bound (R : ℝ) (hR : 0 < R) (r : ℝ)
    (hr : 0 < r) (hrR : r ≤ R) (u : SpectralRadialEnergy R) :
    ‖spectralRadialPointValue R hR r hr u‖^2 ≤ spectralRadialEvaluationWeight R hR r*‖u‖^2 := by
  have hd := spectralRadialPointValue_difference_bound R hR r hr hrR u
  have he := spectralRadialEnergy_norm_sq R u
  have hD : ‖spectralRadialDerivative R u‖^2 ≤ ‖u‖^2 := by
    nlinarith [sq_nonneg ‖spectralRadialValue R u‖]
  have ha : 0 ≤ (r^10)⁻¹/10 := by positivity
  have hd' : ‖spectralRadialPointValue R hR r hr u-spectralRadialTrace R hR u‖^2 ≤
      ((r^10)⁻¹/10)*‖u‖^2 := hd.trans (mul_le_mul_of_nonneg_left hD ha)
  have ht := (spectralRadialTrace R hR).le_opNorm u
  have ht' : ‖spectralRadialTrace R hR u‖^2 ≤ ‖spectralRadialTrace R hR‖^2*‖u‖^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) ht 2
  have htri : ‖spectralRadialPointValue R hR r hr u‖ ≤
      ‖spectralRadialPointValue R hR r hr u-spectralRadialTrace R hR u‖+
        ‖spectralRadialTrace R hR u‖ := norm_le_norm_sub_add _ _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  unfold spectralRadialEvaluationWeight
  nlinarith [sq_nonneg (‖spectralRadialPointValue R hR r hr u-spectralRadialTrace R hR u‖-
    ‖spectralRadialTrace R hR u‖)]

theorem spectralRadialSmooth_sq_bound (R : ℝ) (hR : 0 < R) (r : ℝ)
    (hr : 0 < r) (hrR : r ≤ R) (f : 𝓢(ℝ,ℂ)) :
    ‖f r‖^2 ≤ spectralRadialEvaluationWeight R hR r*‖spectralRadialSmoothEmbedding R f‖^2 := by
  rw [← spectralRadialPointValue_smooth R hR r hr hrR f]
  exact spectralRadialPointValue_sq_bound R hR r hr hrR _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialSmoothCompact
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weakly null bounded smooth radial jets converge strongly in volume L². -/

open Set MeasureTheory Filter Topology
open scoped SchwartzMap
namespace DefocusingNLS

theorem radialPressureMeasure_ae_positive (R : ℝ) :
    ∀ᵐ r ∂radialPressureMeasure R, 0 < r ∧ r ≤ R := by
  unfold radialPressureMeasure
  apply (ae_withDensity_iff (by fun_prop)).2
  have hn : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by
    simp only [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Icc,hn.filter_mono ae_restrict_le] with r hr hne _
  exact ⟨lt_of_le_of_ne hr.1 (Ne.symm hne),hr.2⟩

theorem spectralRadialSmoothValue_norm_sq (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    ‖spectralRadialSmoothValue R f‖^2=∫ r, ‖f r‖^2 ∂radialPressureMeasure R := by
  rw [← real_inner_self_eq_norm_sq]
  change (∫ r, inner ℝ (spectralRadialSmoothValue R f r) (spectralRadialSmoothValue R f r)
    ∂radialPressureMeasure R)=_
  apply integral_congr_ae
  filter_upwards [spectralRadialSmoothValue_ae R f] with r hr
  rw [hr,real_inner_self_eq_norm_sq]

theorem spectralRadialSmooth_weakNull_volume (R : ℝ) (hR : 0 < R)
    (f : ℕ → 𝓢(ℝ,ℂ)) (M : ℝ)
    (hf : ∀ n, ‖spectralRadialSmoothEmbedding R (f n)‖ ≤ M)
    (hweak : ∀ L : SpectralRadialEnergy R →L[ℂ] ℂ,
      Tendsto (fun n => L (spectralRadialSmoothEmbedding R (f n))) atTop (𝓝 0)) :
    Tendsto (fun n => spectralRadialSmoothValue R (f n)) atTop (𝓝 0) := by
  let B := fun r => spectralRadialEvaluationWeight R hR r*M^2
  have hB : Integrable B (radialPressureMeasure R) :=
    (spectralRadialEvaluationWeight_integrable R hR).mul_const _
  have hbound (n : ℕ) : ∀ᵐ r ∂radialPressureMeasure R, ‖‖f n r‖^2‖ ≤ B r := by
    filter_upwards [radialPressureMeasure_ae_positive R] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hb := spectralRadialSmooth_sq_bound R hR r hr.1 hr.2 (f n)
    apply hb.trans
    have hw : 0 ≤ spectralRadialEvaluationWeight R hR r := by
      unfold spectralRadialEvaluationWeight
      positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf n) 2) hw
  have hp : ∀ᵐ r ∂radialPressureMeasure R,
      Tendsto (fun n => ‖f n r‖^2) atTop (𝓝 0) := by
    filter_upwards [radialPressureMeasure_ae_positive R] with r hr
    have ht := hweak (spectralRadialPointValue R hR r hr.1)
    simp only [spectralRadialPointValue_smooth R hR r hr.1 hr.2] at ht
    simpa only [norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using ht.norm.pow 2
  have hi : Tendsto (fun n => ∫ r, ‖f n r‖^2 ∂radialPressureMeasure R) atTop (𝓝 0) := by
    have hm (n : ℕ) : AEStronglyMeasurable (fun r => ‖f n r‖^2) (radialPressureMeasure R) := by
      fun_prop
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence B
      hm hB hbound hp
  have hs : Tendsto (fun n => ‖spectralRadialSmoothValue R (f n)‖^2) atTop (𝓝 0) := by
    simpa only [spectralRadialSmoothValue_norm_sq] using hi
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialVolumeWeak
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Extend smooth-core volume compactness to the completed radial H¹ domain. -/

open Filter Topology Set
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralRadialVolume_weakNull (R : ℝ) (hR : 0 < R)
    (u : ℕ → SpectralRadialEnergy R) (M : ℝ) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ L : SpectralRadialEnergy R →L[ℂ] ℂ,
      Tendsto (fun n => L (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => spectralRadialValue R (u n)) atTop (𝓝 0) := by
  have happrox (n : ℕ) : ∃ f : 𝓢(ℝ,ℂ),
      dist (u n) (spectralRadialSmoothEmbedding R f) < 1/((n : ℝ)+1) :=
    (spectralRadialSmoothEmbedding_dense R).exists_dist_lt (u n) (by positivity)
  choose f hf using happrox
  have herr : Tendsto (fun n => spectralRadialSmoothEmbedding R (f n)-u n) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    simpa only [dist_eq_norm,norm_sub_rev] using (hf n).le
  have hbound (n : ℕ) : ‖spectralRadialSmoothEmbedding R (f n)‖ ≤ M+1 := by
    have hsmall : 1/((n : ℝ)+1) ≤ 1 := by
      apply (div_le_one (by positivity)).2
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have htri := norm_le_norm_sub_add (spectralRadialSmoothEmbedding R (f n)) (u n)
    have he : ‖spectralRadialSmoothEmbedding R (f n)-u n‖ ≤ 1/((n : ℝ)+1) := by
      simpa only [dist_eq_norm,norm_sub_rev] using (hf n).le
    linarith [hu n]
  have hweakf (L : SpectralRadialEnergy R →L[ℂ] ℂ) :
      Tendsto (fun n => L (spectralRadialSmoothEmbedding R (f n))) atTop (𝓝 0) := by
    have he := L.continuous.continuousAt.tendsto.comp herr
    have h := he.add (hweak L)
    simpa only [Function.comp_def,map_sub,map_zero,sub_add_cancel,zero_add] using h
  have hfvol := spectralRadialSmooth_weakNull_volume R hR f (M+1) hbound hweakf
  have hevol := (spectralRadialValue R).continuous.continuousAt.tendsto.comp herr
  have h := hfvol.sub hevol
  simpa only [Function.comp_def,map_sub,map_zero,spectralRadialSmoothEmbedding_value,
    sub_sub_cancel,sub_self] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialVolumeCompact
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial H¹ volume observation is a compact operator. -/

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace DefocusingNLS

theorem spectralRadialValue_compact (R : ℝ) (hR : 0 < R) :
    IsCompactOperator (spectralRadialValue R) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : MeasureTheory.IsSeparable (radialPressureMeasure R) := inferInstance
  let : TopologicalSpace.SeparableSpace (SpectralRadialEnergy R) := inferInstance
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (spectralRadialValue R).toLinearMap zero_lt_one).mpr
  refine ⟨spectralRadialValue R '' Metric.closedBall 0 1,?_,subset_rfl⟩
  apply IsSeqCompact.isCompact
  intro f hf
  choose u hu hfu using hf
  have hub (n : ℕ) : ‖u n‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hu n
  obtain ⟨v,hv,φ,hφ,ht⟩ := spectralHilbert_weak_subsequence u 1 hub
  refine ⟨spectralRadialValue R v,⟨v,?_,rfl⟩,φ,hφ,?_⟩
  · simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  · have hdiff (n : ℕ) : ‖u (φ n)-v‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hub (φ n)])
    have hweak (L : SpectralRadialEnergy R →L[ℂ] ℂ) :
        Tendsto (fun n => L (u (φ n)-v)) atTop (𝓝 0) := by
      simpa only [map_sub,sub_self] using (ht L).sub_const (L v)
    have hz := spectralRadialVolume_weakNull R hR (fun n => u (φ n)-v) 2 hdiff hweak
    have h := hz.add_const (spectralRadialValue R v)
    simpa only [map_sub,sub_add_cancel,zero_add,hfu,Function.comp_def] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialObservation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compact volume-plus-boundary observation in a fixed spherical harmonic. -/

namespace DefocusingNLS

theorem spectralRadialPairValue_compact (R : ℝ) (hR : 0 < R) :
    IsCompactOperator (spectralRadialPairValue R) := by
  exact compact_pair _ _
    ((spectralRadialValue_compact R hR).comp_clm
      (WithLp.fstL 2 ℂ (SpectralRadialEnergy R) (SpectralRadialEnergy R)))
    ((spectralRadialValue_compact R hR).comp_clm
      (WithLp.sndL 2 ℂ (SpectralRadialEnergy R) (SpectralRadialEnergy R)))

theorem spectralRadialObservation_compact (R : ℝ) (hR : 0 < R) :
    IsCompactOperator (spectralRadialObservation R hR) :=
  compact_pair _ _ (spectralRadialPairValue_compact R hR) (spectralRadialPairTrace_compact R hR)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Completed fixed-harmonic energy, including its exact angular-gradient contribution. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

noncomputable instance spectralHarmonicEnergy_realInner (ell : ℕ) (R : ℝ) :
    InnerProductSpace ℝ (SpectralHarmonicEnergy ell R) := InnerProductSpace.complexToReal

noncomputable def spectralHarmonicSmoothEmbedding (ell : ℕ) (R : ℝ) :
    𝓢(ℝ,ℂ) →L[ℂ] SpectralHarmonicEnergy ell R :=
  (spectralSmoothHarmonicJet ell R).codRestrict (spectralHarmonicSubspace ell R) (fun f =>
    (LinearMap.range (spectralSmoothHarmonicJet ell R).toLinearMap).le_topologicalClosure ⟨f,rfl⟩)

theorem spectralHarmonicAngularValue_smooth (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicAngularValue ell R (spectralHarmonicSmoothEmbedding ell R f)=
      ((Real.sqrt ((ell : ℝ)*(ell+10)) : ℝ) : ℂ) • spectralSmoothAngularValue R f := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicObservation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-harmonic pair space, compact observation, and closed core constraint. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicObservation_compact (ell : ℕ) (R : ℝ) (hR : 0 < R) :
    IsCompactOperator (spectralHarmonicObservation ell R hR) :=
  (spectralRadialObservation_compact R hR).comp_clm _

noncomputable def spectralHarmonicCoreSubspace (ell : ℕ) (R l : ℝ) :
    Submodule ℝ (SpectralHarmonicPair ell R) :=
  ((spectralRadialCoreMask R l).comp (spectralHarmonicFirstValue ell R)).ker

noncomputable abbrev SpectralHarmonicCore (ell : ℕ) (R l : ℝ) :=
  spectralHarmonicCoreSubspace ell R l

noncomputable instance spectralHarmonicCore_normedSpace (ell : ℕ) (R l : ℝ) :
    NormedSpace ℝ (SpectralHarmonicCore ell R l) := Submodule.normedSpace _

instance spectralHarmonicCore_complete (ell : ℕ) (R l : ℝ) :
    CompleteSpace (SpectralHarmonicCore ell R l) := by
  change CompleteSpace (((spectralRadialCoreMask R l).comp
    (spectralHarmonicFirstValue ell R)).ker)
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

theorem spectralHarmonicCore_mem (ell : ℕ) (R l : ℝ) (u : SpectralHarmonicPair ell R) :
    u ∈ spectralHarmonicCoreSubspace ell R l ↔
      (fun r => spectralHarmonicFirstValue ell R u r) =ᵐ[
        (radialPressureMeasure R).restrict (Iic l)] 0 :=
  spectralRadialCoreMask_zero R l (spectralHarmonicFirstValue ell R u)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralL2Multiplier
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded real weights on the two radial L² measures used by the harmonic form. -/

open MeasureTheory
namespace DefocusingNLS

theorem spectralL2Multiplier_quadratic (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M) (u : Lp ℂ 2 μ) :
    inner ℝ (spectralL2Multiplier μ q hq M hb u) u=∫ r, q r*‖u r‖^2 ∂μ := by
  change (∫ r, inner ℝ (spectralL2Weight μ q hq M hb u r) (u r) ∂μ)=_
  apply integral_congr_ae
  filter_upwards [spectralL2Weight_ae μ q hq M hb u] with r hr
  rw [hr,real_inner_smul_left,real_inner_self_eq_norm_sq]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoercivePenalty
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform inverse and pressure estimates with a varying coercive base form. -/

open InnerProductSpace
namespace DefocusingNLS

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace E]

noncomputable def spectralCoercivePenaltyInverse (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ) (hc : 0 < c) (hB : ∀ u, c*‖u‖^2 ≤ B u u)
    (V : E →L[ℝ] H) (P : H →L[ℝ] H) (hP : ∀ x, 0 ≤ inner ℝ (P x) x)
    (a : ℝ) (ha : 0 < a) : StrongDual ℝ E →L[ℝ] E :=
  spectralCoerciveInverse _ (spectralCoercivePenaltyForm_coercive B c hc hB V P hP a ha)

theorem spectralCoercivePenaltyInverse_norm (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ) (hc : 0 < c) (hB : ∀ u, c*‖u‖^2 ≤ B u u)
    (V : E →L[ℝ] H) (P : H →L[ℝ] H) (hP : ∀ x, 0 ≤ inner ℝ (P x) x)
    (a : ℝ) (ha : 0 < a) (F : StrongDual ℝ E) :
    ‖spectralCoercivePenaltyInverse B c hc hB V P hP a ha F‖ ≤ ‖F‖/c :=
  spectralCoerciveInverse_norm _ _ c hc
    (spectralCoercivePenaltyForm_lower B c hB V P hP a ha) F

theorem spectralCoercivePenaltyInverse_energy (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ) (hc : 0 < c) (hB : ∀ u, c*‖u‖^2 ≤ B u u)
    (V : E →L[ℝ] H) (P : H →L[ℝ] H) (hP : ∀ x, 0 ≤ inner ℝ (P x) x)
    (a : ℝ) (ha : 0 < a) (F : StrongDual ℝ E) :
    inner ℝ (P (V (spectralCoercivePenaltyInverse B c hc hB V P hP a ha F)))
      (V (spectralCoercivePenaltyInverse B c hc hB V P hP a ha F)) ≤ a*‖F‖^2/c := by
  let u := spectralCoercivePenaltyInverse B c hc hB V P hP a ha F
  have he := spectralCoerciveInverse_equation (spectralCoercivePenaltyForm B V P a)
    (spectralCoercivePenaltyForm_coercive B c hc hB V P hP a ha) F u
  change spectralCoercivePenaltyForm B V P a u u=F u at he
  rw [spectralCoercivePenaltyForm_apply] at he
  have hbu : 0 ≤ B u u := (mul_nonneg hc.le (sq_nonneg ‖u‖)).trans (hB u)
  have hn := spectralCoercivePenaltyInverse_norm B c hc hB V P hP a ha F
  have hf : F u ≤ ‖F‖*‖u‖ := (le_abs_self _).trans (F.le_opNorm u)
  calc
    inner ℝ (P (V u)) (V u) = a*(a⁻¹*inner ℝ (P (V u)) (V u)) := by
      rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    _ ≤ a*(F u) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    _ ≤ a*(‖F‖*‖u‖) := mul_le_mul_of_nonneg_left hf ha.le
    _ ≤ a*(‖F‖*(‖F‖/c)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hn (norm_nonneg F)) ha.le
    _ = a*‖F‖^2/c := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPressureConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weak-star pressure convergence may be paired with strongly varying L² states. -/

open MeasureTheory Filter Topology Set
namespace DefocusingNLS
local notation "H(" R ")" => Lp ℂ 2 (radialPressureMeasure R)

theorem spectral_pressure_energy_convergence (R : ℝ) (p : ℕ → ℝ → ℝ) (p₀ : ℝ → ℝ)
    (hp : ∀ n, AEStronglyMeasurable (p n) (radialPressureMeasure R))
    (hpb : ∀ n, ∀ᵐ r ∂radialPressureMeasure R, ‖p n r‖ ≤ 1)
    (hweak : ∀ φ : ℝ → ℝ, Integrable φ (radialPressureMeasure R) →
      Tendsto (fun n => ∫ r, p n r*φ r ∂radialPressureMeasure R) atTop
        (𝓝 (∫ r, p₀ r*φ r ∂radialPressureMeasure R)))
    (u : ℕ → H(R)) (v : H(R)) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => ∫ r, p n r*‖u n r‖^2 ∂radialPressureMeasure R) atTop
      (𝓝 (∫ r, p₀ r*‖v r‖^2 ∂radialPressureMeasure R)) := by
  let P := fun n => spectralPressureOperator R (p n) (hp n) (hpb n)
  have hv : Integrable (fun r => ‖v r‖^2) (radialPressureMeasure R) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hfixed : Tendsto (fun n => inner ℝ (P n v) v) atTop
      (𝓝 (∫ r, p₀ r*‖v r‖^2 ∂radialPressureMeasure R)) := by
    simpa only [P,spectralPressureOperator_quadratic] using hweak (fun r => ‖v r‖^2) hv
  have h := spectral_quadratic_tendsto P 1 zero_le_one
    (fun n => spectralPressureOperator_norm R (p n) (hp n) (hpb n)) u v hu _ hfixed
  simpa only [P,spectralPressureOperator_quadratic] using h

theorem spectral_pressure_core_constraint (R l b : ℝ) (hb : 0 < b)
    (p : ℕ → ℝ → ℝ)
    (hp : ∀ n, AEStronglyMeasurable (p n) (radialPressureMeasure R))
    (hpb : ∀ n, ∀ᵐ r ∂radialPressureMeasure R, ‖p n r‖ ≤ 1)
    (hweak : ∀ φ : ℝ → ℝ, Integrable φ (radialPressureMeasure R) →
      Tendsto (fun n => ∫ r, p n r*φ r ∂radialPressureMeasure R) atTop
        (𝓝 (∫ r, (Iic l).indicator (fun _ : ℝ => b) r*φ r ∂radialPressureMeasure R)))
    (u : ℕ → H(R)) (v : H(R)) (hu : Tendsto u atTop (𝓝 v))
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (K : ℝ)
    (henergy : ∀ n, 0 ≤ (∫ r, p n r*‖u n r‖^2 ∂radialPressureMeasure R) ∧
      (∫ r, p n r*‖u n r‖^2 ∂radialPressureMeasure R) ≤ K*a n) :
    (fun r => v r) =ᵐ[(radialPressureMeasure R).restrict (Iic l)] 0 := by
  have hlimit := spectral_pressure_energy_convergence R p
    ((Iic l).indicator (fun _ : ℝ => b)) hp hpb hweak u v hu
  have hz : Tendsto (fun n => ∫ r, p n r*‖u n r‖^2 ∂radialPressureMeasure R)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (henergy n).1) (fun n => (henergy n).2)
    simpa only [mul_zero] using tendsto_const_nhds.mul ha
  apply spectral_step_pressure_constraint R l b hb _
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v))
  exact tendsto_nhds_unique hlimit hz

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralContinuousWeight
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuous positive mass densities yield the coefficients of the harmonic form. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem angular_bound (R M : ℝ) (q : ℝ → ℝ)
    (hq : ∀ r ∈ Icc 0 R, ‖q r‖ ≤ M) :
    ∀ᵐ r ∂spectralAngularMeasure R, ‖q r‖ ≤ M := by
  unfold spectralAngularMeasure
  apply (ae_withDensity_iff (by fun_prop)).2
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr _
  exact hq r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialIntervalKernel
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local Volterra kernels and their interval-length bound away from the origin. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralRadialMeasure_singleton (R r : ℝ) : radialPressureMeasure R {r}=0 := by
  exact (withDensity_absolutelyContinuous (volume.restrict (Icc (0 : ℝ) R))
    (fun s : ℝ => ENNReal.ofReal ((max s 0)^11))) (by simp)

noncomputable def spectralRadialIntervalKernel (R l r : ℝ) (hl : 0 < l) : SpectralRadialL2 R :=
  (MemLp.of_bound (spectralPrimitiveKernelValue_measurable r l).aestronglyMeasurable
    ((l^11)⁻¹) (Filter.Eventually.of_forall (spectralPrimitiveKernelValue_bound r l hl))).toLp
      (spectralPrimitiveKernelValue r l)

theorem spectralRadialIntervalKernel_ae (R l r : ℝ) (hl : 0 < l) :
    spectralRadialIntervalKernel R l r hl =ᵐ[radialPressureMeasure R] spectralPrimitiveKernelValue r l :=
  MemLp.coeFn_toLp _

theorem spectralRadialIntervalKernel_norm_sq (R l r : ℝ) (hl : 0 < l)
    (hlr : l ≤ r) (hrR : r ≤ R) :
    ‖spectralRadialIntervalKernel R l r hl‖^2=∫ s in l..r, (s^11)⁻¹ := by
  calc
    _ = ∫ s, ‖spectralPrimitiveKernelValue r l s‖^2 ∂radialPressureMeasure R := by
      rw [← real_inner_self_eq_norm_sq]
      change (∫ s, inner ℝ (spectralRadialIntervalKernel R l r hl s)
        (spectralRadialIntervalKernel R l r hl s) ∂radialPressureMeasure R)=_
      apply integral_congr_ae
      filter_upwards [spectralRadialIntervalKernel_ae R l r hl] with s hs
      rw [hs,real_inner_self_eq_norm_sq]
    _ = ∫ s in Icc (0 : ℝ) R, ‖spectralPrimitiveKernelValue r l s‖^2*s^11 := by
      rw [radialPressureMeasure_integral R (hl.le.trans (hlr.trans hrR)),
        intervalIntegral.integral_of_le (hl.le.trans (hlr.trans hrR)),integral_Icc_eq_integral_Ioc]
    _ = ∫ s in Icc (0 : ℝ) R, (Icc l r).indicator (fun s => (s^11)⁻¹) s := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s _
      by_cases hs : s ∈ Icc l r
      · have hs0 := hl.trans_le hs.1
        simp only [spectralPrimitiveKernelValue,indicator_of_mem hs,norm_inv,norm_pow,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs0]
        field_simp
      · simp [spectralPrimitiveKernelValue,hs]
    _ = ∫ s in Icc l r, (s^11)⁻¹ := by
      rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
      have hset : Icc l r ∩ Icc (0 : ℝ) R=Icc l r :=
        inter_eq_left.mpr (fun _ hs => ⟨hl.le.trans hs.1,hs.2.trans hrR⟩)
      rw [hset]
    _ = _ := by rw [intervalIntegral.integral_of_le hlr,integral_Icc_eq_integral_Ioc]

theorem spectralRadialIntervalKernel_bound (R l r : ℝ) (hl : 0 < l)
    (hlr : l ≤ r) (hrR : r ≤ R) :
    ‖spectralRadialIntervalKernel R l r hl‖^2 ≤ (r-l)*(l^11)⁻¹ := by
  rw [spectralRadialIntervalKernel_norm_sq R l r hl hlr hrR]
  have hi : IntervalIntegrable (fun s : ℝ => (s^11)⁻¹) volume l r := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlr
    exact (continuous_id.pow 11).continuousOn.inv₀
      (fun s hs => (pow_pos (hl.trans_le hs.1) 11).ne')
  have h := intervalIntegral.integral_mono_on hlr hi (intervalIntegrable_const)
    (fun s (hs : s ∈ Icc l r) => inv_anti₀ (pow_pos hl 11) (pow_le_pow_left₀ hl.le hs.1 11))
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using h

theorem spectralRadialIntervalKernel_eq_sub (R l r : ℝ) (hl : 0 < l)
    (hlr : l ≤ r) (hrR : r ≤ R) :
    spectralRadialIntervalKernel R l r hl=
      spectralPrimitiveKernel R l hl-spectralPrimitiveKernel R r (hl.trans_le hlr) := by
  apply Lp.ext
  have hn : ∀ᵐ s ∂radialPressureMeasure R, s ≠ r := by
    simp only [ae_iff]
    simpa using spectralRadialMeasure_singleton R r
  filter_upwards [spectralRadialIntervalKernel_ae R l r hl,
    spectralPrimitiveKernel_ae R l hl,spectralPrimitiveKernel_ae R r (hl.trans_le hlr),
    Lp.coeFn_sub (spectralPrimitiveKernel R l hl) (spectralPrimitiveKernel R r (hl.trans_le hlr)),hn]
    with s hi hlv hrv hsub hne
  rw [hi,hsub,Pi.sub_apply,hlv,hrv]
  by_cases hls : l ≤ s
  · by_cases hsr : s < r
    · have hsR : s ≤ R := hsr.le.trans hrR
      simp [spectralPrimitiveKernelValue,mem_Icc,hls,hsr.le,hsR,not_le.mpr hsr]
    · have hrs : r < s := lt_of_le_of_ne (not_lt.mp hsr) (Ne.symm hne)
      by_cases hsR : s ≤ R <;>
        simp [spectralPrimitiveKernelValue,mem_Icc,hls,hrs.le,hsR,not_le.mpr hrs]
  · have hrs : ¬r ≤ s := fun h => hls (hlr.trans h)
    simp [spectralPrimitiveKernelValue,mem_Icc,hls,hrs]

theorem spectralRadialPointValue_increment (R l r : ℝ) (hR : 0 < R) (hl : 0 < l)
    (hlr : l ≤ r) (hrR : r ≤ R) (u : SpectralRadialEnergy R) :
    spectralRadialPointValue R hR r (hl.trans_le hlr) u-spectralRadialPointValue R hR l hl u=
      inner ℂ (spectralRadialIntervalKernel R l r hl) (spectralRadialDerivative R u) := by
  rw [spectralRadialIntervalKernel_eq_sub R l r hl hlr hrR,inner_sub_left]
  change (_-inner ℂ (spectralPrimitiveKernel R r (hl.trans_le hlr)) (spectralRadialDerivative R u))-
    (_-inner ℂ (spectralPrimitiveKernel R l hl) (spectralRadialDerivative R u))=_
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialLocalEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local derivative energy controls radial increments across the cutoff collar. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem intervalMask_bound (R l r : ℝ) :
    ∀ᵐ s ∂radialPressureMeasure R, ‖(Icc l r).indicator (fun _ : ℝ => (1 : ℝ)) s‖ ≤ 1 := by
  apply Filter.Eventually.of_forall
  intro s
  by_cases hs : s ∈ Icc l r <;> simp [hs]

noncomputable def spectralRadialIntervalMask (R l r : ℝ) :
    SpectralRadialL2 R →L[ℝ] SpectralRadialL2 R :=
  spectralPressureOperator R ((Icc l r).indicator (fun _ : ℝ => (1 : ℝ)))
    (intervalMask_measurable l r).aestronglyMeasurable (intervalMask_bound R l r)

theorem spectralRadialIntervalMask_ae (R l r : ℝ) (u : SpectralRadialL2 R) :
    spectralRadialIntervalMask R l r u =ᵐ[radialPressureMeasure R]
      fun s => (Icc l r).indicator (fun _ : ℝ => (1 : ℝ)) s • u s :=
  spectralPressureProduct_ae R ((Icc l r).indicator (fun _ : ℝ => (1 : ℝ)))
    (intervalMask_measurable l r).aestronglyMeasurable (intervalMask_bound R l r) u

theorem spectralRadialIntervalMask_norm_sq (R l r : ℝ) (u : SpectralRadialL2 R) :
    ‖spectralRadialIntervalMask R l r u‖^2=
      ∫ s in Icc l r, ‖u s‖^2 ∂radialPressureMeasure R := by
  rw [← real_inner_self_eq_norm_sq]
  change (∫ s, inner ℝ (spectralRadialIntervalMask R l r u s)
    (spectralRadialIntervalMask R l r u s) ∂radialPressureMeasure R)=_
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [spectralRadialIntervalMask_ae R l r u] with s hs
  rw [hs,real_inner_self_eq_norm_sq]
  by_cases hm : s ∈ Icc l r <;> simp [hm]

theorem spectralRadialIntervalKernel_inner_local (R l r U : ℝ) (hl : 0 < l)
    (hrU : r ≤ U) (u : SpectralRadialL2 R) :
    inner ℂ (spectralRadialIntervalKernel R l r hl) u=
      inner ℂ (spectralRadialIntervalKernel R l r hl) (spectralRadialIntervalMask R l U u) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spectralRadialIntervalKernel_ae R l r hl,
    spectralRadialIntervalMask_ae R l U u] with s hk hu
  rw [hk,hu]
  by_cases hs : s ∈ Icc l r
  · have hsU : s ∈ Icc l U := ⟨hs.1,hs.2.trans hrU⟩
    simp only [indicator_of_mem hsU,one_smul]
  · simp [spectralPrimitiveKernelValue,hs]

theorem spectralRadialPointValue_local_increment (R l r U : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hlr : l ≤ r) (hrU : r ≤ U) (hUR : U ≤ R) (u : SpectralRadialEnergy R) :
    ‖spectralRadialPointValue R hR r (hl.trans_le hlr) u-spectralRadialPointValue R hR l hl u‖^2 ≤
      (r-l)*(l^11)⁻¹*‖spectralRadialIntervalMask R l U (spectralRadialDerivative R u)‖^2 := by
  rw [spectralRadialPointValue_increment R l r hR hl hlr (hrU.trans hUR),
    spectralRadialIntervalKernel_inner_local R l r U hl hrU]
  have hi := norm_inner_le_norm (𝕜 := ℂ) (spectralRadialIntervalKernel R l r hl)
    (spectralRadialIntervalMask R l U (spectralRadialDerivative R u))
  calc
    _ ≤ (‖spectralRadialIntervalKernel R l r hl‖*
        ‖spectralRadialIntervalMask R l U (spectralRadialDerivative R u)‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hi 2
    _ = ‖spectralRadialIntervalKernel R l r hl‖^2*
        ‖spectralRadialIntervalMask R l U (spectralRadialDerivative R u)‖^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (spectralRadialIntervalKernel_bound R l r hl hlr (hrU.trans hUR)) (sq_nonneg _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialCollarDecay
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The derivative energy in a shrinking collar tends to zero. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralRadialIntervalMask_tendsto_zero (R l : ℝ) (U : ℕ → ℝ)
    (hU : Tendsto U atTop (𝓝 l)) (u : SpectralRadialL2 R) :
    Tendsto (fun n => spectralRadialIntervalMask R l (U n) u) atTop (𝓝 0) := by
  let f := fun n : ℕ => (Icc l (U n)).indicator (fun s : ℝ => ‖u s‖^2)
  have hint : Integrable (fun s : ℝ => ‖u s‖^2) (radialPressureMeasure R) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hm (n : ℕ) : AEStronglyMeasurable (f n) (radialPressureMeasure R) := by
    exact ((Lp.aestronglyMeasurable u).norm.pow 2).indicator measurableSet_Icc
  have hb (n : ℕ) : ∀ᵐ s ∂radialPressureMeasure R, ‖f n s‖ ≤ ‖u s‖^2 := by
    apply Filter.Eventually.of_forall
    intro s
    by_cases hs : s ∈ Icc l (U n) <;> simp [f,hs]
  have hp : ∀ᵐ s ∂radialPressureMeasure R, Tendsto (fun n => f n s) atTop (𝓝 0) := by
    have hn : ∀ᵐ s ∂radialPressureMeasure R, s ≠ l := by
      simp only [ae_iff]
      simpa using spectralRadialMeasure_singleton R l
    filter_upwards [hn] with s hs
    rcases lt_or_gt_of_ne hs with hsl | hls
    · have he : ∀ n, f n s=0 := by
        intro n
        simp [f,not_le.mpr hsl]
      simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · apply tendsto_const_nhds.congr'
      filter_upwards [hU.eventually (Iio_mem_nhds hls)] with n hn
      simp [f,not_le.mpr hn]
  have hi : Tendsto (fun n => ∫ s, f n s ∂radialPressureMeasure R) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun s => ‖u s‖^2) hm hint hb hp
  have hsq : Tendsto (fun n => ‖spectralRadialIntervalMask R l (U n) u‖^2) atTop (𝓝 0) := by
    simpa only [spectralRadialIntervalMask_norm_sq,integral_indicator measurableSet_Icc,f] using hi
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialCollarMeasure
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial volume of a collar is bounded by its width times the outer density. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralRadialMeasure_integral_Icc (R l U : ℝ) (hl : 0 ≤ l)
    (hlU : l ≤ U) (hUR : U ≤ R) (f : ℝ → ℝ) :
    (∫ r in Icc l U, f r ∂radialPressureMeasure R)=∫ r in l..U, f r*r^11 := by
  rw [← integral_indicator measurableSet_Icc,
    radialPressureMeasure_integral R (hl.trans (hlU.trans hUR)),
    intervalIntegral.integral_of_le (hl.trans (hlU.trans hUR))]
  rw [← integral_Icc_eq_integral_Ioc]
  have he : (fun r => (Icc l U).indicator f r*r^11)=
      (Icc l U).indicator (fun r => f r*r^11) := by
    funext r
    by_cases hr : r ∈ Icc l U <;> simp [hr]
  rw [he,integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
  have hset : Icc l U ∩ Icc (0 : ℝ) R=Icc l U :=
    inter_eq_left.mpr (fun _ hr => ⟨hl.trans hr.1,hr.2.trans hUR⟩)
  rw [hset,intervalIntegral.integral_of_le hlU,integral_Icc_eq_integral_Ioc]

theorem spectralRadialMeasure_collar_bound (R l U : ℝ) (hl : 0 ≤ l)
    (hlU : l ≤ U) (hUR : U ≤ R) :
    (∫ _ in Icc l U, (1 : ℝ) ∂radialPressureMeasure R) ≤ (U-l)*R^11 := by
  rw [spectralRadialMeasure_integral_Icc R l U hl hlU hUR]
  simp only [one_mul]
  have hi : IntervalIntegrable (fun r : ℝ => r^11) volume l U :=
    (continuous_id.pow 11).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hlU hi intervalIntegrable_const
    (fun r (hr : r ∈ Icc l U) => pow_le_pow_left₀ (hl.trans hr.1) (hr.2.trans hUR) 11)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialRepresentative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive-radius representative of every completed radial H¹ vector. -/

open Set MeasureTheory Filter Topology
open scoped SchwartzMap
namespace DefocusingNLS

noncomputable def spectralRadialRepresentative (R : ℝ) (hR : 0 < R)
    (u : SpectralRadialEnergy R) (r : ℝ) : ℂ :=
  if hr : 0 < r then spectralRadialPointValue R hR r hr u else 0

theorem spectralRadialSmoothApproximation (R : ℝ) (u : SpectralRadialEnergy R) :
    ∃ f : ℕ → 𝓢(ℝ,ℂ),
      Tendsto (fun n => spectralRadialSmoothEmbedding R (f n)) atTop (𝓝 u) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp ((spectralRadialSmoothEmbedding_dense R) u)
  choose f hf using hv
  refine ⟨f,?_⟩
  simpa only [hf] using ht

theorem spectralRadialRepresentative_ae (R : ℝ) (hR : 0 < R) (u : SpectralRadialEnergy R) :
    spectralRadialRepresentative R hR u =ᵐ[radialPressureMeasure R] spectralRadialValue R u := by
  obtain ⟨f,hf⟩ := spectralRadialSmoothApproximation R u
  have hv : Tendsto (fun n => spectralRadialSmoothValue R (f n)) atTop
      (𝓝 (spectralRadialValue R u)) := by
    simpa only [Function.comp_def,spectralRadialSmoothEmbedding_value] using
      (spectralRadialValue R).continuous.continuousAt.tendsto.comp hf
  obtain ⟨φ,hφ,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hall : ∀ᵐ r ∂radialPressureMeasure R,
      ∀ n, spectralRadialSmoothValue R (f (φ n)) r=f (φ n) r :=
    ae_all_iff.mpr (fun n => spectralRadialSmoothValue_ae R (f (φ n)))
  filter_upwards [hae,hall,radialPressureMeasure_ae_positive R] with r hr hfr hrpos
  have he := ((spectralRadialPointValue R hR r hrpos.1).continuous.continuousAt.tendsto.comp hf).comp
    hφ.tendsto_atTop
  have he' : Tendsto (fun n => f (φ n) r) atTop
      (𝓝 (spectralRadialRepresentative R hR u r)) := by
    simpa only [Function.comp_def,spectralRadialPointValue_smooth R hR r hrpos.1 hrpos.2,
      spectralRadialRepresentative,dite_eq_left hrpos.1] using he
  have hr' : Tendsto (fun n => f (φ n) r) atTop (𝓝 (spectralRadialValue R u r)) := by
    simpa only [hfr] using hr
  exact tendsto_nhds_unique he' hr'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialUniformEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform evaluation on positive annuli and continuity of the H¹ representative. -/

open Set MeasureTheory Filter Topology
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralRadialPointValue_annulus_bound (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ)
    (r : ℝ) (hr : r ∈ Icc δ R) (u : SpectralRadialEnergy R) :
    ‖spectralRadialPointValue R hR r (hδ.trans_le hr.1) u‖ ≤
      (1+spectralRadialEvaluationWeight R hR δ)*‖u‖ := by
  have hb := spectralRadialPointValue_sq_bound R hR r (hδ.trans_le hr.1) hr.2 u
  have hw : spectralRadialEvaluationWeight R hR r ≤ spectralRadialEvaluationWeight R hR δ := by
    unfold spectralRadialEvaluationWeight
    have hi := inv_anti₀ (pow_pos hδ 10) (pow_le_pow_left₀ hδ.le hr.1 10)
    linarith
  have hδw : 0 ≤ spectralRadialEvaluationWeight R hR δ := by
    unfold spectralRadialEvaluationWeight
    positivity
  have hwc : spectralRadialEvaluationWeight R hR δ ≤
      (1+spectralRadialEvaluationWeight R hR δ)^2 := by nlinarith
  have hs := hb.trans ((mul_le_mul_of_nonneg_right (hw.trans hwc) (sq_nonneg ‖u‖)))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp
  simpa only [mul_pow] using hs

theorem spectralRadialSmoothApproximation_uniform (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ)
    (f : ℕ → 𝓢(ℝ,ℂ)) (u : SpectralRadialEnergy R)
    (hf : Tendsto (fun n => spectralRadialSmoothEmbedding R (f n)) atTop (𝓝 u)) :
    TendstoUniformlyOn (fun n r => f n r) (spectralRadialRepresentative R hR u) atTop (Icc δ R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hg : Tendsto (fun n => (1+spectralRadialEvaluationWeight R hR δ)*
      ‖spectralRadialSmoothEmbedding R (f n)-u‖) atTop (𝓝 0) := by
    have hu : Tendsto (fun _ : ℕ => u) atTop (𝓝 u) := tendsto_const_nhds
    have hc : Tendsto (fun _ : ℕ => 1+spectralRadialEvaluationWeight R hR δ) atTop
        (𝓝 (1+spectralRadialEvaluationWeight R hR δ)) := tendsto_const_nhds
    simpa only [sub_self,norm_zero,mul_zero] using hc.mul (hf.sub hu).norm
  filter_upwards [hg.eventually (Iio_mem_nhds hε)] with n hn r hr
  have hb := spectralRadialPointValue_annulus_bound R δ hR hδ r hr
    (spectralRadialSmoothEmbedding R (f n)-u)
  have hpos := hδ.trans_le hr.1
  rw [map_sub,spectralRadialPointValue_smooth R hR r hpos hr.2] at hb
  rw [dist_comm,dist_eq_norm,spectralRadialRepresentative,dite_eq_left hpos]
  exact hb.trans_lt hn

theorem spectralRadialRepresentative_continuousOn (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ)
    (u : SpectralRadialEnergy R) :
    ContinuousOn (spectralRadialRepresentative R hR u) (Icc δ R) := by
  obtain ⟨f,hf⟩ := spectralRadialSmoothApproximation R u
  exact (spectralRadialSmoothApproximation_uniform R δ hR hδ f u hf).continuousOn
    (Filter.Eventually.of_forall (fun n => (f n).continuous.continuousOn)).frequently

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialCoreTrace
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The vanishing-volume core condition also gives zero trace at its positive boundary. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralRadialVolume_absolutelyContinuous (R : ℝ) :
    volume.restrict (Icc (0 : ℝ) R) ≪ radialPressureMeasure R := by
  unfold radialPressureMeasure
  apply withDensity_absolutelyContinuous' (by fun_prop)
  have hn : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by simp only [ae_iff] <;> simp
  filter_upwards [ae_restrict_mem measurableSet_Icc,hn.filter_mono ae_restrict_le] with r hr hn
  rw [max_eq_left hr.1]
  exact (ENNReal.ofReal_pos.mpr (pow_pos (lt_of_le_of_ne hr.1 (Ne.symm hn)) 11)).ne'

theorem spectralRadialCore_point_zero (R l : ℝ) (hR : 0 < R) (hl : 0 < l) (hlR : l ≤ R)
    (u : SpectralRadialEnergy R)
    (hu : (fun r => spectralRadialValue R u r) =ᵐ[(radialPressureMeasure R).restrict (Iic l)] 0) :
    spectralRadialPointValue R hR l hl u=0 := by
  have hu' : ∀ᵐ r ∂radialPressureMeasure R, r ≤ l → spectralRadialValue R u r=0 := by
    simpa only [mem_Iic,Pi.zero_apply] using (ae_restrict_iff' measurableSet_Iic).mp hu
  have hrep : ∀ᵐ r ∂radialPressureMeasure R,
      r ≤ l → spectralRadialRepresentative R hR u r=0 := by
    filter_upwards [spectralRadialRepresentative_ae R hR u,hu'] with r hr hz hrl
    exact hr.trans (hz hrl)
  have hbase := (spectralRadialVolume_absolutelyContinuous R).ae_le hrep
  have hsub : Icc (l/2) l ⊆ Icc (0 : ℝ) R := by
    intro r hr
    exact ⟨(by linarith : 0 ≤ l/2).trans hr.1,hr.2.trans hlR⟩
  have hle : volume.restrict (Icc (l/2) l) ≤ volume.restrict (Icc (0 : ℝ) R) :=
    Measure.restrict_mono hsub le_rfl
  have hlocal := (Measure.absolutelyContinuous_of_le hle).ae_le hbase
  have hae : spectralRadialRepresentative R hR u =ᵐ[volume.restrict (Icc (l/2) l)] 0 := by
    filter_upwards [hlocal,ae_restrict_mem measurableSet_Icc] with r hr hm
    exact hr hm.2
  have hcont : ContinuousOn (spectralRadialRepresentative R hR u) (Icc (l/2) l) :=
    (spectralRadialRepresentative_continuousOn R (l/2) hR (by linarith) u).mono
      (fun _ hr => ⟨hr.1,hr.2.trans hlR⟩)
  have he := Measure.eqOn_Icc_of_ae_eq volume (show l/2 ≠ l by linarith)
    hae hcont continuousOn_const (show l ∈ Icc (l/2) l from ⟨by linarith,le_rfl⟩)
  simpa only [spectralRadialRepresentative,dite_eq_left hl,Pi.zero_apply] using he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicCoordinates
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compatibility of the radial and angular coordinates after harmonic completion. -/

open Set MeasureTheory Filter Topology
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralHarmonicSmooth_dense (ell : ℕ) (R : ℝ) :
    DenseRange (spectralHarmonicSmoothEmbedding ell R) := by
  let j := spectralSmoothHarmonicJet ell R
  let f : 𝓢(ℝ,ℂ) → closure (range j) := inclusion subset_closure ∘ rangeFactorization j
  have h : DenseRange f :=
    ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
      rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
  exact h

theorem spectralAngularMeasure_absolutelyContinuous (R : ℝ) :
    spectralAngularMeasure R ≪ radialPressureMeasure R :=
  (withDensity_absolutelyContinuous _ _).trans (spectralRadialVolume_absolutelyContinuous R)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialPrimitiveIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local unweighted integrability and the fundamental theorem for radial energy vectors. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralRadialL2_intervalIntegrable (R l U : ℝ) (hl : 0 < l)
    (hlU : l ≤ U) (hUR : U ≤ R) (u : SpectralRadialL2 R) :
    IntervalIntegrable (fun r => u r) volume l U := by
  have hi : Integrable (fun r => star (spectralPrimitiveKernelValue U l r)*u r)
      (radialPressureMeasure R) := by
    apply (L2.integrable_inner (𝕜 := ℂ) (spectralRadialIntervalKernel R l U hl) u).congr
    filter_upwards [spectralRadialIntervalKernel_ae R l U hl] with r hr
    rw [hr,RCLike.inner_apply']
    rfl
  have hw : Integrable (fun r => (ENNReal.ofReal ((max r 0)^11)).toReal •
      (star (spectralPrimitiveKernelValue U l r)*u r)) (volume.restrict (Icc (0 : ℝ) R)) :=
    (integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hi
  have hi' : Integrable ((Icc l U).indicator (fun r => u r))
      (volume.restrict (Icc (0 : ℝ) R)) := by
    apply hw.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact intervalKernel_cancel l U r hl hr.1 _
  have hz := (integrable_indicator_iff measurableSet_Icc).mp hi'
  have hsub : Icc l U ∩ Icc (0 : ℝ) R=Icc l U :=
    inter_eq_left.mpr (fun _ hr => ⟨hl.le.trans hr.1,hr.2.trans hUR⟩)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hlU).mpr
  simpa only [IntegrableOn,Measure.restrict_restrict measurableSet_Icc,hsub] using hz

theorem spectralRadialIntervalKernel_inner (R l U : ℝ) (hl : 0 < l)
    (hlU : l ≤ U) (hUR : U ≤ R) (u : SpectralRadialL2 R) :
    inner ℂ (spectralRadialIntervalKernel R l U hl) u=∫ r in l..U, u r := by
  rw [L2.inner_def]
  calc
    _ = ∫ r, star (spectralPrimitiveKernelValue U l r)*u r ∂radialPressureMeasure R := by
      apply integral_congr_ae
      filter_upwards [spectralRadialIntervalKernel_ae R l U hl] with r hr
      rw [hr,RCLike.inner_apply']
      rfl
    _ = ∫ r in Icc (0 : ℝ) R, (Icc l U).indicator (fun r => u r) r := by
      unfold radialPressureMeasure
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      exact intervalKernel_cancel l U r hl hr.1 _
    _ = ∫ r in Icc l U, u r := by
      have hset : Icc l U ∩ Icc (0 : ℝ) R=Icc l U :=
        inter_eq_left.mpr (fun _ hr => ⟨hl.le.trans hr.1,hr.2.trans hUR⟩)
      rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,hset]
    _ = _ := by rw [intervalIntegral.integral_of_le hlU,integral_Icc_eq_integral_Ioc]

theorem spectralRadialPointValue_integral (R l r : ℝ) (hR : 0 < R) (hl : 0 < l)
    (hlr : l ≤ r) (hrR : r ≤ R) (u : SpectralRadialEnergy R) :
    spectralRadialPointValue R hR r (hl.trans_le hlr) u-spectralRadialPointValue R hR l hl u=
      ∫ s in l..r, spectralRadialDerivative R u s := by
  rw [spectralRadialPointValue_increment R l r hR hl hlr hrR,
    spectralRadialIntervalKernel_inner R l r hl hlr hrR]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialCoreLocality
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A radial H¹ vector that vanishes in the core also has zero weak derivative there. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralRadialCore_point_zero_of_le (R l r : ℝ) (hR : 0 < R)
    (hr : 0 < r) (hrl : r ≤ l) (hlR : l ≤ R) (u : SpectralRadialEnergy R)
    (hu : (fun s => spectralRadialValue R u s) =ᵐ[(radialPressureMeasure R).restrict (Iic l)] 0) :
    spectralRadialPointValue R hR r hr u=0 := by
  apply spectralRadialCore_point_zero R r hR hr (hrl.trans hlR) u
  exact (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono (Iic_subset_Iic.mpr hrl) le_rfl)).ae_le hu

theorem spectralRadialCore_derivative_local (R l δ : ℝ) (hR : 0 < R)
    (hδ : 0 < δ) (hδl : δ < l) (hlR : l ≤ R) (u : SpectralRadialEnergy R)
    (hu : (fun s => spectralRadialValue R u s) =ᵐ[(radialPressureMeasure R).restrict (Iic l)] 0) :
    ∀ᵐ r ∂volume, r ∈ Ioo δ l → spectralRadialDerivative R u r=0 := by
  have hi := spectralRadialL2_intervalIntegrable R δ l hδ hδl.le hlR
    (spectralRadialDerivative R u)
  have he (r : ℝ) (hr : r ∈ Icc δ l) :
      (∫ s in δ..r, spectralRadialDerivative R u s)=0 := by
    rw [← spectralRadialPointValue_integral R δ r hR hδ hr.1 (hr.2.trans hlR),
      spectralRadialCore_point_zero_of_le R l r hR (hδ.trans_le hr.1) hr.2 hlR u hu,
      spectralRadialCore_point_zero_of_le R l δ hR hδ hδl.le hlR u hu,sub_self]
  filter_upwards [hi.ae_hasDerivAt_integral] with r hr hrl
  have hd := hr (by simpa only [uIcc_of_le hδl.le] using ⟨hrl.1.le,hrl.2.le⟩)
    δ (by simp [hδl.le])
  have hz : (fun r => ∫ s in δ..r, spectralRadialDerivative R u s) =ᶠ[𝓝 r]
      fun _ => (0 : ℂ) := by
    filter_upwards [Ioo_mem_nhds hrl.1 hrl.2] with s hs
    exact he s ⟨hs.1.le,hs.2.le⟩
  exact hd.unique ((hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq hz)

theorem spectralRadialCore_derivative_zero (R l : ℝ) (hR : 0 < R)
    (hlR : l ≤ R) (u : SpectralRadialEnergy R)
    (hu : (fun s => spectralRadialValue R u s) =ᵐ[(radialPressureMeasure R).restrict (Iic l)] 0) :
    (fun s => spectralRadialDerivative R u s) =ᵐ[(radialPressureMeasure R).restrict (Iic l)] 0 := by
  have hall : ∀ᵐ r ∂volume, ∀ n : ℕ,
      1/((n : ℝ)+1) < r → r < l → spectralRadialDerivative R u r=0 := by
    apply ae_all_iff.mpr
    intro n
    have hn : 0 < 1/((n : ℝ)+1) := by positivity
    by_cases hnl : 1/((n : ℝ)+1) < l
    · filter_upwards [spectralRadialCore_derivative_local R l _ hR hn hnl hlR u hu]
        with r hr hn hrL
      exact hr ⟨hn,hrL⟩
    · exact Eventually.of_forall (fun r hn hrL => False.elim (hnl (hn.trans hrL)))
  have hac : radialPressureMeasure R ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hlne : ∀ᵐ r ∂radialPressureMeasure R, r ≠ l := by
    simp only [ae_iff]
    simpa using spectralRadialMeasure_singleton R l
  change ∀ᵐ r ∂(radialPressureMeasure R).restrict (Iic l), spectralRadialDerivative R u r=0
  rw [ae_restrict_iff' measurableSet_Iic]
  filter_upwards [hac.ae_le hall,radialPressureMeasure_ae_positive R,hlne] with r hr hp hn hrl
  obtain ⟨n,hN⟩ := exists_nat_one_div_lt hp.1
  exact hr n hN (lt_of_le_of_ne hrl hn)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoerciveRestriction
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Restricting a coercive form and its input to a complete closed subspace. -/

open InnerProductSpace
namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (S : Submodule ℝ E) [CompleteSpace S]

noncomputable def spectralRestrictedInverse (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ) (hc : 0 < c) (hB : ∀ u, c*‖u‖^2 ≤ B u u) : StrongDual ℝ E →L[ℝ] E :=
  S.subtypeL.comp ((spectralCoerciveInverse (spectralRestrictedForm B S)
    (spectralRestrictedForm_coercive B S c hc hB)).comp (spectralRestrictedInput S))

theorem spectralRestrictedInverse_unique (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ) (hc : 0 < c) (hB : ∀ u, c*‖u‖^2 ≤ B u u)
    (F : StrongDual ℝ E) (u : E) (hu : u ∈ S) (he : ∀ v : S, B u v=F v) :
    u=spectralRestrictedInverse S B c hc hB F := by
  exact congrArg Subtype.val (spectralCoerciveInverse_unique (spectralRestrictedForm B S)
    (spectralRestrictedForm_coercive B S c hc hB) (spectralRestrictedInput S F) ⟨u,hu⟩ he)

theorem spectralRestrictedInverse_norm (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ) (hc : 0 < c) (hB : ∀ u, c*‖u‖^2 ≤ B u u) (F : StrongDual ℝ E) :
    ‖spectralRestrictedInverse S B c hc hB F‖ ≤ ‖F‖/c := by
  have hF : ‖spectralRestrictedInput S F‖ ≤ ‖F‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
    intro v
    exact F.le_opNorm v
  have hBS : ∀ u : S, c*‖u‖^2 ≤ spectralRestrictedForm B S u u := fun u => hB u
  exact (spectralCoerciveInverse_norm (spectralRestrictedForm B S)
    (spectralRestrictedForm_coercive B S c hc hB) c hc hBS
      (spectralRestrictedInput S F)).trans (div_le_div_of_nonneg_right hF hc.le)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralL2WeightDifference
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Small uniform changes of the mass weight give small changes of its L² multiplier. -/

open MeasureTheory
namespace DefocusingNLS

theorem spectralL2Weight_difference_norm (μ : Measure ℝ) (q p : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (hp : AEStronglyMeasurable p μ)
    (M N : ℝ) (hbq : ∀ᵐ r ∂μ, ‖q r‖ ≤ M) (hbp : ∀ᵐ r ∂μ, ‖p r‖ ≤ N)
    (δ : ℝ) (hδ : ∀ᵐ r ∂μ, ‖q r-p r‖ ≤ δ) (u : Lp ℂ 2 μ) :
    ‖spectralL2Multiplier μ q hq M hbq u-spectralL2Multiplier μ p hp N hbp u‖ ≤ δ*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (spectralL2Multiplier μ q hq M hbq u)
      (spectralL2Multiplier μ p hp N hbp u),spectralL2Weight_ae μ q hq M hbq u,
      spectralL2Weight_ae μ p hp N hbp u,hδ] with r hsub hqv hpv hdiff
  change spectralL2Multiplier μ q hq M hbq u r=q r • u r at hqv
  change spectralL2Multiplier μ p hp N hbp u r=p r • u r at hpv
  rw [hsub,Pi.sub_apply,hqv,hpv,← sub_smul,norm_smul]
  exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)

theorem spectralL2Weight_inner_difference (μ : Measure ℝ) (q p : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (hp : AEStronglyMeasurable p μ)
    (M N : ℝ) (hbq : ∀ᵐ r ∂μ, ‖q r‖ ≤ M) (hbp : ∀ᵐ r ∂μ, ‖p r‖ ≤ N)
    (δ : ℝ) (hδ : ∀ᵐ r ∂μ, ‖q r-p r‖ ≤ δ) (u v : Lp ℂ 2 μ) :
    ‖inner ℝ (spectralL2Multiplier μ q hq M hbq u) v-
        inner ℝ (spectralL2Multiplier μ p hp N hbp u) v‖ ≤ δ*‖u‖*‖v‖ := by
  rw [← inner_sub_left]
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul_of_nonneg_right (spectralL2Weight_difference_norm μ q p hq hp M N hbq hbp δ hδ u)
      (norm_nonneg _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicSeparable
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Separable fixed-harmonic form domains, with the intermediate topology
instances exhibited so typeclass search need not traverse the full jet tower. -/

open MeasureTheory
open scoped ENNReal
namespace DefocusingNLS

theorem spectralHarmonicPair_separable (ell : ℕ) (R : ℝ) :
    TopologicalSpace.SeparableSpace (SpectralHarmonicPair ell R) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : IsSeparable (radialPressureMeasure R) := inferInstance
  let : IsSeparable (spectralAngularMeasure R) := inferInstance
  let : SecondCountableTopology (SpectralRadialL2 R) := inferInstance
  let : SecondCountableTopology (SpectralAngularL2 R) := inferInstance
  let : SecondCountableTopology (SpectralRadialJetSpace R) := inferInstance
  let : SecondCountableTopology (SpectralHarmonicJet R) := inferInstance
  let : SecondCountableTopology (SpectralHarmonicEnergy ell R) := inferInstance
  let : SecondCountableTopology (SpectralHarmonicPair ell R) := inferInstance
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialDefect
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact transverse defect of the outgoing value plane

The two-channel second-order equation gives a closed first-order equation
for `U' - A U` whenever `A` satisfies its Riccati identity. This is the
starting point for excluding a transverse component using the actual
top-derivative L² bound.
-/

open Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

noncomputable def homogeneousRadialStiffness (νp νm eta : ℂ) (m : ℕ)
    (Q : ℂ) (r : ℝ) : End :=
  spectralTwoColumns
    (-Complex.I * νp / 2 - eta / (r : ℂ) ^ 2 - spectralDiagonalCoefficient m Q,
      -star (spectralCrossCoefficient m Q))
    (-spectralCrossCoefficient m Q,
      Complex.I * νm / 2 - eta / (r : ℂ) ^ 2 - star (spectralDiagonalCoefficient m Q))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolynomialDerivatives
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Differentiating a finite outgoing expansion preserves its order of vanishing. -/

open Polynomial Set
namespace DefocusingNLS

theorem iteratedDeriv_radialExteriorPolynomial (P : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (radialExteriorPolynomialFunction P)=
      radialExteriorPolynomialFunction ((radialPolynomialEuler^[k]) P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    simpa only [Function.iterate_succ_apply'] using
      (radialExteriorPolynomialFunction_hasDerivAt ((radialPolynomialEuler^[k]) P) t).deriv

theorem radialPolynomialEuler_iter_dvd (P : ℂ[X]) (j k : ℕ) (hP : X^j ∣ P) :
    X^j ∣ (radialPolynomialEuler^[k]) P := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact radialPolynomialEuler_preserves_divisibility _ j ih

theorem radialExteriorPolynomial_deriv_bounded (P : ℂ[X]) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv k (radialExteriorPolynomialFunction P) t‖ ≤ C := by
  refine ⟨‖boundedRadialPolynomial ((radialPolynomialEuler^[k]) P)‖,norm_nonneg _,?_⟩
  intro t ht
  rw [iteratedDeriv_radialExteriorPolynomial,← boundedRadialPolynomial_nonneg _ t ht]
  exact (boundedRadialPolynomial ((radialPolynomialEuler^[k]) P)).norm_coe_le_norm t

theorem radialExteriorPolynomial_deriv_decay (P : ℂ[X]) (j k : ℕ) (hP : X^j ∣ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv k (radialExteriorPolynomialFunction P) t‖ ≤
        C*Real.exp (-(2*(j : ℝ))*t) := by
  obtain ⟨R,hR⟩ := radialPolynomialEuler_iter_dvd P j k hP
  refine ⟨‖boundedRadialPolynomial R‖,norm_nonneg _,?_⟩
  intro t ht
  rw [iteratedDeriv_radialExteriorPolynomial]
  exact radialPolynomial_factor_decay _ R j hR t ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExpansionDifferentiation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coarse ODE derivative growth upgrades arbitrary-order outgoing expansions. -/

open Set Polynomial
open scoped ContDiff
namespace DefocusingNLS

theorem radialPolynomialFunction_contDiff (P : ℂ[X]) :
    ContDiff ℝ ∞ (radialExteriorPolynomialFunction P) := by
  have heR : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-2*t)) := by fun_prop
  have he : ContDiff ℝ ∞ (fun t : ℝ => (Real.exp (-2*t) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp heR
  change ContDiff ℝ ∞ (fun t : ℝ => P.eval (Real.exp (-2*t) : ℂ))
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [radialExteriorPolynomialFunction, eval_add] using hP.add hQ
  | monomial n a =>
    simpa only [radialExteriorPolynomialFunction, eval_monomial] using
      (contDiff_const (c := a)).mul (he.pow n)

theorem radial_expansion_derivative_selection (F : ℝ → ℂ) (P : ℕ → ℂ[X]) (L : ℝ)
    (hF : ContDiffOn ℝ ∞ F (Ioi L))
    (hgrowth : ∀ k : ℕ, ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ t, T ≤ t → ‖iteratedDeriv k F t‖ ≤ B*Real.exp (C*t))
    (happrox : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ A T : ℝ, 0 ≤ A ∧
      ∀ t, T ≤ t → ‖F t-radialExteriorPolynomialFunction (P j) t‖ ≤
        A*Real.exp (-(2*(j : ℝ))*t)) :
    ∀ k : ℕ, ∀ R : ℝ, 0 ≤ R → ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ A T : ℝ, 0 ≤ A ∧
      ∀ t, T ≤ t → ‖iteratedDeriv k (F-radialExteriorPolynomialFunction (P j)) t‖ ≤
        A*Real.exp (-R*t) := by
  intro k
  induction k with
  | zero =>
    intro R hR J
    obtain ⟨K,hK⟩ := exists_nat_gt R
    obtain ⟨j,hj,A,T,hA,hB⟩ := happrox (max J K)
    refine ⟨j,(le_max_left J K).trans hj,A,max T 0,hA,?_⟩
    intro t ht
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have hjR : R ≤ 2*(j : ℝ) := by
      have hKj : (K : ℝ) ≤ j := by exact_mod_cast (le_max_right J K).trans hj
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
    apply (hB t ((le_max_left T 0).trans ht)).trans
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.exp_le_exp.mpr
    nlinarith
  | succ k ih =>
    intro R hR J
    obtain ⟨C,B,Tg,hC,hB,hgrow⟩ := hgrowth (k+2)
    obtain ⟨j,hj,A,Ta,hA,hap⟩ := ih (2*R+C) (by positivity) J
    obtain ⟨D,hD,hpoly⟩ := radialExteriorPolynomial_deriv_bounded (P j) (k+2)
    let H := F-radialExteriorPolynomialFunction (P j)
    have hH : ContDiffOn ℝ ∞ H (Ioi L) :=
      hF.sub (radialPolynomialFunction_contDiff (P j)).contDiffOn
    have hkH := radial_contDiffOn_iteratedDeriv H L hH k
    let T := max (L+1) (max Ta (max Tg 0))
    have hTL : L < T := lt_of_lt_of_le (by linarith : L < L+1) (le_max_left _ _)
    have hTa : Ta ≤ T := (le_max_left Ta _).trans (le_max_right _ _)
    have hTg : Tg ≤ T := (le_max_left Tg 0).trans
      ((le_max_right Ta _).trans (le_max_right _ _))
    have hT0 : 0 ≤ T := (le_max_right Tg 0).trans
      ((le_max_right Ta _).trans (le_max_right _ _))
    have hsmall : ∀ t, T ≤ t → ‖iteratedDeriv k H t‖ ≤ A*Real.exp (-(2*R+C)*t) :=
      fun t ht => hap t (hTa.trans ht)
    have hsecond : ∀ t, T ≤ t →
        ‖deriv (deriv (iteratedDeriv k H)) t‖ ≤ (B+D)*Real.exp (C*t) := by
      intro t ht
      have hLt : L < t := hTL.trans_le ht
      have ht0 : 0 ≤ t := hT0.trans ht
      have hf : ContDiffAt ℝ (k+2) F t :=
        (hF t hLt).contDiffAt (Ioi_mem_nhds hLt) |>.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
      have hp : ContDiffAt ℝ (k+2) (radialExteriorPolynomialFunction (P j)) t :=
        (radialPolynomialFunction_contDiff (P j)).contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
      have hd : deriv (deriv (iteratedDeriv k H))=iteratedDeriv (k+2) H := by
        rw [show k+2=(k+1)+1 by omega,iteratedDeriv_succ,iteratedDeriv_succ]
      rw [hd,show H=F-radialExteriorPolynomialFunction (P j) from rfl,
        iteratedDeriv_sub hf hp]
      calc
        _ ≤ ‖iteratedDeriv (k+2) F t‖+
            ‖iteratedDeriv (k+2) (radialExteriorPolynomialFunction (P j)) t‖ := norm_sub_le _ _
        _ ≤ B*Real.exp (C*t)+D := add_le_add (hgrow t (hTg.trans ht)) (hpoly t ht0)
        _ ≤ B*Real.exp (C*t)+D*Real.exp (C*t) := by
          exact add_le_add le_rfl (le_mul_of_one_le_right hD
            (Real.one_le_exp_iff.mpr (mul_nonneg hC ht0)))
        _ = _ := by ring
    refine ⟨j,hj,2*A+(B+D)*Real.exp C,T,by positivity,?_⟩
    intro t ht
    have hdf : ∀ s, T ≤ s → DifferentiableAt ℝ (iteratedDeriv k H) s := by
      intro s hs
      have hLs : L < s := hTL.trans_le hs
      exact ((hkH s hLs).contDiffAt (Ioi_mem_nhds hLs)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    have hddf : ∀ s, T ≤ s → DifferentiableAt ℝ (deriv (iteratedDeriv k H)) s := by
      intro s hs
      have hLs : L < s := hTL.trans_le hs
      exact (((hkH.deriv_of_isOpen (m := ∞) isOpen_Ioi (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) s hLs).contDiffAt
        (Ioi_mem_nhds hLs)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    simpa only [iteratedDeriv_succ] using radial_derivative_exp_interpolation
      (iteratedDeriv k H) T A (B+D) C R t hA (add_nonneg hB hD) hC hR ht
      (hT0.trans ht) hdf hddf hsmall hsecond

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorAllOrders
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Every truncation order represents the same canonical nonlinear outgoing solution. -/

open Set Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExteriorCanonical_allOrders (ν m : ℂ) (n : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν n m L) (hm : m ≠ 0) (J : ℕ) :
    ∃ j : ℕ, J ≤ j ∧ ∃ v : ℝ →ᵇ ℂ × ℂ, ∃ T : ℝ, ∀ t, T ≤ t →
      radialExteriorCanonical ν n m L t =
        radialPolynomialJet (radialExteriorExpansion ν n m j) t +
          radialExteriorUnweight (2*(j : ℝ)) v t := by
  let δ := ‖m‖/2
  have hm0 : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hδ : 0 < δ := by dsimp [δ] <;> positivity
  obtain ⟨S,_hS,hs,T,_hT,j,hJ,v,_hv,hmargin,_hnear,_hc,_hl,hODE⟩ :=
    exists_radialExterior_local_family_order ν m n δ J hδ (by dsimp [δ] <;> linarith)
  let z : S := ⟨(ν,m),hs⟩
  let W : ℝ → ℂ × ℂ := fun t =>
    radialPolynomialJet (radialExteriorExpansion ν n m j) t +
      radialExteriorUnweight (2*(j : ℝ)) (v z) t
  have hκ : radialExteriorMatrixBound ν+(2*(n : ℝ)+1)*‖m‖^(2*n) < 2*(j : ℝ) := by
    calc
      _ ≤ radialExteriorMatrixBound ν+(2*(n : ℝ)+1)*(‖m‖+2*δ)^(2*n) := by
        gcongr
        linarith
      _ ≤ radialExteriorMatrixBound ν+radialExteriorCutoffRate n m δ := by
        unfold radialExteriorCutoffRate
        have hpos : 0 ≤ (2*(n : ℝ)+1)*(‖m‖+2*δ)^(2*n) := by positivity
        nlinarith
      _ < _ := hmargin z
  have heW : HasRadialOutgoingExpansion ν n m W := ⟨j,v z,T,hκ,fun _ _ => rfl⟩
  have hdW : ∀ t, max L T ≤ t → HasDerivAt W (radialExteriorODEField ν n t (W t)) t := by
    intro t ht
    exact (hODE z t ((le_max_right L T).trans ht)).2.1.prodMk
      (hODE z t ((le_max_right L T).trans ht)).2.2
  obtain ⟨hcont,heZ,hdZ⟩ := radialExteriorCanonical_spec hX
  have he := radialExterior_outgoing_eventually_eq ν n m
    (radialExteriorCanonical ν n m L) W (max L T)
    (fun t ht => (hdZ t ((le_max_left L T).trans ht)).2) hdW heZ heW
  obtain ⟨U,hU⟩ := eventually_atTop.mp he
  exact ⟨j,hJ,v z,U,hU⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialODEGrowthRegularity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smoothness of actual exterior ODE solutions on their open tail -/

open Set
open scoped ContDiff

namespace DefocusingNLS

theorem radialExteriorODEField_contDiff (ν : ℂ) (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (radialExteriorODEField ν n)) := by
  have hf : ContDiff ℝ ∞ (fun z : ℝ × (ℂ × ℂ) => z.2.1) := contDiff_snd.fst
  have hg : ContDiff ℝ ∞ (fun z : ℝ × (ℂ × ℂ) => z.2.2) := contDiff_snd.snd
  have he : ContDiff ℝ ∞ (fun z : ℝ × (ℂ × ℂ) =>
      ((Real.exp (2 * z.1) / 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).div_const 2)
  have hN := ((contDiff_oddPowerNonlinearity n).of_le
    (show (∞ : WithTop ℕ∞) ≤ ⊤ from le_top)).comp hf
  unfold Function.uncurry radialExteriorODEField
  exact hg.prodMk (((((contDiff_const.add (contDiff_const.mul he)).neg).mul hg).sub
    (contDiff_const.mul hf)).add hN)

theorem radialExteriorODE_solution_contDiffOn (ν : ℂ) (n : ℕ)
    (Z : ℝ → ℂ × ℂ) (L : ℝ)
    (hZ : ∀ t, L < t → HasDerivAt Z (radialExteriorODEField ν n t (Z t)) t) :
    ContDiffOn ℝ ∞ Z (Ioi L) := by
  intro r hr
  change L < r at hr
  have hI : Icc ((r + L) / 2) (r + 1) ⊆ Ioi L := fun t ht => by
    change L < t
    linarith [ht.1]
  have hF : ContDiffOn ℝ ∞ (Function.uncurry (radialExteriorODEField ν n))
      ((Icc ((r + L) / 2) (r + 1)) ×ˢ (univ : Set (ℂ × ℂ))) :=
    (radialExteriorODEField_contDiff ν n).contDiffOn
  have hh := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤) hF
    (fun t ht => (hZ t (hI ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
  exact (hh r ⟨by linarith, by linarith⟩).contDiffAt
    (Icc_mem_nhds (by linarith) (by linarith)) |>.contDiffWithinAt

theorem radialExteriorODE_position_contDiffOn (ν : ℂ) (n : ℕ)
    (Z : ℝ → ℂ × ℂ) (L : ℝ)
    (hZ : ∀ t, L < t → HasDerivAt Z (radialExteriorODEField ν n t (Z t)) t) :
    ContDiffOn ℝ ∞ (fun t => (Z t).1) (Ioi L) :=
  (radialExteriorODE_solution_contDiffOn ν n Z L hZ).fst

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialOutgoingDerivativeExpansion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! All differentiated asymptotic expansions of the actual canonical outgoing solution. -/

open Set Filter Polynomial
open scoped ContDiff BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExteriorExpansion_difference_succ_dvd (ν : ℂ) (n : ℕ) (m : ℂ)
    (j k : ℕ) (hjk : j ≤ k) :
    X^(j+1) ∣ radialExteriorExpansion ν n m k-radialExteriorExpansion ν n m j := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub,radialExteriorExpansion_coeff_initial ν n m j k i hjk (by omega),sub_self]

theorem radialExteriorCanonical_derivative_selection (ν m : ℂ) (n : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν n m L) (hm : m ≠ 0) (k : ℕ) (R : ℝ)
    (hR : 0 ≤ R) (J : ℕ) :
    ∃ j : ℕ, J ≤ j ∧ ∃ A T : ℝ, 0 ≤ A ∧ ∀ t, T ≤ t →
      ‖iteratedDeriv k ((fun s => (radialExteriorCanonical ν n m L s).1)-
        radialExteriorPolynomialFunction (radialExteriorExpansion ν n m j)) t‖ ≤
          A*Real.exp (-R*t) := by
  let Z := radialExteriorCanonical ν n m L
  have hZ : ∀ t, L < t → HasDerivAt Z (radialExteriorODEField ν n t (Z t)) t :=
    fun t ht => ((radialExteriorCanonical_spec hX).2.2 t ht.le).2
  apply radial_expansion_derivative_selection (fun t => (Z t).1)
    (radialExteriorExpansion ν n m) L
    (radialExteriorODE_position_contDiffOn ν n Z L hZ) _ _ k R hR J
  · intro q
    obtain ⟨C,B,T,hC,hB,_hLT,hb⟩ :=
      (radialExteriorCanonical_spec hX).2.1.derivatives_exponential_bound L hZ q
    exact ⟨C,B,T,hC,hB,hb⟩
  · intro K
    obtain ⟨j,hj,v,T,hT⟩ := radialExteriorCanonical_allOrders ν m n L hX hm K
    refine ⟨j,hj,‖v‖,T,norm_nonneg _,?_⟩
    intro t ht
    have he : (Z t).1-radialExteriorPolynomialFunction
        (radialExteriorExpansion ν n m j) t =
        (radialExteriorUnweight (2*(j : ℝ)) v t).1 := by
      dsimp only [Z]
      rw [hT t ht]
      simp only [Prod.fst_add,radialPolynomialJet,add_sub_cancel_left]
    rw [he]
    exact (norm_fst_le _).trans ((radialExteriorUnweight_norm _ t v ‖v‖
      (v.norm_coe_le_norm t)).trans_eq (mul_comm _ _))

theorem radialExteriorCanonical_derivative_expansion (ν m : ℂ) (n : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν n m L) (hm : m ≠ 0) (j k : ℕ) :
    ∃ A T : ℝ, 0 ≤ A ∧ ∀ t, T ≤ t →
      ‖iteratedDeriv k ((fun s => (radialExteriorCanonical ν n m L s).1)-
        radialExteriorPolynomialFunction (radialExteriorExpansion ν n m j)) t‖ ≤
          A*Real.exp (-(2*((j+1 : ℕ) : ℝ))*t) := by
  let F := fun s => (radialExteriorCanonical ν n m L s).1
  let P := radialExteriorExpansion ν n m
  have hZ : ∀ t, L < t → HasDerivAt (radialExteriorCanonical ν n m L)
      (radialExteriorODEField ν n t (radialExteriorCanonical ν n m L t)) t :=
    fun t ht => ((radialExteriorCanonical_spec hX).2.2 t ht.le).2
  have hF : ContDiffOn ℝ ∞ F (Ioi L) :=
    radialExteriorODE_position_contDiffOn ν n _ L hZ
  obtain ⟨q,hq,A,T,hA,hb⟩ := radialExteriorCanonical_derivative_selection ν m n L hX hm
    k (2*((j+1 : ℕ) : ℝ)) (by positivity) j
  obtain ⟨B,hB,hp⟩ := radialExteriorPolynomial_deriv_decay (P q-P j) (j+1) k
    (radialExteriorExpansion_difference_succ_dvd ν n m j q hq)
  refine ⟨A+B,max T (max 0 (L+1)),add_nonneg hA hB,?_⟩
  intro t ht
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := (le_max_left 0 _).trans ((le_max_right _ _).trans ht)
  have hLt : L < t := lt_of_lt_of_le (by linarith : L < L+1)
    ((le_max_right 0 _).trans ((le_max_right _ _).trans ht))
  have hf : ContDiffAt ℝ k F t :=
    ((hF t hLt).contDiffAt (Ioi_mem_nhds hLt)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hpoly (p : ℂ[X]) : ContDiffAt ℝ k (radialExteriorPolynomialFunction p) t :=
    (radialPolynomialFunction_contDiff p).contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have he : F-radialExteriorPolynomialFunction (P j) =
      (F-radialExteriorPolynomialFunction (P q))+
        radialExteriorPolynomialFunction (P q-P j) := by
    funext s
    simp only [Pi.sub_apply,Pi.add_apply,radialExteriorPolynomialFunction,eval_sub]
    ring
  have hsub : ContDiffAt ℝ k (F-radialExteriorPolynomialFunction (P q)) t :=
    hf.sub (hpoly (P q))
  rw [he,iteratedDeriv_add hsub (hpoly (P q-P j))]
  calc
    _ ≤ ‖iteratedDeriv k (F-radialExteriorPolynomialFunction (P q)) t‖+
        ‖iteratedDeriv k (radialExteriorPolynomialFunction (P q-P j)) t‖ := norm_add_le _ _
    _ ≤ A*Real.exp (-(2*((j+1 : ℕ) : ℝ))*t)+
        B*Real.exp (-(2*((j+1 : ℕ) : ℝ))*t) := add_le_add (hb t htT) (hp t ht0)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialOutgoingDerivativeBounds
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Every logarithmic derivative of the true outgoing profile is bounded. -/

open Set Filter Polynomial
open scoped ContDiff
namespace DefocusingNLS

theorem radialExteriorCanonical_positive_derivative_decay (ν m : ℂ) (n : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν n m L) (hm : m ≠ 0) (k : ℕ) (hk : 0 < k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k (fun s => (radialExteriorCanonical ν n m L s).1) t‖ ≤
        A*Real.exp (-2*t) := by
  obtain ⟨A,T,hA,hb⟩ := radialExteriorCanonical_derivative_expansion ν m n L hX hm 0 k
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop L] with t ht hLt
  have hs := radialExteriorODE_position_contDiffOn ν n
    (radialExteriorCanonical ν n m L) L
    (fun s hs => ((radialExteriorCanonical_spec hX).2.2 s hs.le).2)
  have hf : ContDiffAt ℝ k (fun s => (radialExteriorCanonical ν n m L s).1) t :=
    ((hs t hLt).contDiffAt (Ioi_mem_nhds hLt)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hc : radialExteriorPolynomialFunction (radialExteriorExpansion ν n m 0)=
      fun _ => m := by
    funext s
    simp [radialExteriorExpansion,radialExteriorPolynomialFunction]
  have hh := hb t ht
  rw [hc,iteratedDeriv_sub hf contDiffAt_const,iteratedDeriv_const] at hh
  simpa only [Nat.ne_of_gt hk,ite_false, if_false,sub_zero,Nat.zero_add,Nat.cast_one,mul_one] using hh

theorem radialExteriorCanonical_derivatives_bounded (ν m : ℂ) (n : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν n m L) (hm : m ≠ 0) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k (fun s => (radialExteriorCanonical ν n m L s).1) t‖ ≤ A := by
  cases k with
  | zero =>
    have ht := (continuous_fst.tendsto (m,(0 : ℂ))).comp
      (radialExteriorCanonical_spec hX).2.1.tendsto
    refine ⟨‖m‖+1,by positivity,?_⟩
    simpa only [iteratedDeriv_zero,Function.comp_def] using
      ht.norm.eventually (gt_mem_nhds (by linarith : ‖m‖ < ‖m‖+1)) |>.mono
        (fun _ h => h.le)
  | succ k =>
    obtain ⟨A,hA,hb⟩ := radialExteriorCanonical_positive_derivative_decay ν m n L hX hm
      (k+1) (by omega)
    refine ⟨A,hA,?_⟩
    filter_upwards [hb,eventually_ge_atTop (0 : ℝ)] with t ht ht0
    exact ht.trans (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr (by linarith)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialLogarithmicSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Symbol estimates in logarithmic radius before composition with the radial coordinate. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS

theorem radialExteriorCanonical_logarithmic_symbol (ν m : ℂ) (n : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν n m L) (hm : m ≠ 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      ‖iteratedDeriv k (fun s : ℝ => Complex.exp (ν*(s : ℂ))*
        (radialExteriorCanonical ν n m L s).1) t‖ ≤ C*Real.exp (ν.re*t) := by
  apply radial_logarithmic_product_bound ν _ L _
    (radialExteriorCanonical_derivatives_bounded ν m n L hX hm) k
  exact radialExteriorODE_position_contDiffOn ν n _ L
    (fun s hs => ((radialExteriorCanonical_spec hX).2.2 s hs.le).2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual radial coefficients satisfy the finite Euler-row bounds

In logarithmic radius, the normalized profile contributes bounded jets.
The sole growing coefficient is the explicit Schrödinger diagonal.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

noncomputable def homogeneousLogRadialStiffness (νp νm eta : ℂ) (m : ℕ)
    (Q : ℝ → ℂ) (t : ℝ) : End :=
  Real.exp (2 * t) • spectralTwoColumns (-Complex.I * νp / 2, 0)
      (0, Complex.I * νm / 2) +
    spectralTwoColumns (-eta, 0) (0, -eta) +
    Real.exp (2 * t) • spectralTwoColumns
      (-spectralDiagonalCoefficient m (Q t), -star (spectralCrossCoefficient m (Q t)))
      (-spectralCrossCoefficient m (Q t), -star (spectralDiagonalCoefficient m (Q t)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_CartesianDirectionalCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Constant Cartesian derivatives commute with each other and the Laplacian. -/

open scoped ContDiff Laplacian
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cartesianDerivative_contDiff (f : E → ℂ) (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (cartesianDerivative v f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_CartesianTransportCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The dilation transport and its exact commutator with the Laplacian. -/

open scoped ContDiff Laplacian
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cartesianTransport_contDiff (f : E → ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cartesianTransport f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply (contDiff_id.const_smul (1/2 : ℝ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffTransport
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The moving cutoff has zero transport derivative

This identifies the displayed residual with the actual similarity-equation
defect of the cutoff profile, including its time derivative.
-/

open scoped Laplacian ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def stationarySimilarityDefect (a b : ℝ) (m : ℕ) (Q : E → ℂ) (y : E) : ℂ :=
  Δ Q y + Complex.I * (fderiv ℝ Q y ((1 / 2 : ℝ) • y) + (a : ℂ) * Q y) +
    (b : ℂ) * Q y - oddPowerNonlinearity m (Q y)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialGaugeNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact nonlinear term in the amplitude/phase gauge of the spectral equation. -/

namespace DefocusingNLS
open ProfileCertificate

theorem oddPowerDerivative_gauge (m : ℕ) (Q u : ℂ) :
    oddPowerDerivative m Q (Q*u)=
      oddPowerNonlinearity m Q*(((m+1 : ℕ) : ℂ)*u+(m : ℂ)*star u) := by
  cases m with
  | zero => simp [oddPowerDerivative,oddPowerNonlinearity]
  | succ m =>
    simp only [oddPowerDerivative,add_apply,smul_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe,starL'_apply,smul_eq_mul,star_mul,oddPowerNonlinearity,
      Nat.succ_sub_one]
    simp only [pow_succ,Nat.cast_add,Nat.cast_one]
    ring

theorem oddPowerDerivative_gauge_real (m : ℕ) (Q : ℂ) (f g : ℝ) :
    oddPowerDerivative m Q (Q*((f : ℂ)+Complex.I*(g : ℂ)))-
      oddPowerNonlinearity m Q*((f : ℂ)+Complex.I*(g : ℂ))=
      ((2*(m : ℝ)*‖Q‖^(2*m)*f : ℝ) : ℂ)*Q := by
  rw [oddPowerDerivative_gauge,oddPowerNonlinearity_eq]
  simp only [map_add,map_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I,
    Nat.cast_add,Nat.cast_one]
  push_cast
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalFrame
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The injective physical modulation frame of the actual matched profile -/

open scoped ContDiff ZeroAtInfty

namespace DefocusingNLS

open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def profileSymmetryFrame {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (q t : V) (D : E →L[ℝ] V) : ProfileSymmetryParameters →L[ℝ] V where
  toFun p := p.1 • q + D p.2.1 + p.2.2 • t
  map_add' p r := by simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]; abel
  map_smul' c p := by
    change (c * p.1) • q + D (c • p.2.1) + (c * p.2.2) • t =
      c • (p.1 • q + D p.2.1 + p.2.2 • t)
    simp only [map_smul, smul_add, smul_smul]
  cont := by fun_prop

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialTesting
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integration by parts along each radial line

This is the dense-domain testing identity for the completed contraction.
Tests supported in the positive half-line can later be multiplied by r^11
before this identity is applied.
-/

open MeasureTheory Set LineDeriv
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

/-- Restrict a Schwartz function to a radial line through a unit vector. -/
noncomputable def schwartzRadialRestriction (ω : PhysicalUnitSphere) :
    𝓢(E, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := by
  let L := LinearIsometry.toSpanSingleton ℝ E
    (show ‖ω.1‖ = 1 by simpa only [Metric.mem_sphere, dist_zero_right] using ω.2)
  exact SchwartzMap.compCLMOfAntilipschitz ℂ
    L.toContinuousLinearMap.hasTemperateGrowth L.isometry.antilipschitz

@[simp] theorem schwartzRadialRestriction_apply (ω : PhysicalUnitSphere)
    (f : 𝓢(E, ℂ)) (r : ℝ) : schwartzRadialRestriction ω f r = f (r • ω.1) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolarTesting
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integrable polar tests of the faithful physical realization

The radial variable here is ordinary Lebesgue measure on the real line.
This lets a compactly supported radial test absorb the polar Jacobian before
integration by parts. The test is a bounded functional on physical C0.
-/

open MeasureTheory Set
open scoped ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def physicalLinePolarMeasure : Measure (PhysicalUnitSphere × ℝ) :=
  physicalSphereMeasure.prod volume

theorem integrable_linePolarTest (K : PhysicalUnitSphere × ℝ → ℂ)
    (hK : Integrable K physicalLinePolarMeasure) (f : C₀(E, ℂ)) :
    Integrable (fun p : PhysicalUnitSphere × ℝ => K p * f (p.2 • p.1.1))
      physicalLinePolarMeasure := by
  apply (hK.norm.mul_const ‖f‖).mono'
    (hK.aestronglyMeasurable.mul
      (f.continuous.comp (continuous_snd.smul continuous_fst.subtype_val)).aestronglyMeasurable)
  filter_upwards [] with p
  change ‖K p * f (p.2 • p.1.1)‖ ≤ ‖K p‖ * ‖f‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (physicalCZero_norm_le f _) (norm_nonneg _)

/-- An L¹ polar test is continuous on the actual physical C0 realization. -/
noncomputable def physicalPolarTest (K : PhysicalUnitSphere × ℝ → ℂ)
    (hK : Integrable K physicalLinePolarMeasure) : C₀(E, ℂ) →L[ℂ] ℂ := by
  let L : C₀(E, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ p, K p * f (p.2 • p.1.1) ∂physicalLinePolarMeasure
      map_add' := by
        intro f g
        simp only [ZeroAtInftyContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_linePolarTest K hK f) (integrable_linePolarTest K hK g)
      map_smul' := by
        intro c f
        change (∫ p, K p * (c * f (p.2 • p.1.1)) ∂physicalLinePolarMeasure) =
          c * ∫ p, K p * f (p.2 • p.1.1) ∂physicalLinePolarMeasure
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with p
        ring }
  refine L.mkContinuous (∫ p, ‖K p‖ ∂physicalLinePolarMeasure) ?_
  intro f
  apply (norm_integral_le_integral_norm _).trans
  calc
    (∫ p, ‖K p * f (p.2 • p.1.1)‖ ∂physicalLinePolarMeasure) ≤
        ∫ p, ‖K p‖ * ‖f‖ ∂physicalLinePolarMeasure := by
      apply integral_mono (integrable_linePolarTest K hK f).norm (hK.norm.mul_const ‖f‖)
      intro p
      change ‖K p * f (p.2 • p.1.1)‖ ≤ ‖K p‖ * ‖f‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (physicalCZero_norm_le f _) (norm_nonneg _)
    _ = (∫ p, ‖K p‖ ∂physicalLinePolarMeasure) * ‖f‖ := integral_mul_const _ _

@[simp] theorem physicalPolarTest_apply (K : PhysicalUnitSphere × ℝ → ℂ)
    (hK : Integrable K physicalLinePolarMeasure) (f : C₀(E, ℂ)) :
    physicalPolarTest K hK f =
      ∫ p, K p * f (p.2 • p.1.1) ∂physicalLinePolarMeasure := rfl

/-- Product tests are integrable without regularity of the angular factor. -/
theorem integrable_linePolarProduct (h : PhysicalUnitSphere → ℂ) (φ : ℝ → ℂ)
    (hh : Integrable h physicalSphereMeasure) (hφ : Integrable φ) :
    Integrable (fun p : PhysicalUnitSphere × ℝ => star (h p.1) * φ p.2)
      physicalLinePolarMeasure := by
  have hs : Integrable (fun ω => star (h ω)) physicalSphereMeasure := by
    apply hh.norm.mono' hh.aestronglyMeasurable.star
    filter_upwards [] with ω
    change ‖star (h ω)‖ ≤ ‖h ω‖
    exact le_of_eq (norm_star _)
  exact hs.mul_prod hφ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolynomialLaplacian
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The algebraic Laplacian on twelve-dimensional polynomials

The radius-multiplication identity is the algebraic ingredient for reducing
sphere polynomial moments to homogeneous harmonic moments.
-/

open MvPolynomial

namespace DefocusingNLS

noncomputable def physicalPolynomialLaplacian :
    PhysicalRealPolynomial →ₗ[ℝ] PhysicalRealPolynomial :=
  ∑ i : Fin 12, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

noncomputable def physicalRadiusPolynomial : PhysicalRealPolynomial :=
  ∑ i : Fin 12, (X i) ^ 2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolynomialCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Cartesian realization of the algebraic polynomial Laplacian

This identifies the algebraic harmonic polynomials used in the sphere-density
argument with smooth Cartesian harmonic functions.
-/

open MvPolynomial
open scoped ContDiff Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def physicalPolynomialFunction : PhysicalRealPolynomial →ₐ[ℝ] (E → ℂ) :=
  MvPolynomial.aeval (fun i x => (x i : ℂ))

@[simp] theorem physicalPolynomialFunction_C (c : ℝ) (x : E) :
    physicalPolynomialFunction (C c) x = (c : ℂ) := by
  simp [physicalPolynomialFunction]

@[simp] theorem physicalPolynomialFunction_X (i : Fin 12) (x : E) :
    physicalPolynomialFunction (X i) x = (x i : ℂ) := by
  simp [physicalPolynomialFunction]

@[simp] theorem physicalPolynomialFunction_C_eq (c : ℝ) :
    physicalPolynomialFunction (C c) = (fun _ : E => (c : ℂ)) := by
  funext x
  exact physicalPolynomialFunction_C c x

@[simp] theorem physicalPolynomialFunction_X_eq (i : Fin 12) :
    physicalPolynomialFunction (X i) = (fun x : E => (x i : ℂ)) := by
  funext x
  exact physicalPolynomialFunction_X i x

theorem physicalPolynomialFunction_contDiff (p : PhysicalRealPolynomial) :
    ContDiff ℝ ∞ (physicalPolynomialFunction p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [physicalPolynomialFunction_C_eq] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E => (c : ℂ)))
  | add p q hp hq =>
    have he : physicalPolynomialFunction (p + q) =
        (fun x => physicalPolynomialFunction p x + physicalPolynomialFunction q x) := by
      funext x
      simp only [map_add, Pi.add_apply]
    rw [he]
    exact hp.add hq
  | mul_X p i hp =>
    have hi : ContDiff ℝ ∞ (fun x : E => (x i : ℂ)) := by
      simpa only [Function.comp_def, PiLp.proj_apply, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have he : physicalPolynomialFunction (p * X i) =
        (fun x => physicalPolynomialFunction p x * (x i : ℂ)) := by
      funext x
      simp only [map_mul, Pi.mul_apply, physicalPolynomialFunction_X]
    rw [he]
    exact hp.mul hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpherePolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.physicalPolarTest_apply _root_.OAI.DefocusingNLS.schwartzRadialRestriction_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial moments separate continuous functions on the physical sphere

Coordinate polynomials are dense by Stone-Weierstrass. This is the first
step toward detecting a nonzero spherical harmonic coefficient.
-/

open MeasureTheory Set

namespace DefocusingNLS

noncomputable def physicalSphereCoordinate (i : Fin 12) : C(PhysicalUnitSphere, ℝ) :=
  ⟨fun z => (z.1 : EuclideanSpace ℝ (Fin 12)) i, by fun_prop⟩

noncomputable def physicalSpherePolynomial :
    MvPolynomial (Fin 12) ℝ →ₐ[ℝ] C(PhysicalUnitSphere, ℝ) :=
  MvPolynomial.aeval physicalSphereCoordinate

@[simp] theorem physicalSpherePolynomial_X (i : Fin 12) :
    physicalSpherePolynomial (MvPolynomial.X i) = physicalSphereCoordinate i := by
  simp [physicalSpherePolynomial]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSphereHarmonicSpan
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Harmonic polynomial restrictions span the sphere polynomials -/

open Set MeasureTheory MvPolynomial

namespace DefocusingNLS

def physicalHarmonicPolynomialRestrictions : Set C(PhysicalUnitSphere, ℝ) :=
  {f | ∃ (p : PhysicalRealPolynomial) (n : ℕ), p.IsHomogeneous n ∧
    physicalPolynomialLaplacian p = 0 ∧ physicalSpherePolynomial p = f}

noncomputable def physicalHarmonicPolynomialSpan : Submodule ℝ C(PhysicalUnitSphere, ℝ) :=
  Submodule.span ℝ physicalHarmonicPolynomialRestrictions

noncomputable def physicalSphereMoment (f : C(PhysicalUnitSphere, ℂ)) :
    C(PhysicalUnitSphere, ℝ) →ₗ[ℝ] ℂ where
  toFun g := ∫ z, (g z : ℂ) * f z ∂physicalSphereMeasure
  map_add' g h := by
    have hg : Integrable (fun z => (g z : ℂ) * f z) physicalSphereMeasure :=
      ((Complex.continuous_ofReal.comp g.continuous).mul f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hh : Integrable (fun z => (h z : ℂ) * f z) physicalSphereMeasure :=
      ((Complex.continuous_ofReal.comp h.continuous).mul f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [ContinuousMap.add_apply, Complex.ofReal_add, add_mul]
    exact integral_add hg hh
  map_smul' c g := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.ofReal_mul,
      mul_assoc]
    exact integral_const_mul _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolynomialHarmonic
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Degree-zero extensions of homogeneous harmonic polynomials

The ambient Laplacian of the extension is the spherical eigenvalue
`-ell * (ell + 10) / r²`. This supplies actual angular tests rather than an
assumed complete family of spherical harmonics.
-/

open Set MvPolynomial
open scoped ContDiff Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def physicalHarmonicExtension (p : PhysicalRealPolynomial) (ell : ℕ)
    (x : E) : ℂ :=
  physicalRadiusPower (-(ell : ℝ) / 2) x * physicalPolynomialFunction p x

theorem physicalHarmonicExtension_contDiffAt (p : PhysicalRealPolynomial) (ell : ℕ)
    (x : E) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (physicalHarmonicExtension p ell) x :=
  (physicalRadiusPower_contDiffAt _ x hx).mul
    (physicalPolynomialFunction_contDiff p).contDiffAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialCompletion
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Local integrability of the completed radial derivative

The extension by zero is only a measurable representative. On positive radii
its weighted square integral is exactly the polar L² integral.
-/

open MeasureTheory Set Filter

namespace DefocusingNLS

noncomputable def positiveRadiusExtension (g : PhysicalPositiveRadius → ℂ) (r : ℝ) : ℂ :=
  if h : 0 < r then g ⟨r, h⟩ else 0

@[simp] theorem positiveRadiusExtension_coe (g : PhysicalPositiveRadius → ℂ)
    (r : PhysicalPositiveRadius) : positiveRadiusExtension g r = g r := by
  unfold positiveRadiusExtension
  split
  · rfl
  · rename_i h
    exact (h r.2).elim

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialTestPairing
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded radial test functionals on the actual homogeneous completion

Tensor-product tests turn the completed Cartesian derivatives into bounded
functionals. Their exact radial integral formula is the bridge used when
passing radial integration by parts through the Schwartz completion.
-/

open MeasureTheory

namespace DefocusingNLS

/-- Square-integrable radial and angular factors give a polar L² test. -/
theorem memLp_polarProductTest (h : PhysicalUnitSphere → ℂ)
    (ψ : PhysicalPositiveRadius → ℂ)
    (hh : MemLp h 2 physicalSphereMeasure) (hψ : MemLp ψ 2 physicalRadiusMeasure) :
    MemLp (fun p : PhysicalUnitSphere × PhysicalPositiveRadius =>
      h p.1 * star (ψ p.2)) 2 physicalPolarMeasure := by
  have hm := hh.aestronglyMeasurable.comp_fst.mul hψ.aestronglyMeasurable.star.comp_snd
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hi := ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh).mul_prod
    ((memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ)
  simpa only [Pi.mul_apply, Pi.star_apply, Function.comp_apply, norm_mul, norm_star, mul_pow] using hi

noncomputable def polarProductTest (h : PhysicalUnitSphere → ℂ)
    (ψ : PhysicalPositiveRadius → ℂ)
    (hh : MemLp h 2 physicalSphereMeasure) (hψ : MemLp ψ 2 physicalRadiusMeasure) :
    Lp ℂ 2 physicalPolarMeasure :=
  (memLp_polarProductTest h ψ hh hψ).toLp (fun p => h p.1 * star (ψ p.2))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralGrowthEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Applying polynomial derivative growth to the actual circular equation -/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def homogeneousSpectralDifferential (ν νp νm eta : ℂ) (m : ℕ) :
    Fin 6 → HomogeneousSpectralExpr :=
  let q := HomogeneousSpectralExpr.coordinate 0
  let dq := HomogeneousSpectralExpr.coordinate 1
  let p := HomogeneousSpectralExpr.coordinate 2
  let dp := HomogeneousSpectralExpr.coordinate 3
  let n := HomogeneousSpectralExpr.coordinate 4
  let dn := HomogeneousSpectralExpr.coordinate 5
  let c := HomogeneousSpectralExpr.constant
  let e := HomogeneousSpectralExpr.exponential
  let a := HomogeneousSpectralExpr.add
  let M := HomogeneousSpectralExpr.mul
  let star := HomogeneousSpectralExpr.conjugate
  let pow := HomogeneousSpectralExpr.pow
  let D := M (c (m + 1)) (M (pow q m) (pow (star q) m))
  let C := M (c m) (M (pow q (m + 1)) (pow (star q) (m - 1)))
  ![dq,
    a (a (M (c (-(2 * ν + 10))) dq) (M (M (c (-Complex.I / 2)) e) dq))
      (a (M (c (-(ν * (ν + 10)))) q) (M (pow q (m + 1)) (pow (star q) m))),
    dp,
    a (a (M (c (-(2 * νp + 10))) dp) (M (M (c (-Complex.I / 2)) e) dp))
      (a (M (c (-(νp * (νp + 10) - eta))) p) (a (M D p) (M C n))),
    dn,
    a (a (M (c (-(2 * νm + 10))) dn) (M (M (c (Complex.I / 2)) e) dn))
      (a (M (c (-(νm * (νm + 10) - eta))) n) (a (M (star D) n) (M (star C) p)))]

noncomputable def homogeneousCoupledSpectralField (ν νp νm eta : ℂ) (m : ℕ)
    (t : ℝ) (w : (ℂ × ℂ) × V₄) : (ℂ × ℂ) × V₄ :=
  (radialExteriorODEField ν m t w.1,
    circularLeadingField t w.2 + circularBoundedField νp νm eta m w.1.1 w.2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSampledNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact nonlinear Fourier coefficients of a compact physical profile -/

open scoped SchwartzMap ComplexConjugate

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

@[simp] theorem schwartzOddPower_apply (m : ℕ) (ψ : 𝓢(E, ℂ)) (x : E) :
    schwartzOddPower m ψ x = oddPowerNonlinearity m (ψ x) := by
  induction m with
  | zero => simp [schwartzOddPower, oddPowerNonlinearity]
  | succ m ih =>
    change (schwartzOddPower m ψ x * conj (ψ x)) * ψ x = _
    rw [ih]
    simp only [oddPowerNonlinearity, pow_succ, starRingEnd_apply]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusDiscreteRadius
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Equal similarity-time steps in the actual expanding radii -/

open scoped NNReal

namespace DefocusingNLS

local notation "Radius" => {L : ℝ // 1 ≤ L}

noncomputable def expandingDiscreteRadius (L : Radius) (T : ℝ≥0) (n : ℕ) : Radius :=
  ⟨expandingRadius L.1 ((n : ℝ) * T),
    L.2.trans (expandingRadius_ge L.1 _ L.2 (mul_nonneg (Nat.cast_nonneg n) T.2))⟩

@[simp] theorem expandingDiscreteRadius_zero (L : Radius) (T : ℝ≥0) :
    expandingDiscreteRadius L T 0 = L := by
  apply Subtype.ext
  simp [expandingDiscreteRadius, expandingRadius]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffProfileModeDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Time derivative of the actual cutoff-profile Fourier coefficients

The physical volume factor disappears after rescaling to the fixed cutoff.
Differentiating then takes place on a fixed compact support.
-/

open MeasureTheory
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

theorem positive_radius (L t : ℝ) (hL : 0 < L) : 0 < expandingRadius L t :=
  mul_pos hL (Real.exp_pos _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FiniteSymmetryBackward
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward symmetry evolution is a contraction in product coordinates. -/

namespace DefocusingNLS
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

noncomputable def symmetryCoordinateEvolution (G : V →L[ℂ] V) (t : ℝ) :
    SymmetryCoordinates G →L[ℂ] SymmetryCoordinates G :=
  (ContinuousLinearMap.id ℂ _).prodMap
    (((Real.exp t : ℂ) • ContinuousLinearMap.id ℂ _).prodMap
      ((Real.exp (t/2) : ℂ) • ContinuousLinearMap.id ℂ _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalModulationParameters
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The invertible leading map for the fourteen modulation parameters -/

namespace DefocusingNLS

noncomputable def physicalModulationParameterEquiv (b : ℝ) :
    ProfileSymmetryParameters ≃L[ℝ] ProfileSymmetryParameters where
  toFun p := (-p.1 + b * p.2.2, p.2.1, p.2.2)
  invFun p := (-p.1 + b * p.2.2, p.2.1, p.2.2)
  left_inv p := by
    rcases p with ⟨θ, v, t⟩
    simp only [Prod.mk.injEq, and_true]
    ring
  right_inv p := by
    rcases p with ⟨θ, v, t⟩
    simp only [Prod.mk.injEq, and_true]
    ring
  map_add' p q := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add]
      ring
    · rfl
  map_smul' c p := by
    apply Prod.ext
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem physicalModulationParameterEquiv_apply (b : ℝ) (p : ProfileSymmetryParameters) :
    physicalModulationParameterEquiv b p = (-p.1 + b * p.2.2, p.2.1, p.2.2) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphPointSources
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual projected point sources on weighted pair sequences

These definitions package the nonlinear remainder and the linear coordinate
commutation defect. The extension is only outside the fixed sequence ball;
inside that ball their values are exactly the endpoint sources.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

noncomputable def stableFrameForwardSource
    (ζ : ℕ → F →L[ℝ] E) (π : ℕ → E →L[ℝ] F) (h : ℕ → E → E)
    (n : ℕ) (v : E × F) : E :=
  stableFrameProjection (ζ (n + 1)) (π (n + 1)) (h n (stableFrameAssembly (ζ n) v))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphSlabGluing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Gluing the finite trajectories selected by a stable endpoint sequence

Adjacent closed slabs agree at their endpoints.  Their locally finite cover
therefore gives one continuous trajectory, with the same geometric decay
between the discrete times.  This is a supporting construction; its inputs
are actual finite trajectories and their proved endpoint identities.
-/

open Set Filter Topology

namespace DefocusingNLS

section Topological

variable {E : Type*} [TopologicalSpace E]

theorem gluedSlabPath_eq (M : ℝ) (hM : 0 < M)
    (u : ℕ → C(Icc (0 : ℝ) M, E))
    (hjoin : ∀ n, u n ⟨M, hM.le, le_rfl⟩ = u (n + 1) ⟨0, le_rfl, hM.le⟩)
    (n : ℕ) (t : ℝ) (ht : t ∈ equalSlabInterval M n) :
    gluedSlabPath M hM u hjoin t = equalSlabPiece M hM u n t := by
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg n) hM.le).trans ht.1
  rw [gluedSlabPath, dite_eq_left ht0]
  exact Set.iUnionLift_of_mem _ ht

theorem continuousOn_gluedSlabPath (M : ℝ) (hM : 0 < M)
    (u : ℕ → C(Icc (0 : ℝ) M, E))
    (hjoin : ∀ n, u n ⟨M, hM.le, le_rfl⟩ = u (n + 1) ⟨0, le_rfl, hM.le⟩) :
    ContinuousOn (gluedSlabPath M hM u hjoin) (Ici 0) := by
  rw [← equalSlabInterval_cover M hM]
  apply (equalSlabInterval_locallyFinite M hM).continuousOn_iUnion
    (fun _ => isClosed_Icc)
  intro n
  exact (continuous_equalSlabPiece M hM u n).continuousOn.congr
    (fun t ht => gluedSlabPath_eq M hM u hjoin n t ht)

end Topological

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedProfileBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The constructed profile supplies the concrete uniform cutoff and residual bounds. -/

open Set
open scoped ContDiff SchwartzMap
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingA_bounds (n : ℕ) (w : RadialShootingDisk) :
    0 < radialShootingA n ∧ radialShootingA n < 1 := by
  have hp := radialShootingInner_power_pos n w
  have hn : (1 : ℝ) ≤ ((n+radialInnerShootingThreshold : ℕ) : ℝ) := by exact_mod_cast hp
  unfold radialShootingA
  constructor
  · exact one_div_pos.mpr (by linarith)
  · exact (div_lt_one (by linarith)).mpr (by linarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMovingDeformation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Both actual radial deformation eigenvalues approach one half along escaping tails. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingNu_subsequence_tendsto (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (nhds z₀)) :
    Tendsto (fun i => radialShootingNu (s i) (z i)) atTop
      (nhds (-2*radialShootingQ z₀)) := by
  have hq := continuous_radialShootingQ.continuousAt.tendsto.comp hz
  simpa only [radialShootingNu,Function.comp_def,sub_zero] using!
    (hq.const_mul (-2)).sub
      ((tendsto_one_div_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1/(n : ℂ)) atTop (nhds 0)).comp hs.tendsto_atTop)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMassDivergence
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact radial divergence identity for the true mass density and velocity. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMassFlux (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) : ℝ :=
  radialMassDensity n z r*radialVelocity (6-2*radialShootingA n)
    (fun t => ‖radialMatchedProfile n z t‖) r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularDensity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Regular weighted angular coefficients at the radial origin. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialAngularSlope (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) : ℝ :=
  9*r^8*‖radialMatchedProfile n z r‖^2+
    2*r^9*(star (radialMatchedProfile n z r)*deriv (radialMatchedProfile n z) r).re

noncomputable def radialMatchedVelocityRatio (n : ℕ) (z : ProfileMatchingBall) : ℝ → ℝ :=
  radialVelocityRatio (6-2*radialShootingA n) (fun r => ‖radialMatchedProfile n z r‖)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVirialEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weighted virial integration for the radial differential expression. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialDriftDensity (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) : ℝ :=
  (6-2*radialShootingA n)/2*radialMassDensity n z r-
    radialMassSlope n z r*radialMatchedVelocity n z r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarForms
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar Green form and transport form used by the real spectral system. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialScalarForm (n : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (q f g : ℝ → ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..R, radialMassDensity n z r*deriv f r*deriv g r)+
    ∫ r in (0 : ℝ)..R, radialMassDensity n z r*q r*f r*g r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralTesting
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Testing the complexified radial spectral equation in real coordinates. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialScalarVirial (n : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (q dq f : ℝ → ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..R, radialDriftDensity n z r*(deriv f r)^2)-
    (6-2*radialShootingA n)/2*(∫ r in (0 : ℝ)..R, radialMassDensity n z r*q r*(f r)^2)-
    (1/2)*(∫ r in (0 : ℝ)..R, radialMassFlux n z r*dq r*(f r)^2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar energy identities with the precise outgoing boundary terms. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialSpectralBoundary (n : ℕ) (z : ProfileMatchingBall)
    (R s t : ℝ) (q f g : ℝ → ℝ) : ℝ :=
  (1/2)*radialMassFlux n z R*(q R*(f R)^2-(deriv f R)^2)-
    radialMassDensity n z R*(s*f R+t*g R)*deriv f R

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularForms
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The angular part of the radial spectral form and its exact testing identity. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialAngularForm (n : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, radialAngularDensity n z r*f r*g r

noncomputable def radialAngularVirial (n : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (f : ℝ → ℝ) : ℝ :=
  -((6-2*radialShootingA n)/2)*radialAngularForm n z R f f+
    ∫ r in (0 : ℝ)..R, radialMatchedVelocityRatio n z r*radialAngularDensity n z r*(f r)^2

noncomputable def radialAngularBoundary (n : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1/2 : ℝ)*radialAngularDensity n z R*radialMatchedVelocity n z R*(f R)^2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularScalar
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Adding a spherical-harmonic eigenvalue to the regular scalar spectral forms. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialAngularScalarForm (n : ℕ) (z : ProfileMatchingBall) (η R : ℝ)
    (q f g : ℝ → ℝ) : ℝ :=
  radialScalarForm n z R q f g+η*radialAngularForm n z R f g

noncomputable def radialAngularScalarVirial (n : ℕ) (z : ProfileMatchingBall) (η R : ℝ)
    (q dq f : ℝ → ℝ) : ℝ :=
  radialScalarVirial n z R q dq f+η*radialAngularVirial n z R f

noncomputable def radialAngularScalarBoundary (n : ℕ) (z : ProfileMatchingBall) (η R s t : ℝ)
    (q f g : ℝ → ℝ) : ℝ :=
  radialSpectralBoundary n z R s t q f g+η*radialAngularBoundary n z R f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexCoreConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual inner profiles converge in C1 to one on the core and the free IVP on the tail. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_coupled_complex_C1_convergence (R l b : ℝ)
    (hRlow : (3+7/10000 : ℝ) ≤ R) (hRu : R ≤ (10/3 : ℝ))
    (hl : (3 : ℝ) ≤ l) (hlR : l < R) (hlwidth : R-l ≤ (1/1000 : ℝ))
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (F G : ℝ → ℂ) (hFc : Continuous F) (hGc : Continuous G)
    (hFI : ∀ r ∈ Icc l R, F r=1+∫ t in l..r, G t)
    (hGI : ∀ r ∈ Icc l R, G r=∫ t in l..r,
      -radialFreeCoefficient t*G t-(b : ℂ)*F t)
    (hB : ∀ r ∈ Icc l R, ‖F r‖ ≤ 2 ∧ ‖G r‖ ≤ 2)
    (P : ℕ → RadialInnerData) (hR : ∀ n, (P n).R=R) (H : ℕ → ℝ → ℝ)
    (hH : ∀ n, RadialInnerOutputSpec (P n).p R (P n).lo (P n).c (P n).b (H n) (H n))
    (hp : Tendsto (fun n => (P n).p) atTop atTop)
    (hcT : Tendsto (fun n => (P n).c) atTop (𝓝 6))
    (hbT : Tendsto (fun n => (P n).b) atTop (𝓝 b))
    (hloT : Tendsto (fun n => (P n).lo) atTop (𝓝 ‖F R‖)) :
    TendstoUniformlyOn
      (fun n => radialPolar (H n) (radialPhase (P n).c (radialClampedAmplitude R (H n))))
      (fun r => if r ≤ l then 1 else F r) atTop (Icc 0 R) ∧
    TendstoUniformlyOn
      (fun n => deriv (radialPolar (H n) (radialPhase (P n).c (radialClampedAmplitude R (H n)))))
      (fun r => if r ≤ l then 0 else G r) atTop (Icc 0 R) := by
  have hsub := radial_free_modulus_lt_one b l R hb hl hRu hlR.le hlwidth F G hFc hGc hFI hGI hB
  obtain ⟨A,D,hA,hD,hTA,hTD,hcore,hDl,htail⟩ := radial_coupled_C1_core_convergence R l b hRlow hRu
    hl hlR.le hlwidth hb F G hFc hGc hFI hGI hB (hsub R ⟨hlR,le_rfl⟩) P hR H hH hp hcT hbT hloT
  have hAI : ∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1 := by
    intro r hr
    exact ⟨ge_of_tendsto' (hTA.tendsto_at hr) (fun n =>
      (P n).lo_lower.trans ((hH n).2.2.2.2.1 r hr).1.1),
      le_of_tendsto' (hTA.tendsto_at hr) (fun n => ((hH n).2.2.2.2.1 r hr).1.2)⟩
  have hAD : ∀ r ∈ Ioo 0 R, HasDerivAt A (D r) r := by
    intro r hr
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hTD.mono Ioo_subset_Icc_self)
      (Eventually.of_forall (fun n t _ => ((hH n).1 t).hasDerivAt))
      (fun t ht => hTA.tendsto_at ⟨ht.1.le,ht.2.le⟩) hr
  have hfree := radial_inner_limit_free_equation R P hR H hH hp 6 b (by norm_num) hcT hbT
    A D hA hD hAI hTA hTD
  have hDE : ∀ r ∈ Ioo l R, HasDerivAt D (-11/r*D r-radialAmplitudePotential 6 b A r*A r) r := by
    intro r hr
    apply (hfree r ⟨by linarith [hr.1],hr.2⟩ _).2
    rw [htail ⟨hr.1.le,hr.2.le⟩]
    exact hsub r ⟨hr.1,hr.2.le⟩
  have hid := radial_core_polar_identification R l b hl hlR hRu hlwidth hb A D hA hD
    (fun r hr => lt_of_lt_of_le (by norm_num) (hAI r hr).1) hcore hDl
    (fun r hr => hAD r ⟨by linarith [hr.1],hr.2⟩) hDE F G hFc hGc hFI hGI
  have hconv := radial_reconstruction_C1_convergence R (by linarith)
    (fun n => (P n).c) 6 (fun n => (P n).hc) hcT H A D (fun n => (hH n).1) hA hD
    (fun n r hr => ⟨(P n).lo_lower.trans ((hH n).2.2.2.2.1 r hr).1.1,
      ((hH n).2.2.2.2.1 r hr).1.2⟩) hTA hTD
  have hDzero := radial_plateau_derivative_zero l (by linarith) A D hD hcore
    (fun r hr => hAD r ⟨hr.1,hr.2.trans hlR⟩)
  constructor
  · apply hconv.1.congr_right
    intro r hr
    dsimp only
    by_cases hrl : r ≤ l
    · have hr' : r ∈ Icc 0 l := ⟨hr.1,hrl⟩
      simp only [hrl,ite_true, if_true]
      dsimp [radialPolar]
      rw [hcore hr',radial_phase_zero_on_plateau R l (by linarith) hlR.le A hcore r hr']
      simp
    · simp only [hrl,ite_false, if_false]
      exact hid.1 ⟨(not_le.mp hrl).le,hr.2⟩
  · apply hconv.2.congr_right
    intro r hr
    dsimp only
    by_cases hrl : r ≤ l
    · have hr' : r ∈ Icc 0 l := ⟨hr.1,hrl⟩
      simp only [hrl,ite_true, if_true]
      dsimp [radialPolarSlope,radialPhaseSpeed]
      rw [hDzero hr',radial_velocity_on_plateau l A hcore r hr']
      simp
    · simp only [hrl,ite_false, if_false]
      exact hid.2 ⟨(not_le.mp hrl).le,hr.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexScalarAction
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complexification of the existing radial scalar action and test.
The real and imaginary components retain the checked integration identities. -/

namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialComplexAngularAction (n : ℕ) (z : ProfileMatchingBall) (eta : ℝ)
    (q : ℝ → ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  -(radialMassDensity n z r : ℂ)*deriv (deriv f) r-
    (radialMassSlope n z r : ℂ)*deriv f r+
    (radialMassDensity n z r*q r+eta*radialAngularDensity n z r : ℝ)*f r

noncomputable def radialComplexTest (n : ℕ) (z : ProfileMatchingBall) (s : ℝ)
    (f : ℝ → ℂ) (r : ℝ) : ℂ := (s : ℂ)*f r+(radialMatchedVelocity n z r : ℂ)*deriv f r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexVirial
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact complex scalar virial formula is the sum of the two checked
real formulas, with the physical outer boundary retained. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialComplexAngularForm (n : ℕ) (z : ProfileMatchingBall)
    (eta R : ℝ) (q : ℝ → ℝ) (f : ℝ → ℂ) : ℝ :=
  radialAngularScalarForm n z eta R q (fun r => (f r).re) (fun r => (f r).re)+
    radialAngularScalarForm n z eta R q (fun r => (f r).im) (fun r => (f r).im)

noncomputable def radialComplexAngularVirial (n : ℕ) (z : ProfileMatchingBall)
    (eta R : ℝ) (q dq : ℝ → ℝ) (f : ℝ → ℂ) : ℝ :=
  radialAngularScalarVirial n z eta R q dq (fun r => (f r).re)+
    radialAngularScalarVirial n z eta R q dq (fun r => (f r).im)

noncomputable def radialComplexAngularBoundary (n : ℕ) (z : ProfileMatchingBall)
    (eta R s : ℝ) (q : ℝ → ℝ) (f : ℝ → ℂ) : ℝ :=
  radialAngularScalarBoundary n z eta R s 0 q (fun r => (f r).re) (fun r => (f r).re)+
    radialAngularScalarBoundary n z eta R s 0 q (fun r => (f r).im) (fun r => (f r).im)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorProfileLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the actual exterior profile on each fixed annulus. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialShootingFreeExterior (z : ProfileMatchingBall) (r : ℝ) : ℂ :=
  Complex.exp ((-2*radialShootingQ z)*(Real.log r : ℂ))*
    (radialFreeSlowJet (radialShootingQ z) (radialShootingM z) (Real.log r)).1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingComplexLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Full complex C1 convergence of the actual inner shooting profiles. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radialShootingInner_complex_C1_limit (s : ℕ → ℕ) (hs : StrictMono s)
    (w : ℕ → RadialShootingDisk) (w₀ : RadialShootingDisk)
    (hw : Tendsto w atTop (𝓝 w₀)) :
    TendstoUniformlyOn (fun i => radialShootingInnerComplex (s i) (w i))
      (fun r => if r ≤ radialShootingR w₀ then 1 else (radialFreeInnerJet w₀ r).1)
      atTop (Icc 0 innerBoundaryRadius) ∧
    TendstoUniformlyOn (fun i => deriv (radialShootingInnerComplex (s i) (w i)))
      (fun r => if r ≤ radialShootingR w₀ then 0 else (radialFreeInnerJet w₀ r).2)
      atTop (Icc 0 innerBoundaryRadius) := by
  have hsn : Tendsto (fun i => s i+radialInnerShootingThreshold) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hs.tendsto_atTop
  have hp : Tendsto (fun i => (radialShootingInnerData (s i) (w i)).p) atTop atTop := by
    simp only [radialShootingInnerData_p]
    exact tendsto_atTop_mono (fun i => by omega) hs.tendsto_atTop
  have hc : Tendsto (fun i => (radialShootingInnerData (s i) (w i)).c) atTop (nhds 6) := by
    simp only [radialShootingInnerData_c]
    have ht := ((tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (nhds 0)).comp hsn).const_sub 6
    simpa only [Function.comp_def,sub_zero] using ht
  have hbc : Continuous radialShootingB := by unfold radialShootingB; fun_prop
  have hb : Tendsto (fun i => (radialShootingInnerData (s i) (w i)).b) atTop
      (nhds (radialShootingB w₀)) := by
    simpa only [radialShootingInnerData_b] using! hbc.continuousAt.tendsto.comp hw
  have hlo : Tendsto (fun i => (radialShootingInnerData (s i) (w i)).lo) atTop
      (nhds ‖(radialFreeInnerJet w₀ innerBoundaryRadius).1‖) := by
    simpa only [radialShootingInnerData_lo] using!
      continuous_radialFreeInner_boundary.fst.norm.continuousAt.tendsto.comp hw
  obtain ⟨hb₀,hR₀,hu,hlu,hwidth,hshell⟩ := radialShooting_geometry w₀
  have hslt : radialShootingR w₀ < innerBoundaryRadius := by linarith [hshell.1]
  obtain ⟨hJ,hFI,hGI,hbound,_⟩ := radialFreeInnerJet_spec w₀
  have hconv := radial_coupled_complex_C1_convergence innerBoundaryRadius (radialShootingR w₀)
    (radialShootingB w₀) innerBoundaryRadius_lower hu hR₀ hslt hwidth hb₀
    (fun r => (radialFreeInnerJet w₀ r).1) (fun r => (radialFreeInnerJet w₀ r).2)
    hJ.fst hJ.snd hFI hGI (fun r _ => hbound r)
    (fun i => radialShootingInnerData (s i) (w i)) (fun i => radialShootingInnerData_R (s i) (w i))
    (fun i => radialShootingInnerAmplitude (s i) (w i))
    (fun i => by simpa only [radialShootingInnerData_R] using
      radialShootingInnerAmplitude_spec (s i) (w i)) hp hc hb hlo
  simpa only [radialShootingInnerComplex] using hconv

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedProfileLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual matched profiles converge on each fixed ball, including their mass weights. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedFreeProfile (z : ProfileMatchingBall) (r : ℝ) : ℂ :=
  if r ≤ innerBoundaryRadius then
    if r ≤ radialShootingR (profileMatchingParameter z) then 1
    else (radialFreeInnerJet (profileMatchingParameter z) r).1
  else radialShootingFreeExterior z r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedMultiplierLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The mass and transport multipliers of the actual matched family. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedFreeMassFunction (z : ProfileMatchingBall) (r : ℝ) : ℝ :=
  ‖radialMatchedFreeProfile z r‖^2

noncomputable def radialMatchedFreeTransportFunction (z : ProfileMatchingBall) (r : ℝ) : ℝ :=
  6*(r*radialAverage (radialMatchedFreeMassFunction z) r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreePhysicalEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual free H profile solves the stationary radial equation in physical radius. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialShootingFreeJet (z : ProfileMatchingBall) : ℝ → ℂ × ℂ :=
  spectralPhysicalJet (-2*radialShootingQ z) (radialFreeSlowJet (radialShootingQ z) (radialShootingM z))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedEvenProfile
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A smooth nonvanishing extension of the actual profile to signed radii. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedEvenProfile (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) : ℂ :=
  radialMatchedCartesian n z (r • (EuclideanSpace.basisFun (Fin 12) ℝ) 0)

theorem radialMatchedEvenProfile_eq (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) :
    radialMatchedEvenProfile n z r=radialMatchedProfile n z |r| := by
  simp only [radialMatchedEvenProfile,radialMatchedCartesian,norm_smul,Real.norm_eq_abs,
    (EuclideanSpace.basisFun (Fin 12) ℝ).norm_eq_one,mul_one]

theorem radialMatchedEvenProfile_nonneg (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) (hr : 0 ≤ r) :
    radialMatchedEvenProfile n z r=radialMatchedProfile n z r := by
  rw [radialMatchedEvenProfile_eq,abs_of_nonneg hr]

theorem radialMatchedEvenProfile_ne_zero (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (r : ℝ) : radialMatchedEvenProfile n z r ≠ 0 := by
  rw [radialMatchedEvenProfile_eq]
  exact radialMatchedProfile_ne_zero n z hX |r| (abs_nonneg r)

theorem radialMatchedEvenProfile_eventuallyEq (n : ℕ) (z : ProfileMatchingBall)
    (r : ℝ) (hr : 0 < r) :
    radialMatchedEvenProfile n z =ᶠ[𝓝 r] radialMatchedProfile n z := by
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact radialMatchedEvenProfile_nonneg n z t ht.le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicRepresentative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuous positive-radius representatives of the completed harmonic coordinates. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralHarmonicRepresentative (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicEnergy ell R) : ℝ → ℂ :=
  spectralRadialRepresentative R hR (spectralHarmonicRadialForget ell R u)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCountingBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniform zero-free counting boundary for the true tail homotopy -/

namespace DefocusingNLS

attribute [local irreducible] matchingHomotopyColumn matchingColumnDeterminant

noncomputable def spectralHomotopyDeterminant (ell : ℕ) (b Z ρ : ℝ) (z : ℂ) : ℂ :=
  matchingColumnDeterminant
    (matchingHomotopyColumn (ell + 5) 8 (Complex.I * Z) ρ (spectralQ ell 1 b z))
    (matchingHomotopyColumn (ell + 5) 8 (-Complex.I * Z) ρ (spectralQ ell (-1) b z))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralEndpointMultiplicity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The outgoing normalization preserves zero multiplicities -/

open Filter Topology

namespace DefocusingNLS

attribute [local irreducible] matchingHomotopyColumn normalizedMatchingC slowBoundaryColumn

noncomputable def spectralSlowDeterminant (ell : ℕ) (b Z : ℝ) (z : ℂ) : ℂ :=
  matchingColumnDeterminant
    (slowBoundaryColumn (spectralQ ell 1 b z) (ell + 6) (Complex.I * Z))
    (slowBoundaryColumn (spectralQ ell (-1) b z) (ell + 6) (-Complex.I * Z))

noncomputable def spectralTailNormalization (ell : ℕ) (h b Z : ℝ) (z : ℂ) : ℂ :=
  (normalizedMatchingC (spectralQ ell h b z) (ell + 6) ((h : ℂ) * Complex.I * Z) 8)⁻¹

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularFieldBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A uniform Lipschitz bound for the actual rescaled circular field on bounded profiles. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularBoundedField_norm (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (M : ℝ) (q : ℂ) (hq : ‖q‖ ≤ M) (z : E₄) :
    ‖circularBoundedField νp νm η m q z‖ ≤ circularFieldBound νp νm η m M*‖z‖ := by
  have hpow := pow_le_pow_left₀ (norm_nonneg q) hq (2*m)
  have hP : ‖spectralDiagonalCoefficient m q‖+‖spectralCrossCoefficient m q‖ ≤
      (2*(m : ℝ)+1)*M^(2*m) := by
    rw [spectralDiagonalCoefficient_norm,spectralCrossCoefficient_norm m hm]
    have hh := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2*(m : ℝ)+1 by positivity)
    nlinarith
  have hp := circularRow_bound (-(2*νp+10)) (-(νp*(νp+10)-η))
    (spectralDiagonalCoefficient m q) (spectralCrossCoefficient m q) z.1 z.2
  have hm' := circularRow_bound (-(2*νm+10)) (-(νm*(νm+10)-η))
    (star (spectralDiagonalCoefficient m q)) (star (spectralCrossCoefficient m q)) z.2 z.1
  simp only [norm_neg,norm_star] at hp hm'
  rw [max_comm ‖z.2‖ ‖z.1‖] at hm'
  change max ‖(z.1.2,-(2*νp+10)*z.1.2-(νp*(νp+10)-η)*z.1.1+
      spectralDiagonalCoefficient m q*z.1.1+spectralCrossCoefficient m q*z.2.1)‖
    ‖(z.2.2,-(2*νm+10)*z.2.2-(νm*(νm+10)-η)*z.2.1+
      star (spectralDiagonalCoefficient m q)*z.2.1+star (spectralCrossCoefficient m q)*z.1.1)‖ ≤ _
  apply max_le
  · apply (show _ ≤ (1+‖2*νp+10‖+‖νp*(νp+10)-η‖+
        ‖spectralDiagonalCoefficient m q‖+‖spectralCrossCoefficient m q‖)*‖z‖ by
      simpa only [Prod.norm_def,neg_mul,sub_eq_add_neg] using hp).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
    unfold circularFieldBound
    linarith [norm_nonneg (2*νm+10),norm_nonneg (νm*(νm+10)-η)]
  · apply (show _ ≤ (1+‖2*νm+10‖+‖νm*(νm+10)-η‖+
        ‖spectralDiagonalCoefficient m q‖+‖spectralCrossCoefficient m q‖)*‖z‖ by
      simpa only [Prod.norm_def,neg_mul,sub_eq_add_neg] using hm').trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
    unfold circularFieldBound
    linarith [norm_nonneg (2*νp+10),norm_nonneg (νp*(νp+10)-η)]

theorem circularBoundedField_difference (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (M : ℝ) (q : ℂ) (hq : ‖q‖ ≤ M) (z w : E₄) :
    ‖circularBoundedField νp νm η m q z-circularBoundedField νp νm η m q w‖ ≤
      circularFieldBound νp νm η m M*‖z-w‖ := by
  rw [← circularBoundedField_sub]
  exact circularBoundedField_norm νp νm η m hm M q hq (z-w)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Polynomial approximate solutions of the full two-channel spectral equation. -/

open Polynomial Filter
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def circularPolynomialResidualJet (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (U : ℂ[X] × ℂ[X]) (t : ℝ) : E₄ :=
  ((0,radialExteriorPolynomialFunction (spectralPolynomialResidualPair νp νm η m P U).1 t),
   (0,radialExteriorPolynomialFunction (spectralPolynomialResidualPair νp νm η m P U).2 t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialCorrection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Adding a decaying correction to a polynomial spectral column. -/

open Polynomial
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularLeadingField_add (t : ℝ) (z w : E₄) :
    circularLeadingField t (z+w)=circularLeadingField t z+circularLeadingField t w := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [circularLeadingField,mul_add]

theorem circularBoundedField_add (νp νm η : ℂ) (m : ℕ) (q : ℂ) (z w : E₄) :
    circularBoundedField νp νm η m q (z+w)=
      circularBoundedField νp νm η m q z+circularBoundedField νp νm η m q w := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularBoundedField,Prod.fst_add,Prod.snd_add]
  all_goals ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing H solution in every angular mode of the free spectral equation. -/

namespace DefocusingNLS

noncomputable def spectralFreeSlowJet (q : ℂ) (M : ℕ) (t : ℝ) : ℂ × ℂ :=
  (normalizedSlowSolution q M (radialFreeSlowArgument t),
   2*radialFreeSlowArgument t*normalizedSlowFirst q M (radialFreeSlowArgument t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual free outgoing correction equals the explicit angular H column. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralFreeFirstColumn (ell : ℕ) (q : ℂ) (t : ℝ) : E₄ :=
  (spectralFreeSlowJet q (ell+6) t,0)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSecondColumn
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The opposite circular H solution and its actual outgoing remainder. -/

open Polynomial
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralFreeSecondColumn (ell : ℕ) (q : ℂ) (t : ℝ) : E₄ :=
  (0,star (spectralFreeSlowJet (star q) (ell+6) t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreePhysicalBasis
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The certified H columns solve exactly the physical free system. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralFreePositivePhysical (ell : ℕ) (b : ℝ) (ζ : ℂ) (r : ℝ) : E₄ :=
  (spectralPhysicalJet ((ell : ℂ)-2*spectralQ ell 1 b ζ)
    (spectralFreeSlowJet (spectralQ ell 1 b ζ) (ell+6)) r,0)

noncomputable def spectralFreeNegativePhysical (ell : ℕ) (b : ℝ) (ζ : ℂ) (r : ℝ) : E₄ :=
  (0,star (spectralPhysicalJet ((ell : ℂ)-2*star (spectralQ ell (-1) b ζ))
    (spectralFreeSlowJet (star (spectralQ ell (-1) b ζ)) (ell+6)) r))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialTailData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded extensions of the approximate column and its normalized residual. -/

open scoped BoundedContinuousFunction
open Polynomial
namespace DefocusingNLS

noncomputable def boundedCircularPolynomialComponent (P : ℂ[X]) : ℝ →ᵇ ℂ × ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (boundedRadialPolynomial P t,boundedRadialPolynomial (radialPolynomialEuler P) t))
    ((boundedRadialPolynomial P).continuous.prodMk
      (boundedRadialPolynomial (radialPolynomialEuler P)).continuous)
    (max ‖boundedRadialPolynomial P‖ ‖boundedRadialPolynomial (radialPolynomialEuler P)‖)
    (fun t => max_le_max ((boundedRadialPolynomial P).norm_coe_le_norm t)
      ((boundedRadialPolynomial (radialPolynomialEuler P)).norm_coe_le_norm t))

noncomputable def boundedCircularPolynomialJet (U : ℂ[X] × ℂ[X]) : CircularTailSpace :=
  (boundedCircularPolynomialComponent U.1,boundedCircularPolynomialComponent U.2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralColumnRank
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized outgoing columns remain independent at each matching point. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularLeadingField_smul (t : ℝ) (a : ℂ) (z : E₄) :
    circularLeadingField t (a • z)=a • circularLeadingField t z := by
  apply Prod.ext <;> apply Prod.ext <;> simp [circularLeadingField,smul_eq_mul,mul_left_comm]

theorem circularBoundedField_smul (νp νm η : ℂ) (m : ℕ) (q a : ℂ) (z : E₄) :
    circularBoundedField νp νm η m q (a • z)=a • circularBoundedField νp νm η m q z := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularBoundedField,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  all_goals ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailLinear
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward circular integral is a bounded complex-linear operator. -/

open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularTail_add (κ : ℝ) (hκ : 0 < κ) (g h : CircularTailSpace) :
    circularTail κ hκ (g+h)=circularTail κ hκ g+circularTail κ hκ h := by
  apply Prod.ext
  · exact boundedRadialExteriorTail_add κ hκ g.1 h.1
  · change star (boundedRadialExteriorTail κ hκ (star (g.2+h.2)))=_
    rw [star_add,boundedRadialExteriorTail_add,star_add]
    rfl

theorem circularTail_smul (κ : ℝ) (hκ : 0 < κ) (a : ℂ) (g : CircularTailSpace) :
    circularTail κ hκ (a • g)=a • circularTail κ hκ g := by
  apply Prod.ext
  · exact boundedRadialExteriorTail_smul κ hκ a g.1
  · change star (boundedRadialExteriorTail κ hκ (star (a • g.2)))=_
    rw [star_smul,boundedRadialExteriorTail_smul,star_smul,star_star]
    rfl

noncomputable def circularTailCLM (κ : ℝ) (hκ : 0 < κ) :
    CircularTailSpace →L[ℂ] CircularTailSpace :=
  LinearMap.mkContinuous
    { toFun := circularTail κ hκ
      map_add' := circularTail_add κ hκ
      map_smul' := fun a g => circularTail_smul κ hκ a g }
    (1/κ) (fun g => by
      change ‖circularTail κ hκ g‖ ≤ (1/κ)*‖g‖
      rw [one_div_mul_eq_div]
      exact circularTail_norm κ hκ g)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoefficientForcing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded coefficient functions for the normalized actual-profile error. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def circularCoefficientForcing (A B f g : ℝ →ᵇ ℂ) : CircularTailSpace :=
  (boundedZeroFirst (A*f+B*g),boundedZeroFirst (star A*g+star B*f))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNormalizedResidual
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A canonical, holomorphic choice of the normalized finite spectral residual. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def spectralNormalizedResidual (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) : CircularTailSpace :=
  let R := spectralPolynomialResidualPair νp νm η m P
    (spectralOutgoingPolynomial νp νm η m P c j)
  (boundedRadialResidual (spectralDropPolynomial R.1 j),
   boundedRadialResidual (spectralDropPolynomial R.2 j))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAnalyticTailData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The entire bounded forcing family for the actual-profile slow-column construction. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def spectralAnalyticTailData (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (A B : ℝ →ᵇ ℂ) (lam : ℂ) : CircularTailSpace :=
  let U := spectralOutgoingPolynomial (νp-2*lam) (νm-2*lam) η m P c j
  circularCoefficientForcing A B (boundedRadialPolynomial U.1) (boundedRadialPolynomial U.2)+
    spectralNormalizedResidual (νp-2*lam) (νm-2*lam) η m P c j

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHolomorphicOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing columns are locally holomorphic on every contracting parameter region. -/

open Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def circularTailEvaluationCLM (t : ℝ) : CircularTailSpace →L[ℂ] E₄ :=
  ((BoundedContinuousFunction.evalCLM ℂ t).comp
      (ContinuousLinearMap.fst ℂ (ℝ →ᵇ ℂ × ℂ) (ℝ →ᵇ ℂ × ℂ))).prod
    ((BoundedContinuousFunction.evalCLM ℂ t).comp
      (ContinuousLinearMap.snd ℂ (ℝ →ᵇ ℂ × ℂ) (ℝ →ᵇ ℂ × ℂ)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPointFieldParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pointwise parameter derivative of the normalized spectral equation. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def circularPointFieldCLM (νp νm η : ℂ) (m : ℕ) (q : ℂ) : E₄ →L[ℂ] E₄ :=
  LinearMap.toContinuousLinearMap
    { toFun := circularBoundedField νp νm η m q
      map_add' := circularBoundedField_add νp νm η m q
      map_smul' := fun a v => circularBoundedField_smul νp νm η m q a v }

noncomputable def circularPointLeadingCLM (t : ℝ) : E₄ →L[ℂ] E₄ :=
  LinearMap.toContinuousLinearMap
    { toFun := circularLeadingField t
      map_add' := circularLeadingField_add t
      map_smul' := fun a v => circularLeadingField_smul t a v }

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFieldParameterLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Operator-norm convergence of the bounded spectral field when the
nonlinear coefficient pair vanishes and the two exponents converge. -/

open Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable local instance circularOperatorNormed :
    NormedAddCommGroup (CircularTailSpace →L[ℂ] CircularTailSpace) := by
  letI : NormedAddCommGroup CircularTailSpace := inferInstance
  letI : NormedSpace ℂ CircularTailSpace := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNormalizedResidualLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the exactly normalized residuals of the outgoing
columns. This controls all high nonlinear polynomial coefficients together. -/

open Filter Topology Set Polynomial
namespace DefocusingNLS

noncomputable def spectralLinearResidual (h ν η : ℂ) (U : ℂ[X]) : ℂ[X] :=
  spectralPolynomialResidual h ν η 0 0 U 0

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralResidualTailLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized residuals extend to a convergent family in the exact
bounded tail space used by the coupled correction inverse. -/

open Filter Topology Set Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def spectralBoundedResidualAfter (T : ℝ) (R : ℂ[X] × ℂ[X]) : CircularTailSpace :=
  (boundedRadialResidualAfter T R.1,boundedRadialResidualAfter T R.2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeBoundaryMultiplicity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Passing from the H matching determinant to the physical core boundary
preserves analytic vanishing order. The normalization factor is entire and
nonzero, including at the symmetry roots. -/

open Filter Topology
namespace DefocusingNLS

noncomputable def spectralFreeCoreDeterminant (ell : ℕ) (b r : ℝ) (z : ℂ) : ℂ :=
  matchingColumnDeterminant
    (spectralFreeCoreBoundary ell r (spectralFreePositivePhysical ell b z r))
    (spectralFreeCoreBoundary ell r (spectralFreeNegativePhysical ell b z r))

noncomputable def spectralFreeCoreFactor (ell : ℕ) (b r : ℝ) (z : ℂ) : ℂ :=
  let x := radialFreeSlowArgument (Real.log r)
  let qp := spectralQ ell 1 b z
  let qm := spectralQ ell (-1) b z
  (-2*x*(Complex.exp (((ell : ℂ)-2*qp)*(Real.log r : ℂ))*
    Complex.exp (Complex.log x*qp))*
    (Complex.exp (((ell : ℂ)-2*qm)*(Real.log r : ℂ))*
      Complex.exp (star (Complex.log x)*qm))/(r : ℂ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialModeTrace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # One nonzero scalar trace separates a radial mode line -/

namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialModeTrace {a b : ℝ} {m N : ℕ} {Q : ℝ → ℂ} {η lam : ℂ}
    (u : RadialSpectralMode a b m N Q η lam) (first : Bool) (r : ℝ) : ℂ :=
  if first then u.first r else u.second r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralConjugation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Conjugating and swapping the physical components reflects a radial mode
across the real spectral axis and preserves all regular outgoing conditions. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem harmonicRadialEigenpair_conjugate (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ)
    (eta : ℝ) (lam : ℂ) (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g) :
    IsHarmonicRadialEigenpair a b m Q (eta : ℂ) (star lam)
      (fun r => star (g r)) (fun r => star (f r)) := by
  intro r hr
  obtain ⟨h1,h2⟩ := he r hr
  have h1s := congrArg star h1
  have h2s := congrArg star h2
  have hI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  have hrstar (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  simp only [star_add,star_sub,star_mul,star_neg,star_div₀,star_pow,star_natCast,
    star_star,hI,hrstar,neg_neg] at h1s h2s
  simp only [deriv.star',deriv.star,star_mul,star_pow,star_natCast,star_star]
  constructor
  · convert h2s using 1 <;> first | (with_reducible_and_instances rfl) | ring
  · convert h1s using 1 <;> first | (with_reducible_and_instances rfl) | ring

noncomputable def RadialSpectralMode.conjugate {a b : ℝ} {m N : ℕ} {Q : ℝ → ℂ}
    {eta : ℝ} {lam : ℂ} (u : RadialSpectralMode a b m N Q (eta : ℂ) lam) :
    RadialSpectralMode a b m N Q (eta : ℂ) (star lam) where
  first := fun r => star (u.second r)
  second := fun r => star (u.first r)
  first_c2 := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp u.second_c2
  second_c2 := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp u.first_c2
  equation := harmonicRadialEigenpair_conjugate a b m Q u.first u.second eta lam u.equation
  first_smooth := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn u.second_smooth
  second_smooth := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn u.first_smooth
  first_top := by simpa only [spectral_iteratedDeriv_star,norm_star] using u.second_top
  second_top := by simpa only [spectral_iteratedDeriv_star,norm_star] using u.first_top
  bounded := by
    obtain ⟨M,hM,hb⟩ := u.bounded
    refine ⟨M,hM,fun r => ?_⟩
    simpa only [Prod.norm_def,norm_star,max_comm] using hb r
  nonzero := by
    obtain ⟨r,hr,hn⟩ := u.nonzero
    exact ⟨r,hr,hn.elim (fun h => Or.inr (star_ne_zero.mpr h)) (fun h => Or.inl (star_ne_zero.mpr h))⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellMatchedCoupling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The small coefficient in the shell Green argument is supplied by the
actual matched profile, uniformly in both spectral and angular parameters. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

noncomputable def spectralShellPlusForcing (m : ℕ) (Q : ℂ) (r : ℝ)
    (u : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ :=
  spectralDiagonalCoefficient m Q*u.1.1+
    spectralCrossCoefficient m Q*(homogeneousSpectralLocalizationFactor 1 r/
      homogeneousSpectralLocalizationFactor (-1) r)*u.2.1

noncomputable def spectralShellMinusForcing (m : ℕ) (Q : ℂ) (r : ℝ)
    (u : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ :=
  star (spectralDiagonalCoefficient m Q)*u.2.1+
    star (spectralCrossCoefficient m Q)*(homogeneousSpectralLocalizationFactor (-1) r/
      homogeneousSpectralLocalizationFactor 1 r)*u.1.1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralModeScaling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Constant nonzero scaling preserves every classical and outgoing condition
of an actual radial mode and scales its fixed-ball energy quadratically. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def RadialSpectralMode.scale {a b : ℝ} {m N : ℕ} {Q : ℝ → ℂ} {eta lam : ℂ}
    (u : RadialSpectralMode a b m N Q eta lam) (c : ℂ) (hc : c ≠ 0) :
    RadialSpectralMode a b m N Q eta lam where
  first := fun r => c*u.first r
  second := fun r => c*u.second r
  first_c2 := contDiff_const.mul u.first_c2
  second_c2 := contDiff_const.mul u.second_c2
  equation := by
    intro r hr
    obtain ⟨h1,h2⟩ := u.equation r hr
    dsimp only
    simp only [deriv_const_mul_field',deriv_const_mul_field]
    constructor
    · linear_combination c*h1
    · linear_combination c*h2
  first_smooth := contDiffOn_const.mul u.first_smooth
  second_smooth := contDiffOn_const.mul u.second_smooth
  first_top := by
    have hi := u.first_top.const_mul (‖c‖^2)
    apply MeasureTheory.Integrable.congr hi
    filter_upwards [] with r
    simp only [iteratedDeriv_const_mul_field,norm_mul,mul_pow]
    ring
  second_top := by
    have hi := u.second_top.const_mul (‖c‖^2)
    apply MeasureTheory.Integrable.congr hi
    filter_upwards [] with r
    simp only [iteratedDeriv_const_mul_field,norm_mul,mul_pow]
    ring
  bounded := by
    obtain ⟨M,hM,hb⟩ := u.bounded
    refine ⟨‖c‖*M,mul_nonneg (norm_nonneg _) hM,fun r => ?_⟩
    change ‖c • (u.first r,u.second r)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb r) (norm_nonneg c)
  nonzero := by
    obtain ⟨r,hr,hn⟩ := u.nonzero
    refine ⟨r,hr,?_⟩
    rcases hn with hn | hn
    · exact Or.inl (mul_ne_zero hc hn)
    · exact Or.inr (mul_ne_zero hc hn)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSymmetryConjugate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! For real spectral and angular parameters, conjugating the first circular
equation gives the second one for a real symmetry generator. -/

namespace DefocusingNLS

theorem harmonicRadialEigenpair_of_real_first (a b : ℝ) (m : ℕ) (Q f : ℝ → ℂ)
    (eta lam : ℝ)
    (hf : ∀ r : ℝ, 0 < r → (lam : ℂ)*f r =
      Complex.I*(deriv (deriv f) r+(11/r : ℝ)*deriv f r-(eta : ℂ)/(r^2 : ℝ)*f r)-
      (r/2 : ℝ)*deriv f r+(-(a : ℂ)+Complex.I*(b : ℂ))*f r-Complex.I*
      ((((m+1 : ℕ) : ℂ)*Q r^m*star (Q r)^m)*f r+
        ((m : ℂ)*Q r^(m+1)*star (Q r)^(m-1))*star (f r))) :
    IsHarmonicRadialEigenpair a b m Q (eta : ℂ) (lam : ℂ) f (fun r => star (f r)) := by
  intro r hr
  refine ⟨hf r hr,?_⟩
  have hc := congrArg star (hf r hr)
  simp only [star_sub,star_add,star_mul,star_div₀,star_neg,Complex.star_def,
    Complex.conj_I,Complex.conj_ofReal] at hc
  simp only [starRingEnd_apply] at hc
  simp only [deriv.star']
  simp only [star_mul,star_star] at hc ⊢
  linear_combination hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSymmetryPhase
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The phase symmetry is an actual solution of the two circular mode
equations for the constructed profile. -/

namespace DefocusingNLS
open ProfileCertificate

theorem oddPower_circular_phase (m : ℕ) (q : ℂ) :
    (((m+1 : ℕ) : ℂ)*q^m*star q^m)*(Complex.I*q)+
      ((m : ℂ)*q^(m+1)*star q^(m-1))*(-Complex.I*star q) =
      Complex.I*oddPowerNonlinearity m q := by
  cases m with
  | zero => simp [oddPowerNonlinearity]
  | succ m =>
    simp only [Nat.add_sub_cancel,oddPowerNonlinearity,
      Nat.cast_add,Nat.cast_one,pow_succ]
    ring

theorem harmonicRadialEigenpair_phase (a b : ℝ) (m : ℕ) (Q : ℝ → ℂ)
    (hQ : ∀ r, 0 < r →
      Complex.I*(deriv (deriv Q) r+(11/r : ℝ)*deriv Q r)-
        (r/2 : ℝ)*deriv Q r+(-(a : ℂ)+Complex.I*(b : ℂ))*Q r-
        Complex.I*oddPowerNonlinearity m (Q r)=0) :
    IsHarmonicRadialEigenpair a b m Q 0 0
      (fun r => Complex.I*Q r) (fun r => -Complex.I*star (Q r)) := by
  intro r hr
  have hs := hQ r hr
  have hn := oddPower_circular_phase m (Q r)
  have hsc := congrArg star hs
  simp only [star_add,star_sub,star_mul,star_neg,star_zero,
    Complex.star_def,Complex.conj_I,Complex.conj_ofReal] at hsc
  simp only [starRingEnd_apply] at hsc
  constructor
  · simp only [deriv_const_mul_field',zero_mul,zero_div,sub_zero]
    rw [hn]
    linear_combination (norm := ring_nf) -Complex.I*hs
  · simp only [deriv_const_mul_field',deriv.star',zero_mul,zero_div,sub_zero]
    have he : star (((m+1 : ℕ) : ℂ)*Q r^m*star (Q r)^m)*(-Complex.I*star (Q r))+
        star ((m : ℂ)*Q r^(m+1)*star (Q r)^(m-1))*(Complex.I*Q r) =
        -Complex.I*star (oddPowerNonlinearity m (Q r)) := by
      have hnc := congrArg star hn
      simp only [star_add,star_mul,star_neg,star_star,
        show star Complex.I = -Complex.I from Complex.conj_I,neg_neg] at hnc
      simp only [star_mul]
      linear_combination hnc
    rw [he]
    linear_combination (norm := ring_nf) Complex.I*hsc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTimeCalculus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Radial differentiation and the odd-power cancellation in the time mode. -/

open scoped ContDiff
namespace DefocusingNLS

theorem oddPower_time_cancellation (a b : ℝ) (m : ℕ) (h : 2*(m : ℝ)*a=1)
    (q : ℂ) :
    oddPowerDerivative m q (((a : ℂ)-Complex.I*(b : ℂ))*q)=
      ((a : ℂ)-Complex.I*(b : ℂ))*oddPowerNonlinearity m q+
        oddPowerNonlinearity m q := by
  have hp := oddPowerDerivative_gauge_real m q a (-b)
  have hc : (a : ℂ)+Complex.I*((-b : ℝ) : ℂ)=(a : ℂ)-Complex.I*(b : ℂ) := by
    push_cast
    ring
  rw [hc] at hp
  have hs : 2*(m : ℝ)*‖q‖^(2*m)*a=‖q‖^(2*m) := by
    calc
      _ = (2*(m : ℝ)*a)*‖q‖^(2*m) := by ring
      _ = _ := by rw [h,one_mul]
  rw [hs,← oddPowerNonlinearity_eq] at hp
  have he : ((a : ℂ)-Complex.I*(b : ℂ))*q=q*((a : ℂ)-Complex.I*(b : ℂ)) := mul_comm _ _
  rw [he]
  linear_combination hp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralParameterSmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smoothness of the actual inhomogeneous circular parameter equation. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralCoupledParameterField (ν νp νm eta : ℂ) (m : ℕ)
    (t : ℝ) (w : (ℂ × ℂ) × (E₄ × E₄)) : (ℂ × ℂ) × (E₄ × E₄) :=
  (radialExteriorODEField ν m t w.1,
    (circularLeadingField t w.2.1+circularBoundedField νp νm eta m w.1.1 w.2.1,
     circularLeadingField t w.2.2+circularBoundedField νp νm eta m w.1.1 w.2.2+
       circularPointSlopeCLM νp νm 0 w.2.1))

end DefocusingNLS

end OAI
end


