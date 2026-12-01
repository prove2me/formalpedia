-- Prove2me | Definitions.hex_8f.hex_d0.Def_OAIQ533NLSB002
-- name    : OAIQ533NLSB002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T06:30:41.875746+00:00
-- url     : https://prove2.me/theorems/8fd0708d-af18-5b0c-b41a-833dce557a04
-- title:
--   Definitions bundle OAIQ533NLSB002 of the split of OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 767 declarations of OpenAI's Lean: 438 definitions, 3 inductive types or structures, 9 instances and 317 theorems. The definitions and types are `OAI.DefocusingNLS.RectangleRouche`, `OAI.DefocusingNLS.SeparatorArithmetic.addCoefficients`, `OAI.DefocusingNLS.SeparatorArithmetic.coefficientLower`, `OAI.DefocusingNLS.SeparatorArithmetic.coefficientUpper`, `OAI.DefocusingNLS.SeparatorArithmetic.diskCenters`, `OAI.DefocusingNLS.SeparatorArithmetic.diskRadius`, `OAI.DefocusingNLS.SeparatorArithmetic.diskScale`, `OAI.DefocusingNLS.SeparatorArithmetic.evaluatePair`, `OAI.DefocusingNLS.SeparatorArithmetic.imaginaryPart`, `OAI.DefocusingNLS.SeparatorArithmetic.mulLinear`, `OAI.DefocusingNLS.SeparatorArithmetic.positiveRootCount`, `OAI.DefocusingNLS.SeparatorArithmetic.scale`, `OAI.DefocusingNLS.SeparatorArithmetic.scaleCoefficients`, `OAI.DefocusingNLS.SeparatorArithmetic.toPolynomial`, `OAI.DefocusingNLS.SeparatorArithmetic.zeroTailQ`, `OAI.DefocusingNLS.SeparatorArithmetic.zeroTailS`, `OAI.DefocusingNLS.SpectralNoTurnComparison`, `OAI.DefocusingNLS.SpectralParameterExpr`, `OAI.DefocusingNLS.SpectralParameterExpr.differentiate`, `OAI.DefocusingNLS.SpectralParameterExpr.eval`, `OAI.DefocusingNLS.SpectralParameterExpr.pow`, `OAI.DefocusingNLS.SpectralRemoteIndex`, `OAI.DefocusingNLS.SpectralRemoteOperator`, `OAI.DefocusingNLS.SpectralRemoteSpace`, `OAI.DefocusingNLS.SpectralRemoteSuperOperator`, `OAI.DefocusingNLS.SpectralScalarBoundarySystem`, `OAI.DefocusingNLS.SpectralScalarBoundarySystem.extension`, `OAI.DefocusingNLS.SpectralScalarBoundarySystem.withBound`, `OAI.DefocusingNLS.SpectralTurningComparison`, `OAI.DefocusingNLS.SpectralTurningFamilyData`, `OAI.DefocusingNLS.ZeroTailParameters`, `OAI.DefocusingNLS.boundaryForwardProduct`, `OAI.DefocusingNLS.boundaryForwardStep`, `OAI.DefocusingNLS.boundaryLeadingMatrix`, `OAI.DefocusingNLS.boundaryLinear`, `OAI.DefocusingNLS.boundedRadialExteriorSource`, `OAI.DefocusingNLS.boundedRadialExteriorTail`, `OAI.DefocusingNLS.boundedRadialPolynomial`, `OAI.DefocusingNLS.boundedRadialPolynomialAfter`, `OAI.DefocusingNLS.boundedRadialResidual` and 401 more.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `DefocusingNLS_Certificates_BoundaryPolynomial`, `DefocusingNLS_Certificates_BoundaryPolynomialDegree`, `DefocusingNLS_Certificates_BoundaryPolynomialParity`, `DefocusingNLS_Certificates_FreeLowAngularSpectrum`, `DefocusingNLS_Certificates_FreeOutgoingSpectrum`, `DefocusingNLS_Certificates_FreeRadialEquation`, `DefocusingNLS_Certificates_FreeRadialProfile`, `DefocusingNLS_Certificates_HighAngularArc`, `DefocusingNLS_Certificates_HighAngularCertificate`, `DefocusingNLS_Certificates_HighAngularContour`, `DefocusingNLS_Certificates_HighAngularCorrections`, `DefocusingNLS_Certificates_HighAngularFluxDerivative`, `DefocusingNLS_Certificates_HighAngularGeometry`, `DefocusingNLS_Certificates_HighAngularPathEquation`, `DefocusingNLS_Certificates_HighAngularRay`, `DefocusingNLS_Certificates_HorizontalCompactification`, `DefocusingNLS_Certificates_HorizontalForwardLink`, `DefocusingNLS_Certificates_MatchingHomotopy`, `DefocusingNLS_Certificates_OutgoingHalfPlaneCount`, `DefocusingNLS_Certificates_RectangleBoundaryIntegral`, `DefocusingNLS_Certificates_RectangleBoundaryLinear`, `DefocusingNLS_Certificates_RectangleFiniteFactor`, `DefocusingNLS_Certificates_RectangleRoucheInput`, `DefocusingNLS_Certificates_RectangleZeroDegree`, `DefocusingNLS_Certificates_RootDiskArithmetic`, `DefocusingNLS_Certificates_SeparatorArithmetic`, `DefocusingNLS_Certificates_SeparatorPolynomials`, `DefocusingNLS_Certificates_SimilarityLimit`, `DefocusingNLS_Certificates_ZeroTailParameterContinuity`, `DefocusingNLS_Certificates_ZeroTailRecurrenceLink`, `DefocusingNLS_Linear_ExpandingCompactWeightIntegral`, `DefocusingNLS_Linear_ExpandingCompactWeightLimit`, `DefocusingNLS_Linear_ExpandingFilteredPhysicalEnergy`, `DefocusingNLS_Linear_ExpandingOrderedCommutator`, `DefocusingNLS_Linear_ExpandingPhysicalClock`, `DefocusingNLS_Linear_ExpandingPhysicalFourier`, `DefocusingNLS_Linear_HomogeneousAnnulusBounds`, `DefocusingNLS_Linear_HomogeneousClassicalGenerator`, `DefocusingNLS_Linear_HomogeneousDefectEnergy`, `DefocusingNLS_Linear_HomogeneousDerivativeConjugation`, `DefocusingNLS_Linear_HomogeneousEulerBounds`, `DefocusingNLS_Linear_HomogeneousEulerRecurrence`, `DefocusingNLS_Linear_HomogeneousFiniteRankFactor`, `DefocusingNLS_Linear_HomogeneousFiniteRankResolvent`, `DefocusingNLS_Linear_HomogeneousFreePhysical`, `DefocusingNLS_Linear_HomogeneousFrequencySplit`, `DefocusingNLS_Linear_HomogeneousGaugeAngular`, `DefocusingNLS_Linear_HomogeneousHarmonicSmoothness`, `DefocusingNLS_Linear_HomogeneousHarmonicTestSupport`, `DefocusingNLS_Linear_HomogeneousLocalL2`, `DefocusingNLS_Linear_HomogeneousLocalRadialTesting`, `DefocusingNLS_Linear_HomogeneousLogCoefficients`, `DefocusingNLS_Linear_HomogeneousOutgoingEstimates`, `DefocusingNLS_Linear_HomogeneousOutgoingLogJets`, `DefocusingNLS_Linear_HomogeneousOutgoingMatrix`, `DefocusingNLS_Linear_HomogeneousOutgoingRobin`, `DefocusingNLS_Linear_HomogeneousPhysicalFreeKernel`, `DefocusingNLS_Linear_HomogeneousPhysicalKernelDerivative`, `DefocusingNLS_Linear_HomogeneousPolarTesting`, `DefocusingNLS_Linear_HomogeneousPrincipalPotential`, `DefocusingNLS_Linear_HomogeneousRadialDefect`, `DefocusingNLS_Linear_HomogeneousRadialMeasure`, `DefocusingNLS_Linear_HomogeneousRadialPowerCalculus`, `DefocusingNLS_Linear_HomogeneousRadialSquareTest`, `DefocusingNLS_Linear_HomogeneousResolventCircle`, `DefocusingNLS_Linear_HomogeneousResolventMoments`, `DefocusingNLS_Linear_HomogeneousSpectralGrowthEquation`, `DefocusingNLS_Linear_HomogeneousSpectralLocalizationEquation`, `DefocusingNLS_Linear_HomogeneousSpectralLocalizationGauge`, `DefocusingNLS_Linear_HomogeneousSpectralLocalizationRemote`, `DefocusingNLS_Linear_HomogeneousSpectralLocalizationSubunit`, `DefocusingNLS_Linear_HomogeneousSpectralLocalizationWKB`, `DefocusingNLS_Linear_ObservationDecay`, `DefocusingNLS_Linear_SchwartzCutoffDerivative`, `DefocusingNLS_Linear_SchwartzFrequencyCutoff`, `DefocusingNLS_Linear_SchwartzLocalConvolution`, `DefocusingNLS_Linear_SchwartzNormSquare`, `DefocusingNLS_Linear_SchwartzOuterAnnulusSampling`, `DefocusingNLS_Linear_SchwartzPartialDerivative`, `DefocusingNLS_Linear_SchwartzPeriodizationFunction`, `DefocusingNLS_Linear_SchwartzPeriodizationIntegral`, `DefocusingNLS_Linear_SchwartzPhysicalSampling`, `DefocusingNLS_Linear_SchwartzPoissonSummation`, `DefocusingNLS_Linear_SchwartzSampledNonlinearity`, `DefocusingNLS_Linear_SchwartzScaledCutoff`, `DefocusingNLS_Linear_SpacetimeBallObservation`, `DefocusingNLS_Linear_TorusCircularPotential`, `DefocusingNLS_Linear_TorusCompactWeightIntegral`, `DefocusingNLS_Linear_TorusConjugation`, `DefocusingNLS_Linear_TorusFourierTranslation`, `DefocusingNLS_Linear_TorusL2Coefficient`, `DefocusingNLS_Linear_TorusL2Product`, `DefocusingNLS_Linear_TorusOrderedEnergy`, `DefocusingNLS_Linear_TorusPhysicalL2`, `DefocusingNLS_Linear_TorusPrincipalPotential`, `DefocusingNLS_Nonlinear_CutoffFourierDefect`, `DefocusingNLS_Nonlinear_CutoffStepRemainder`, `DefocusingNLS_Nonlinear_OddPowerNonlinearity`, `DefocusingNLS_Nonlinear_ParameterBoxHomotopy`, `DefocusingNLS_Nonlinear_PhysicalFourierTest`, `DefocusingNLS_Nonlinear_PhysicalQuadraticWeight`, `DefocusingNLS_Nonlinear_StableGraphBackward`, `DefocusingNLS_Nonlinear_StableGraphContraction`, `DefocusingNLS_Nonlinear_StableGraphForward`, `DefocusingNLS_Nonlinear_StableGraphFrameBounds`, `DefocusingNLS_Nonlinear_StableGraphPointSources`, `DefocusingNLS_Nonlinear_StableGraphReconstruction`, `DefocusingNLS_Nonlinear_StableGraphSequence`, `DefocusingNLS_Nonlinear_StableGraphSlabGluing`, `DefocusingNLS_Nonlinear_StableGraphSourceIdentity`, `DefocusingNLS_Nonlinear_StableGraphWeightedSource`, `DefocusingNLS_Nonlinear_UnitTorusCoefficients`, `DefocusingNLS_Profile_CompactifiedSlowContinuity`, `DefocusingNLS_Profile_CompactifiedSlowSmoothness`, `DefocusingNLS_Profile_FreeSlowContinuity`, `DefocusingNLS_Profile_RadialCanonicalJordanResidual`, `DefocusingNLS_Profile_RadialCanonicalParameterCombination`, `DefocusingNLS_Profile_RadialCartesianSymbol`, `DefocusingNLS_Profile_RadialComplexConvergence`, `DefocusingNLS_Profile_RadialComplexFlux`, `DefocusingNLS_Profile_RadialDerivativeInterpolation`, `DefocusingNLS_Profile_RadialDifferentiateIntegral`, `DefocusingNLS_Profile_RadialEulerJet`, `DefocusingNLS_Profile_RadialExpansionDifferentiation`, `DefocusingNLS_Profile_RadialExponentialInterpolation`, `DefocusingNLS_Profile_RadialExteriorBoundedExpansion`, `DefocusingNLS_Profile_RadialExteriorBoundedFamily`, `DefocusingNLS_Profile_RadialExteriorCoefficient`, `DefocusingNLS_Profile_RadialExteriorErrorField`, `DefocusingNLS_Profile_RadialExteriorFieldDifference`, `DefocusingNLS_Profile_RadialExteriorFreeUniqueness`, `DefocusingNLS_Profile_RadialExteriorHIdentification`, `DefocusingNLS_Profile_RadialExteriorLocalFamily`, `DefocusingNLS_Profile_RadialExteriorNonlinearTail`, `DefocusingNLS_Profile_RadialExteriorNonlinearUniqueness`, `DefocusingNLS_Profile_RadialExteriorParameter`, `DefocusingNLS_Profile_RadialExteriorPicard`, `DefocusingNLS_Profile_RadialExteriorPropagator`, `DefocusingNLS_Profile_RadialExteriorSource`, `DefocusingNLS_Profile_RadialExteriorSplice`, `DefocusingNLS_Profile_RadialExteriorTailComparison`, `DefocusingNLS_Profile_RadialExteriorTailData`, `DefocusingNLS_Profile_RadialExteriorTailDerivative`, `DefocusingNLS_Profile_RadialExteriorTailEquation`, `DefocusingNLS_Profile_RadialExteriorTailIntegral`, `DefocusingNLS_Profile_RadialExteriorTailOperator`, `DefocusingNLS_Profile_RadialExteriorTailRepresentation`, `DefocusingNLS_Profile_RadialExteriorUniformTail`, `DefocusingNLS_Profile_RadialFiniteExistence`, `DefocusingNLS_Profile_RadialFiniteIntegral`, `DefocusingNLS_Profile_RadialFinitePicard`, `DefocusingNLS_Profile_RadialFiniteStability`, `DefocusingNLS_Profile_RadialFreeFluxGauge`, `DefocusingNLS_Profile_RadialFreeModulus`, `DefocusingNLS_Profile_RadialFreePochhammer`, `DefocusingNLS_Profile_RadialGaugeLinearization`, `DefocusingNLS_Profile_RadialHardyWeight`, `DefocusingNLS_Profile_RadialInnerCompactness`, `DefocusingNLS_Profile_RadialIntegralUniform`, `DefocusingNLS_Profile_RadialLimitUniqueness`, `DefocusingNLS_Profile_RadialLogNormDerivatives`, `DefocusingNLS_Profile_RadialLogarithmicSymbol`, `DefocusingNLS_Profile_RadialMatchedBoundary`, `DefocusingNLS_Profile_RadialMatchedSymbol`, `DefocusingNLS_Profile_RadialModulusComparison`, `DefocusingNLS_Profile_RadialOddPowerBound`, `DefocusingNLS_Profile_RadialParameterSubsequence`, `DefocusingNLS_Profile_RadialPhaseSpectralMode`, `DefocusingNLS_Profile_RadialPhysicalFactor`, `DefocusingNLS_Profile_RadialPhysicalSlopeAsymptotic`, `DefocusingNLS_Profile_RadialPlateauPotential`, `DefocusingNLS_Profile_RadialPolarBalance`, `DefocusingNLS_Profile_RadialPolarDerivative`, `DefocusingNLS_Profile_RadialPolarJet`, `DefocusingNLS_Profile_RadialPolynomialCircleBound`, `DefocusingNLS_Profile_RadialPolynomialNeighborhood`, `DefocusingNLS_Profile_RadialPolynomialPowerLimit`, `DefocusingNLS_Profile_RadialPolynomialQuotientLimit`, `DefocusingNLS_Profile_RadialPolynomialSubunitLimit`, `DefocusingNLS_Profile_RadialPolynomialUniform`, `DefocusingNLS_Profile_RadialPressureDecay`, `DefocusingNLS_Profile_RadialPressurePrimitive`, `DefocusingNLS_Profile_RadialRectangleIntegral`, `DefocusingNLS_Profile_RadialRiccatiSign`, `DefocusingNLS_Profile_RadialScalarDerivativeBounds`, `DefocusingNLS_Profile_RadialSequenceExtension`, `DefocusingNLS_Profile_RadialSpectralConjugation`, `DefocusingNLS_Profile_RadialSquareRegularity`, `DefocusingNLS_Profile_RadialTailCalculus`, `DefocusingNLS_Profile_RadialTailDecrease`, `DefocusingNLS_Profile_RadialTerminalUniqueness`, `DefocusingNLS_Profile_RadialTimeCalculus`, `DefocusingNLS_Profile_RadialTimeSpectralMode`, `DefocusingNLS_Profile_RadialTranslationSpectralMode`, `DefocusingNLS_Profile_RadialWeightedFlux`, `DefocusingNLS_Profile_SlowAllOrdersAsymptotic`, `DefocusingNLS_Profile_SlowAsymptoticCoefficients`, `DefocusingNLS_Profile_SlowGauge`, `DefocusingNLS_Profile_SlowParameterDomination`, `DefocusingNLS_Profile_SlowUniformGrowth`, `DefocusingNLS_Spectrum_SpectralAiryRiccati`, `DefocusingNLS_Spectrum_SpectralBoundaryBound`, `DefocusingNLS_Spectrum_SpectralCanonicalParameterPower`, `DefocusingNLS_Spectrum_SpectralChainFluxSystem`, `DefocusingNLS_Spectrum_SpectralCircularField`, `DefocusingNLS_Spectrum_SpectralCircularFieldBound`, `DefocusingNLS_Spectrum_SpectralCircularUniqueness`, `DefocusingNLS_Spectrum_SpectralCoefficientContinuity`, `DefocusingNLS_Spectrum_SpectralCoefficientForcing`, `DefocusingNLS_Spectrum_SpectralCoerciveRestriction`, `DefocusingNLS_Spectrum_SpectralCompactRadialTest`, `DefocusingNLS_Spectrum_SpectralCompactWeak`, `DefocusingNLS_Spectrum_SpectralCoreBoundaryLinear`, `DefocusingNLS_Spectrum_SpectralCountingBoundary`, `DefocusingNLS_Spectrum_SpectralCoupledBoundarySystem`, `DefocusingNLS_Spectrum_SpectralCouplingEstimate`, `DefocusingNLS_Spectrum_SpectralCutoffProfile`, `DefocusingNLS_Spectrum_SpectralCutoffWeights`, `DefocusingNLS_Spectrum_SpectralDilationPairing`, `DefocusingNLS_Spectrum_SpectralDualWeakSubsequence`, `DefocusingNLS_Spectrum_SpectralEulerInvariants`, `DefocusingNLS_Spectrum_SpectralFieldParameterLimit`, `DefocusingNLS_Spectrum_SpectralFluxBoundaryDerivative`, `DefocusingNLS_Spectrum_SpectralFluxCircular`, `DefocusingNLS_Spectrum_SpectralFluxRobin`, `DefocusingNLS_Spectrum_SpectralFluxSystem`, `DefocusingNLS_Spectrum_SpectralForcedMomentum`, `DefocusingNLS_Spectrum_SpectralFrameBranch`, `DefocusingNLS_Spectrum_SpectralFreeChainDifference`, `DefocusingNLS_Spectrum_SpectralFreeCoreBoundary`, `DefocusingNLS_Spectrum_SpectralFreeODEUniqueness`, `DefocusingNLS_Spectrum_SpectralFreeSlowPolynomial`, `DefocusingNLS_Spectrum_SpectralGaugeClassicalFlux`, `DefocusingNLS_Spectrum_SpectralGaugeCoordinateEnergy`, `DefocusingNLS_Spectrum_SpectralGaugeRobin`, `DefocusingNLS_Spectrum_SpectralGaugeRobinDerivative`, `DefocusingNLS_Spectrum_SpectralGrowingProjection`, `DefocusingNLS_Spectrum_SpectralHilbertWeakSubsequence`, `DefocusingNLS_Spectrum_SpectralL2Dominated`, `DefocusingNLS_Spectrum_SpectralLiouvilleFrequencyJet`, `DefocusingNLS_Spectrum_SpectralLiouvilleResidual`, `DefocusingNLS_Spectrum_SpectralLiouvilleUniformError`, `DefocusingNLS_Spectrum_SpectralLiouvilleWeightedEnergy`, `DefocusingNLS_Spectrum_SpectralLowerOrderDerivative`, `DefocusingNLS_Spectrum_SpectralLowerOrderOperator`, `DefocusingNLS_Spectrum_SpectralNaturalRadius`, `DefocusingNLS_Spectrum_SpectralNoTurnComparison`, `DefocusingNLS_Spectrum_SpectralNoTurnErrorLimit`, `DefocusingNLS_Spectrum_SpectralNoTurnSlopeLimit`, `DefocusingNLS_Spectrum_SpectralNormalizedBoundarySystem`, `DefocusingNLS_Spectrum_SpectralNormalizedResidual`, `DefocusingNLS_Spectrum_SpectralObservedComplexLimit`, `DefocusingNLS_Spectrum_SpectralOperatorNormCriterion`, `DefocusingNLS_Spectrum_SpectralOscillatoryData`, `DefocusingNLS_Spectrum_SpectralOscillatoryEnergy`, `DefocusingNLS_Spectrum_SpectralParameterGrowth`, `DefocusingNLS_Spectrum_SpectralParameterGrowthEquation`, `DefocusingNLS_Spectrum_SpectralParameterShear`, `DefocusingNLS_Spectrum_SpectralPenaltyLimit`, `DefocusingNLS_Spectrum_SpectralPhysicalCoupling`, `DefocusingNLS_Spectrum_SpectralPhysicalFluxIdentity`, `DefocusingNLS_Spectrum_SpectralPhysicalGaugePair`, `DefocusingNLS_Spectrum_SpectralPhysicalJet`, `DefocusingNLS_Spectrum_SpectralPhysicalLiouvillePair`, `DefocusingNLS_Spectrum_SpectralPhysicalShellEnergy`, `DefocusingNLS_Spectrum_SpectralPhysicalSourceCombination`, `DefocusingNLS_Spectrum_SpectralPhysicalTrace`, `DefocusingNLS_Spectrum_SpectralPointFieldParameter`, `DefocusingNLS_Spectrum_SpectralPolynomialParameter`, `DefocusingNLS_Spectrum_SpectralQuotientJet`, `DefocusingNLS_Spectrum_SpectralRadialCoreSpace`, `DefocusingNLS_Spectrum_SpectralRadialGaugeEnergy`, `DefocusingNLS_Spectrum_SpectralRadialLocalEnergy`, `DefocusingNLS_Spectrum_SpectralRadialObservation`, `DefocusingNLS_Spectrum_SpectralRadialPrimitiveIntegral`, `DefocusingNLS_Spectrum_SpectralRadialPrimitiveKernel`, `DefocusingNLS_Spectrum_SpectralRadialTraceIdentity`, `DefocusingNLS_Spectrum_SpectralRegularState`, `DefocusingNLS_Spectrum_SpectralRegularUniqueness`, `DefocusingNLS_Spectrum_SpectralRemoteBlockOperator`, `DefocusingNLS_Spectrum_SpectralRemoteBlocks`, `DefocusingNLS_Spectrum_SpectralRemoteBoundedSymbol`, `DefocusingNLS_Spectrum_SpectralRemoteEigenpair`, `DefocusingNLS_Spectrum_SpectralRemoteEndpoint`, `DefocusingNLS_Spectrum_SpectralRemoteEnergy`, `DefocusingNLS_Spectrum_SpectralRemoteEulerState`, `DefocusingNLS_Spectrum_SpectralRemoteExteriorField`, `DefocusingNLS_Spectrum_SpectralRemoteFiniteReduction`, `DefocusingNLS_Spectrum_SpectralRemoteGapSymbol`, `DefocusingNLS_Spectrum_SpectralRemoteHadamardOperator`, `DefocusingNLS_Spectrum_SpectralRemoteIncomingEstimate`, `DefocusingNLS_Spectrum_SpectralRemoteIncomingRow`, `DefocusingNLS_Spectrum_SpectralRemoteInitialFrame`, `DefocusingNLS_Spectrum_SpectralRemoteIntegratingFactor`, `DefocusingNLS_Spectrum_SpectralRemoteInverseJets`, `DefocusingNLS_Spectrum_SpectralRemoteLeadingSkew`, `DefocusingNLS_Spectrum_SpectralRemoteLeadingSymbol`, `DefocusingNLS_Spectrum_SpectralRemoteMatrixOperator`, `DefocusingNLS_Spectrum_SpectralRemoteNonlinearSymbol`, `DefocusingNLS_Spectrum_SpectralRemotePairRobin`, `DefocusingNLS_Spectrum_SpectralRemotePhysicalFrame`, `DefocusingNLS_Spectrum_SpectralRemotePhysicalOperator`, `DefocusingNLS_Spectrum_SpectralRemotePhysicalReduction`, `DefocusingNLS_Spectrum_SpectralRemoteReductionFrame`, `DefocusingNLS_Spectrum_SpectralRemoteReductionStep`, `DefocusingNLS_Spectrum_SpectralRemoteRootBlocks`, `DefocusingNLS_Spectrum_SpectralRemoteRootReduction`, `DefocusingNLS_Spectrum_SpectralRobinMatrix`, `DefocusingNLS_Spectrum_SpectralRobinPlane`, `DefocusingNLS_Spectrum_SpectralScalarDuhamel`, `DefocusingNLS_Spectrum_SpectralScalarFiniteExistence`, `DefocusingNLS_Spectrum_SpectralScalarFlux`, `DefocusingNLS_Spectrum_SpectralScalarGreen`, `DefocusingNLS_Spectrum_SpectralScalarGreenIntegral`, `DefocusingNLS_Spectrum_SpectralScalarModulus`, `DefocusingNLS_Spectrum_SpectralScalarReflection`, `DefocusingNLS_Spectrum_SpectralScalarTransferKernel`, `DefocusingNLS_Spectrum_SpectralShellNorm`, `DefocusingNLS_Spectrum_SpectralSmoothCutoff`, `DefocusingNLS_Spectrum_SpectralTailLinear`, `DefocusingNLS_Spectrum_SpectralTailPowerBounds`, `DefocusingNLS_Spectrum_SpectralThreeRegionBounds`, `DefocusingNLS_Spectrum_SpectralTurningAiryState`, `DefocusingNLS_Spectrum_SpectralTurningCoefficient`, `DefocusingNLS_Spectrum_SpectralTurningComparison`, `DefocusingNLS_Spectrum_SpectralTurningErrorLimit`, `DefocusingNLS_Spectrum_SpectralTurningFluxCoarse`, `DefocusingNLS_Spectrum_SpectralTurningNegativeErrorLimit`, `DefocusingNLS_Spectrum_SpectralTurningRegularizedWeight`, `DefocusingNLS_Spectrum_SpectralTurningRootConstruction`, `DefocusingNLS_Spectrum_SpectralTurningState`, `DefocusingNLS_Spectrum_SpectralWKBAmplitude`, `DefocusingNLS_Spectrum_SpectralWKBConstruction`, `DefocusingNLS_Spectrum_SpectralWKBFrame`, `DefocusingNLS_Spectrum_SpectralWKBSquareRootJet`, `DefocusingNLS_Spectrum_SpectralWeakSubsequence`, `DefocusingNLS_Spectrum_SpectralWeightedCircularEquation`, `apply_cubical_sperner`, `cubical_sperner`, `cubical_sperner_prep`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ533NLSB004`, `OAIQ533NLSB005` and `OAIQ533NLSB006`; the statements `OAI_DefocusingNLS_spectralMatched_caseII_boundary_energy`, `OAI.DefocusingNLS.spectralRemote_uniform_exponent`, `OAI.DefocusingNLS.spectralTurning_boundary_systems`, `OAI.DefocusingNLS.spectralTurning_outgoing_growing_connection`, `OAI.DefocusingNLS.spectralTurning_outgoing_relative_bounds`, `OAI.DefocusingNLS.spectralTurning_outgoing_uniform_relative_bounds` and `OAI.DefocusingNLS.spectralTurning_uniform_boundary_systems`; the proofs of `OAI.DefocusingNLS.spectralRemote_uniform_exponent`, `OAI.DefocusingNLS.spectralTurning_boundary_systems`, `OAI.DefocusingNLS.spectralTurning_outgoing_growing_connection`, `OAI.DefocusingNLS.spectralTurning_outgoing_relative_bounds`, `OAI.DefocusingNLS.spectralTurning_outgoing_uniform_relative_bounds` and `OAI.DefocusingNLS.spectralTurning_uniform_boundary_systems`.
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
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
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
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.LogDeriv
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
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.SqrtDeriv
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
import Mathlib.Analysis.Meromorphic.FactorizedRational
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
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Polynomial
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

section
-- module Solutions.OAIQ533NLS.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
/-- Mathlib's newer case names for `FreeGroup.induction_on` (`one`, where ours says `C1`). -/
@[elab_as_elim]
theorem freeGroupInductionOn {α : Type*} {C : FreeGroup α → Prop} (z : FreeGroup α) (one : C 1)
    (of : ∀ x, C (FreeGroup.of x)) (inv_of : ∀ x, C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹)
    (mul : ∀ x y, C x → C y → C (x * y)) : C z :=
  FreeGroup.induction_on z one of inv_of mul
/-- The first projection of a probability measure on a product: found by instance search in d13f23b
(total `Measure.map`), here a measurable map. -/
instance isProbabilityMeasure_map_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.fst) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
instance isProbabilityMeasure_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.snd) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
instance isProbabilityMeasure_map_subtype_val {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {μ : MeasureTheory.Measure {a // p a}} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Subtype.val) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
/-- For a measurable equivalence `e`, `IsProbabilityMeasure (μ.map e)` is found by instance search
(Mathlib d13f23b finds it for every map `f`: there `Measure.map` of a non-measurable map is a Dirac
mass, here it is `0`, so only the measurable case can be shimmed). -/
instance isProbabilityMeasure_map_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ]
    (e : α ≃ᵐ β) : MeasureTheory.IsProbabilityMeasure (μ.map e) :=
  MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
/-- `simp` closes `2 ≤ ∞` in `WithTop ℕ∞` (the smoothness order) in Mathlib d13f23b; ours has the
lemma only for `1` and casts (AffineBernstein, `isSymmSndFDerivAt (by simp)`, 2026-10-26). -/
@[simp]
theorem ofNat_le_infty (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ENat.LEInfty.out
section Y
instance closedSubmoduleNormedAddCommGroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedAddCommGroup K :=
  inferInstanceAs (NormedAddCommGroup K.toSubmodule)
instance closedSubmoduleNormedSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedSpace 𝕜 K :=
  inferInstanceAs (NormedSpace 𝕜 K.toSubmodule)
instance closedSubmoduleInner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : InnerProductSpace 𝕜 K :=
  inferInstanceAs (InnerProductSpace 𝕜 K.toSubmodule)
end Y
section OAIVecLookup
variable {α : Type _}
@[simp] theorem vecCons3_one (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
@[simp] theorem vecCons3_two (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
@[simp] theorem vecCons4_one (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
@[simp] theorem vecCons4_two (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
@[simp] theorem vecCons4_three (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
end OAIVecLookup
section OAIVecTail
variable {α : Type _}
@[simp] theorem vecConsTail1_1 (x : α) (f : Fin 1 → α) : (Matrix.vecCons x f : Fin 2 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_1 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_2 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_1 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail3_2 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_3 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_1 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail4_2 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail4_3 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_4 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 4 = f 3 := rfl
end OAIVecTail
@[simp] theorem fin3_mk_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
@[simp] theorem fin3_mk_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
@[simp] theorem fin3_mk_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
@[simp] theorem fin4_mk_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
@[simp] theorem fin4_mk_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
@[simp] theorem fin4_mk_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[simp] theorem fin4_mk_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl
@[simp] theorem fin5_mk_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
@[simp] theorem fin5_mk_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
@[simp] theorem fin5_mk_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
@[simp] theorem fin5_mk_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl
@[simp] theorem fin5_mk_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl
/-- `norm_num` cannot decide equalities of `Fin` literals here (oaiq-091). -/
@[simp] theorem fin3_lit_0_1 : ((0 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_1_0 : ((1 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_1_2 : ((1 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_2_0 : ((2 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_2_1 : ((2 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_1 : ((0 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_2 : ((0 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_0_3 : ((0 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_1_0 : ((1 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_1_2 : ((1 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_1_3 : ((1 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_2_0 : ((2 : Fin 4) = 0) ↔ False := by decide
/-- Mathlib d13f23b's `MeasurableSpace Circle` (Mathlib.MeasureTheory.Group.Circle): the subtype structure. A def,
turned on as a local instance in the modules that use the characters `𝐞`/`fourierChar`/`probChar` (q141). -/
@[reducible] def circleMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype (· ∈ Submonoid.unitSphere ℂ)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowParameterDomination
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

theorem one_le_norm_one_add_real_div (x : ℂ) (hx : 0 ≤ x.re)
    {u : ℝ} (hu : 0 ≤ u) : 1 ≤ ‖1 + (u : ℂ) / x‖ := by
  apply le_trans (b := (1 + (u : ℂ) / x).re) _ (Complex.re_le_norm _)
  simp only [Complex.add_re, Complex.one_re, Complex.div_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, zero_div, add_zero]
  have : 0 ≤ u * x.re / Complex.normSq x :=
    div_nonneg (mul_nonneg hu hx) (Complex.normSq_nonneg x)
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowUniformGrowth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform spatial growth on compact parameter sets -/

open MeasureTheory

namespace DefocusingNLS

noncomputable def slowParameterMajorant (a b M : ℝ) (u : ℝ) : ℝ :=
  Real.exp (-u) * u ^ a + Real.exp (-u) * u ^ b +
    Real.exp (-u) * u ^ (a + (M + 1)) + Real.exp (-u) * u ^ (b + (M + 1))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MatchingHomotopy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Holomorphic matching columns along the straight tail homotopy -/

open Matrix

namespace DefocusingNLS

noncomputable def matchingColumnDeterminant (u v : Fin 2 → ℂ) : ℂ := u 0 * v 1 - u 1 * v 0

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPolynomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial structure of the finite forward matrix

Only the constant coefficient depends on the spectral shift. The leading
matrix is computed for every truncation depth, independently of parameters.
-/

open Polynomial Matrix

namespace DefocusingNLS

noncomputable def boundaryLinear (a : ℂ) : Polynomial ℂ := C a + C Complex.I * X

noncomputable def boundaryForwardStep (M : ℝ) (s a : ℂ) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
  !![boundaryLinear a, C s; -boundaryLinear a, boundaryLinear a - C (M : ℂ) - C s]

noncomputable def boundaryForwardProduct (M : ℝ) (s : ℂ) (a : ℕ → ℂ) :
    ℕ → Matrix (Fin 2) (Fin 2) (Polynomial ℂ)
  | 0 => 1
  | K + 1 => boundaryForwardStep M s (a K) * boundaryForwardProduct M s a K

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPolynomialDegree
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

noncomputable def boundaryLeadingMatrix (K : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I ^ K, 0; -(K : ℂ) * Complex.I ^ K, Complex.I ^ K]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPolynomialParity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Reality and evenness of the coherent boundary determinant -/

open Polynomial

namespace DefocusingNLS

noncomputable def reflectPolynomial (p : Polynomial ℂ) : Polynomial ℂ := p.comp (C (-1) * X)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleRoucheInput
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Rouché's theorem on the spectral counting rectangle

The rectangle specialization of Rouché's theorem is formulated as a proposition.
See L. V. Ahlfors, *Complex Analysis*, third edition, McGraw-Hill, 1979,
Chapter 4, §5.2, p. 153, Corollary following Theorem 18.
The zero count uses analytic vanishing orders, including multiplicity.
-/

open Set

namespace DefocusingNLS

def countingRectangle (V : ℝ) : Set ℂ :=
  {z | -(1 / 32 : ℝ) < z.re ∧ z.re < 8 ∧ -V < z.im ∧ z.im < V}

def closedCountingRectangle (V : ℝ) : Set ℂ :=
  {z | -(1 / 32 : ℝ) ≤ z.re ∧ z.re ≤ 8 ∧ -V ≤ z.im ∧ z.im ≤ V}

def countingRectangleBoundary (V : ℝ) : Set ℂ :=
  closedCountingRectangle V \ countingRectangle V

noncomputable def rectangleZeroCount (V : ℝ) (f : ℂ → ℂ) : ℕ∞ :=
  ∑' z : countingRectangle V, analyticOrderAt f z.1

/-- Ahlfors's Rouché corollary, specialized to the one family of rectangles used
for the spectral count. No spectral conclusion is included in this input. -/
def RectangleRouche : Prop :=
  ∀ (V : ℝ), 0 < V → ∀ (f g : ℂ → ℂ),
    AnalyticOnNhd ℂ f (closedCountingRectangle V) →
    AnalyticOnNhd ℂ g (closedCountingRectangle V) →
    (∀ z ∈ countingRectangleBoundary V, ‖g z - f z‖ < ‖f z‖) →
    rectangleZeroCount V f = rectangleZeroCount V g

theorem isCompact_closedCountingRectangle (V : ℝ) : IsCompact (closedCountingRectangle V) := by
  convert (isCompact_Icc (a := -(1 / 32 : ℝ)) (b := 8)).reProdIm
    (isCompact_Icc (a := -V) (b := V)) using 1
  all_goals try with_reducible_and_instances rfl
  ext z
  simp only [closedCountingRectangle, Complex.mem_reProdIm, mem_ofPred_eq, mem_Icc]
  tauto

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_SeparatorArithmetic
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

def scale : ℤ := 100000000

def addCoefficients : List GaussianInt → List GaussianInt → List GaussianInt
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addCoefficients xs ys

def scaleCoefficients (a : GaussianInt) (xs : List GaussianInt) : List GaussianInt :=
  xs.map (a * ·)

/-- Multiplication by the linear polynomial `a + scale * X`. -/
def mulLinear (a : GaussianInt) (xs : List GaussianInt) : List GaussianInt :=
  addCoefficients (scaleCoefficients a xs)
    (0 :: scaleCoefficients (scale : GaussianInt) xs)

end SeparatorArithmetic
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_SeparatorPolynomials
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial meaning of the integer separator calculation

Interpreting the coefficient lists as polynomials identifies their recurrence
with the backward matrix product and its coefficientwise imaginary part.
-/

open Polynomial

namespace DefocusingNLS.SeparatorArithmetic

/-- Ascending coefficient lists interpreted as polynomials. -/
noncomputable def toPolynomial : List GaussianInt → Polynomial GaussianInt
  | [] => 0
  | a :: as => C a + X * toPolynomial as

/-- Imaginary part as an additive homomorphism, for coefficient sums. -/
def imaginaryPart : GaussianInt →+ ℤ where
  toFun := Zsqrtd.im
  map_zero' := rfl
  map_add' _ _ := rfl

end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RootDiskArithmetic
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

def diskScale : ℤ := 1000000
def diskRadius : ℤ := 100

def diskCenters (ℓ : Fin 4) : Fin 15 → GaussianInt :=
  ![![⟨-8123630, -31766832⟩, ⟨-8123630, 31766832⟩, ⟨-2852297, -508076⟩,
      ⟨-2852297, 508076⟩, ⟨-2433515, -6697195⟩, ⟨-2433515, 6697195⟩,
      ⟨-1820287, -2411053⟩, ⟨-1820287, 2411053⟩, ⟨-1757121, -1089576⟩,
      ⟨-1757121, 1089576⟩, ⟨-612406, -638366⟩, ⟨-612406, 638366⟩,
      ⟨-395408, 0⟩, ⟨31393, 0⟩, ⟨1031280, 0⟩],
    ![⟨-9281712, -32071684⟩, ⟨-9281712, 32071684⟩, ⟨-2664076, -7044582⟩,
      ⟨-2664076, 7044582⟩, ⟨-2482266, 0⟩, ⟨-2468408, 0⟩,
      ⟨-1944315, -2670218⟩, ⟨-1944315, 2670218⟩, ⟨-1773434, -956885⟩,
      ⟨-1773434, 956885⟩, ⟨-1102082, -305188⟩, ⟨-1102082, 305188⟩,
      ⟨-464821, 0⟩, ⟨-115059, 0⟩, ⟨530543, 0⟩],
    ![⟨-10389538, -32400115⟩, ⟨-10389538, 32400115⟩, ⟨-2898298, -7383939⟩,
      ⟨-2898298, 7383939⟩, ⟨-2180223, -559919⟩, ⟨-2180223, 559919⟩,
      ⟨-2114597, -2913593⟩, ⟨-2114597, 2913593⟩, ⟨-1873174, 0⟩,
      ⟨-1636518, -1162120⟩, ⟨-1636518, 1162120⟩, ⟨-1015304, -461931⟩,
      ⟨-1015304, 461931⟩, ⟨-94561, -919837⟩, ⟨-94561, 919837⟩],
    ![⟨-11448031, -32743955⟩, ⟨-11448031, 32743955⟩, ⟨-3144105, -7703209⟩,
      ⟨-3144105, 7703209⟩, ⟨-2548633, 0⟩, ⟨-2332359, -3241382⟩,
      ⟨-2332359, 3241382⟩, ⟨-2107135, -1004078⟩, ⟨-2107135, 1004078⟩,
      ⟨-1171235, -202886⟩, ⟨-1171235, 202886⟩, ⟨-979187, -1251033⟩,
      ⟨-979187, 1251033⟩, ⟨-809256, -2065587⟩, ⟨-809256, 2065587⟩]] ℓ

def coefficientUpper (z : GaussianInt) : ℤ := |z.re| + |z.im|
def coefficientLower (z : GaussianInt) : ℤ := max |z.re| |z.im|

def positiveRootCount : Fin 4 → ℕ := ![2, 1, 0, 0]

end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.cubical_sperner_prep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option backward.isDefEq.respectTransparency false
open OAI

open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

end simplex_child


section cases_ABCD


def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

end cases_ABCD
end

section
-- module Solutions.OAIQ533NLS.cubical_sperner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI


open Classical



section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step
end

section
-- module Solutions.OAIQ533NLS.apply_cubical_sperner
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

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_setOf_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HorizontalCompactification
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The forward recurrence at inverse imaginary frequency zero -/

open Matrix

namespace DefocusingNLS

noncomputable def horizontalDifference (ell n : ℕ) (h σ b Z τ : ℝ) (B C : ℂ) : ℂ :=
  -((τ : ℂ) * ((ell : ℂ) + 5) * B + (h : ℂ) * Complex.I * Z * C) /
    (Complex.I + (τ : ℂ) *
      ((((σ + (ell : ℝ) / 2 + n - ((ell : ℝ) + 5) : ℝ) : ℂ)) -
        (h : ℂ) * Complex.I * b))

noncomputable def horizontalState (ell : ℕ) (h σ b Z τ : ℝ) (B C : ℂ) : ℕ → ℂ × ℂ
  | 0 => (B, C)
  | n + 1 =>
      let bc := horizontalState ell h σ b Z τ B C n
      let B' := bc.1 - horizontalDifference ell n h σ b Z τ bc.1 bc.2
      (B', bc.2 - (τ : ℂ) * B')

noncomputable def horizontalIncrementSum (ell : ℕ) (h σ b Z τ : ℝ)
    (B C : ℂ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, (σ + n - 5 / 2) * Complex.normSq
    (horizontalDifference ell n h σ b Z τ
      (horizontalState ell h σ b Z τ B C n).1
      (horizontalState ell h σ b Z τ B C n).2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HorizontalForwardLink
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The compactified recurrence is the actual forward jet -/

open Matrix

namespace DefocusingNLS

noncomputable def horizontalQ (ell : ℕ) (h σ b v : ℝ) : ℂ :=
  ((σ + (ell : ℝ) / 2 : ℝ) : ℂ) + Complex.I * ((v - h * b : ℝ) : ℂ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCountingBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniform zero-free counting boundary for the true tail homotopy -/

namespace DefocusingNLS

attribute [local irreducible] matchingColumnDeterminant

noncomputable def spectralQ (ell : ℕ) (h b : ℝ) (z : ℂ) : ℂ :=
  z + (ell : ℂ) / 2 - (h : ℂ) * Complex.I * b

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ZeroTailRecurrenceLink
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The integer zero-tail recurrence is the actual backward matching column -/

open Polynomial Matrix

namespace DefocusingNLS.SeparatorArithmetic

noncomputable def zeroTailQ (ell : ℕ) (z : ℂ) : ℂ :=
  spectralQ ell 1 (33477607 / 100000000) (z - 1 / 32)

noncomputable def zeroTailS : ℂ := Complex.I * (270506819 / 100000000)

noncomputable def evaluatePair (xy : List GaussianInt × List GaussianInt) (z : ℂ) :
    Fin 2 → ℂ :=
  ![((toPolynomial xy.1).map GaussianInt.toComplex).eval z,
    ((toPolynomial xy.2).map GaussianInt.toComplex).eval z]

end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_OutgoingHalfPlaneCount
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Numerical outgoing counts in the full counting half-plane -/

open Set

namespace DefocusingNLS

noncomputable def countingHalfPlaneZeroCount (f : ℂ → ℂ) : ℕ∞ :=
  ∑' z : {z : ℂ | -(1 / 32 : ℝ) < z.re}, analyticOrderAt f z.1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ZeroTailParameterContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint parameter continuity of the finite zero-tail determinant

At tail parameter zero the matching column is the second column of the finite
backward matrix product. Its continuity therefore holds for all parameters,
without any integral-kernel continuity or nonvanishing hypothesis.
-/

open Matrix

namespace DefocusingNLS

/-- Coordinates are the real shift, real coupling, and complex spectral value. -/
abbrev ZeroTailParameters := ℝ × ℝ × ℂ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ParameterBoxHomotopy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The finite zero-tail count throughout the certified parameter box -/

open Set

namespace DefocusingNLS

noncomputable def certifiedParameterSegment (center value t : ℝ) : ℝ :=
  center + t * (value - center)

@[simp] theorem certifiedParameterSegment_zero (c b : ℝ) :
    certifiedParameterSegment c b 0 = c := by simp [certifiedParameterSegment]

@[simp] theorem certifiedParameterSegment_one (c b : ℝ) :
    certifiedParameterSegment c b 1 = b := by simp [certifiedParameterSegment]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeLowAngularSpectrum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The low angular outgoing counts on the manuscript's parameter disk -/

open Set

namespace DefocusingNLS

/-- The exact disk in equation `free:parameter-disk`; terminating decimals are
represented as rational numbers. -/
def freeMatchingDisk : Set (ℝ × ℝ) :=
  {p | (p.1 - 33477606871236 / 100000000000000) ^ 2 +
    (p.2 - 270506819293654 / 100000000000000) ^ 2 ≤ (1 / 100000000 : ℝ) ^ 2}

noncomputable def closedCountingHalfPlaneZeroCount (f : ℂ → ℂ) : ℕ∞ :=
  ∑' z : {z : ℂ | -(1 / 32 : ℝ) ≤ z.re}, analyticOrderAt f z.1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularCertificate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# The high angular degree polynomial certificate

Exact rational comparisons from Appendix `cert:high-angular` of
*Stable self-similar blowup for a supercritical defocusing Schrödinger equation
on the torus* (September 2026) give positivity of the multiplier polynomial.
-/

namespace DefocusingNLS

/-- The rational lower bound in equation `free:high-polynomial`. -/
noncomputable def highAngularPolynomial (t : ℝ) : ℝ :=
  let u₀ := 99 / 1000 + 98 / 100 * t
  let L₀ := 113 / 100 + 98 / 100 * t
  let d₀ := (1 / 10 + 981 / 1000 * t) ^ 2 + (272 / 100 + 1 / 5 * t) ^ 2
  let q₀ := 1 + 3 / 2 * t
  (-3 - 1 / 32 + u₀ / 4) * L₀ * d₀ * q₀ ^ 2 +
    (81 / 4) * u₀ * L₀ * q₀ ^ 2 + 5 * L₀ * d₀ -
    (-3 / 2 + 11 / 4 * t) ^ 2 * d₀

/-- The comparison polynomial in Appendix `cert:high-angular`. -/
noncomputable def highAngularComparison (t : ℝ) : ℝ :=
  2 + t * (33 - 361 / 5 * t + 224 / 5 * t ^ 2) +
    t ^ 4 * (179 / 10 - 461 / 100 * t + 27 / 50 * t ^ 2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularRay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive multiplier potential on the straight part of the high-angular contour. -/

namespace DefocusingNLS

noncomputable def highRayU (t : ℝ) : ℝ := 10/101+(99/101)*t
noncomputable def highRayV (Z t : ℝ) : ℝ := Z+1/101+(20/101)*t
noncomputable def highRayL (Z t : ℝ) : ℝ :=
  ((9401 : ℝ)*highRayU t+3960*highRayV Z t)/10201

noncomputable def highRayPotential (σ M Z t : ℝ) : ℝ :=
  σ-3+highRayU t/4+
    M^2*highRayU t/(4*(highRayU t^2+highRayV Z t^2))+
    5/(1+(3/2)*t)^2-(-3/2+(11/4)*t)^2/(highRayL Z t*(1+(3/2)*t)^2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularArc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Geometry and positivity on the initial arc of the high-angular contour. -/

namespace DefocusingNLS

noncomputable def highArcAngle : ℝ := Real.arccos (99/101)
noncomputable def highArcU (θ : ℝ) : ℝ := Real.sin θ/2
noncomputable def highArcV (Z θ : ℝ) : ℝ := Z+(1-Real.cos θ)/2
noncomputable def highArcL (Z θ : ℝ) : ℝ :=
  highArcU θ*(Real.cos θ^2-Real.sin θ^2)+
    highArcV Z θ*(2*Real.sin θ*Real.cos θ)
noncomputable def highArcN (Z θ : ℝ) : ℝ :=
  highArcU θ*(2*Real.sin θ*Real.cos θ)-
    highArcV Z θ*(Real.cos θ^2-Real.sin θ^2)

noncomputable def highArcPotential (σ M Z θ : ℝ) : ℝ :=
  σ-3+highArcU θ/4+
    M^2*highArcU θ/(4*(highArcU θ^2+highArcV Z θ^2))+
    Real.sin θ+(3/10)*(Real.cos θ-4*highArcN Z θ)+(3-9/100)*highArcL Z θ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularContour
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two actual pieces of the high-angular contour and their tangent vectors. -/

namespace DefocusingNLS

noncomputable def highArcPoint (Z h t : ℝ) : ℂ :=
  (highArcU (2*t) : ℂ)-Complex.I*(h : ℂ)*(highArcV Z (2*t) : ℂ)
noncomputable def highArcTangent (h t : ℝ) : ℂ :=
  (Real.cos (2*t) : ℂ)-Complex.I*(h*Real.sin (2*t) : ℝ)
noncomputable def highRayPoint (Z h t : ℝ) : ℂ :=
  (highRayU t : ℂ)-Complex.I*(h : ℂ)*(highRayV Z t : ℂ)
noncomputable def highRayTangent (h : ℝ) : ℂ :=
  (99/101 : ℂ)-Complex.I*(h*(20/101) : ℝ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex kinetic coefficient of the two actual contour pieces. -/

namespace DefocusingNLS

noncomputable def highRayN (Z t : ℝ) : ℝ :=
  (3960*highRayU t-9401*highRayV Z t)/10201

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularCorrections
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two correction terms in the actual high-angular boundary flux. -/

namespace DefocusingNLS

noncomputable def highArcCorrection (Z t : ℝ) : ℝ :=
  (3/10)*highArcL Z (2*t)+highArcN Z (2*t)

noncomputable def highRayCorrection (t : ℝ) : ℝ := -3/2+5*t/(1+(3/2)*t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularFluxDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Differential form of the high-angular multiplier identity. -/

namespace DefocusingNLS

noncomputable def highAngularFlux (A : ℝ → ℂ) (B : ℝ → ℝ) (U : ℝ → ℂ) (t : ℝ) : ℝ :=
  (A t*star (U t)*deriv U t).re+B t*Complex.normSq (U t)

theorem hasDerivAt_complex_normSq {U : ℝ → ℂ} {U' : ℂ} {t : ℝ}
    (hU : HasDerivAt U U' t) :
    HasDerivAt (fun s => Complex.normSq (U s)) (2*(star (U t)*U').re) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hU.star.mul hU)
  convert! h using 1
  · ext s
    simp [Complex.normSq_apply,Complex.mul_re]
  · simp only [Complex.reCLM_apply,Complex.add_re,Complex.mul_re,
      Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowGauge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The gauge used in the high-angular multiplier identity. -/

namespace DefocusingNLS

noncomputable def slowGauge (M : ℕ) (x : ℂ) : ℂ :=
  Complex.exp (-x/2)*x^((M : ℂ)/2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularPathEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Chain rules and the actual gauged equation along a complex contour. -/

open Filter Topology
namespace DefocusingNLS

/-- The first two derivatives along a twice differentiable contour. -/
theorem analytic_path_derivatives (F : ℂ → ℂ) (γ g : ℝ → ℂ) (s : ℝ)
    (hF : AnalyticAt ℂ F (γ s)) (hγ : ∀ t, HasDerivAt γ (g t) t)
    (g' : ℂ) (hg : HasDerivAt g g' s) :
    deriv (fun t => F (γ t)) s = g s*deriv F (γ s) ∧
      deriv (deriv (fun t => F (γ t))) s =
        g'*deriv F (γ s)+(g s)^2*deriv (deriv F) (γ s) := by
  have h₁ : ∀ t, AnalyticAt ℂ F (γ t) →
      HasDerivAt (fun r => F (γ r)) (g t*deriv F (γ t)) t := by
    intro t ht
    simpa only [Function.comp_def,smul_eq_mul] using
      ht.differentiableAt.hasDerivAt.scomp t (hγ t)
  have heq : deriv (fun t => F (γ t)) =ᶠ[𝓝 s]
      (fun t => g t*deriv F (γ t)) := by
    filter_upwards [(hγ s).continuousAt.tendsto.eventually hF.eventually_analyticAt] with t ht
    exact (h₁ t ht).deriv
  have h₂ : HasDerivAt (fun t => deriv F (γ t))
      (g s*deriv (deriv F) (γ s)) s := by
    simpa only [Function.comp_def,smul_eq_mul] using
      hF.deriv.differentiableAt.hasDerivAt.scomp s (hγ s)
  refine ⟨(h₁ s hF).deriv,?_⟩
  have h := ((hg.mul h₂).congr_of_eventuallyEq heq).deriv
  rw [h]
  ring

/-- The second chain rule as an actual derivative, for use in the flux derivative. -/
theorem analytic_path_hasDerivAt_deriv (F : ℂ → ℂ) (γ g : ℝ → ℂ) (s : ℝ)
    (hF : AnalyticAt ℂ F (γ s)) (hγ : ∀ t, HasDerivAt γ (g t) t)
    (g' : ℂ) (hg : HasDerivAt g g' s) :
    HasDerivAt (deriv (fun t => F (γ t)))
      (g'*deriv F (γ s)+(g s)^2*deriv (deriv F) (γ s)) s := by
  have heq : deriv (fun t => F (γ t)) =ᶠ[𝓝 s]
      (fun t => g t*deriv F (γ t)) := by
    filter_upwards [(hγ s).continuousAt.tendsto.eventually hF.eventually_analyticAt] with t ht
    simpa only [Function.comp_def,smul_eq_mul] using
      (ht.differentiableAt.hasDerivAt.scomp t (hγ t)).deriv
  have h₂ : HasDerivAt (fun t => deriv F (γ t))
      (g s*deriv (deriv F) (γ s)) s := by
    simpa only [Function.comp_def,smul_eq_mul] using
      hF.deriv.differentiableAt.hasDerivAt.scomp s (hγ s)
  convert! (hg.mul h₂).congr_of_eventuallyEq heq using 1
  all_goals try with_reducible_and_instances rfl
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeOutgoingSpectrum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complete free outgoing count on the manuscript's parameter disk. -/

namespace DefocusingNLS

def freeOutgoingCount (ell : ℕ) : ℕ := if ell=0 then 2 else if ell=1 then 1 else 0

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_FreeSlowContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Joint continuity on the small real parameter rectangle used for the free profile. -/

open MeasureTheory Filter Topology
namespace DefocusingNLS

/-- A fixed rectangle containing the free-profile parameter disk. -/
def freeParameterRectangle : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 4}

noncomputable def freeShiftedQ (a : ℝ) (p : ℝ × ℝ) : ℂ := a-Complex.I*p.1
noncomputable def freeSpatialArgument (p : ℝ × ℝ) : ℂ := -Complex.I*p.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeRadialProfile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual flat-core/free-exterior limiting profile and its matching derivative. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def freeProfileRadius (Z : ℝ) : ℝ := 2*Real.sqrt Z

theorem freeProfileRadius_sq {Z : ℝ} (hZ : 0 ≤ Z) :
    (freeProfileRadius Z)^2/4=Z := by
  dsimp [freeProfileRadius]
  nlinarith [Real.sq_sqrt hZ]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeRadialEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The free exterior profile satisfies the radial stationary equation. -/

namespace DefocusingNLS

noncomputable def freeRadialArgument (r : ℝ) : ℂ := -Complex.I*((r^2/4 : ℝ) : ℂ)
noncomputable def freeRadialTangent (r : ℝ) : ℂ := -Complex.I*((r/2 : ℝ) : ℂ)

theorem hasDerivAt_freeRadialArgument (r : ℝ) :
    HasDerivAt freeRadialArgument (freeRadialTangent r) r := by
  convert! (((hasDerivAt_id r).pow 2).div_const 4).ofReal_comp.const_mul (-Complex.I) using 1
  all_goals try with_reducible_and_instances rfl
  try simp only [freeRadialTangent,id_eq]
  push_cast
  ring

theorem hasDerivAt_freeRadialTangent (r : ℝ) :
    HasDerivAt freeRadialTangent (-Complex.I/2) r := by
  convert! ((hasDerivAt_id r).div_const 2).ofReal_comp.const_mul (-Complex.I) using 1
  all_goals try with_reducible_and_instances rfl
  try simp only [freeRadialTangent,id_eq]
  push_cast
  ring

theorem freeRadialArgument_mem_slit {r : ℝ} (hr : 0 < r) :
    freeRadialArgument r ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.2
  right
  simp only [freeRadialArgument,neg_mul,Complex.neg_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,one_mul,zero_add]
  nlinarith [sq_pos_of_pos hr]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleBoundaryIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Cauchy's theorem on the exact spectral counting rectangle -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def countingBoundaryIntegral (V : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in (-(1 / 32 : ℝ))..8, f ((x : ℂ) - (V : ℂ) * Complex.I)) -
  (∫ x : ℝ in (-(1 / 32 : ℝ))..8, f ((x : ℂ) + (V : ℂ) * Complex.I)) +
  Complex.I * (∫ y : ℝ in (-V)..V, f (8 + (y : ℂ) * Complex.I)) -
  Complex.I * (∫ y : ℝ in (-V)..V, f (-(1 / 32 : ℂ) + (y : ℂ) * Complex.I))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleBoundaryLinear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Linearity and locality of the rectangular contour integral -/

open Set MeasureTheory
namespace DefocusingNLS

@[simp] theorem countingBoundaryIntegral_zero (V : ℝ) :
    countingBoundaryIntegral V (fun _ => 0) = 0 := by simp [countingBoundaryIntegral]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleZeroDegree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The analytic zero count is a finite natural degree -/

open Set Function MeromorphicOn
namespace DefocusingNLS

noncomputable def countingDivisorPoints (V : ℝ) (f : ℂ → ℂ) : Finset ℂ :=
  ((divisor f (closedCountingRectangle V)).finiteSupport
    (isCompact_closedCountingRectangle V)).toFinset

@[simp] theorem mem_countingDivisorPoints (V : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    z ∈ countingDivisorPoints V f ↔ divisor f (closedCountingRectangle V) z ≠ 0 := by
  classical
  simp [countingDivisorPoints, Function.mem_support]

noncomputable def countingZeroDegree (V : ℝ) (f : ℂ → ℂ) : ℕ :=
  ∑ z ∈ countingDivisorPoints V f, (divisor f (closedCountingRectangle V) z).toNat

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleFiniteFactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial factorization and its boundary logarithmic derivative -/

open Set Function MeromorphicOn
namespace DefocusingNLS

noncomputable def countingDivisorFactor (V : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∏ a ∈ countingDivisorPoints V f, (z - a) ^ (divisor f (closedCountingRectangle V) a).toNat

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_SimilarityLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# From a convergent similarity orbit to pointwise blowup

Convergence of the similarity-time error, followed by the physical time change
and phase cancellation, gives the rescaled pointwise blowup limit.
-/

open Filter Topology

namespace DefocusingNLS

noncomputable def similarityTime (T t : ℝ) : ℝ := Real.log (T / (T - t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_OddPowerNonlinearity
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

def oddPowerDerivative (m : ℕ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (((m + 1 : ℕ) : ℂ) * z ^ m * star z ^ m) • ContinuousLinearMap.id ℝ ℂ +
    ((m : ℂ) * z ^ (m + 1) * star z ^ (m - 1)) •
      (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap

end
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreePhysical
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The whole-space free group has the manuscript's physical-space formula -/

open MeasureTheory
open scoped SchwartzMap ZeroAtInfty

namespace DefocusingNLS

noncomputable def homogeneousPhysicalAmplitude (a b s : ℝ) : ℂ :=
  Complex.exp (((-a * s : ℝ) : ℂ) + Complex.I * ((b * s : ℝ) : ℂ))

@[simp] theorem homogeneousPhysicalAmplitude_norm (a b s : ℝ) :
    ‖homogeneousPhysicalAmplitude a b s‖ = Real.exp (-a * s) := by
  simp [homogeneousPhysicalAmplitude, Complex.norm_exp]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAnnulusBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform Schwartz estimates for normalized annular profile pieces -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousAnnulusCutoffConstant (κ : 𝓢(E, ℂ)) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i κ

noncomputable def homogeneousAnnulusJetConstant (a : ℝ) (κ : 𝓢(E, ℂ)) (N : ℕ) : ℝ :=
  3 ^ N * homogeneousAnnulusCutoffConstant κ N * (1 / 2 : ℝ) ^ (-2 * a - (N : ℝ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzScaledCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform finite jets after a slowly varying cutoff

On normalized annuli the extra cutoff is χ(δ x), with 0 < δ ≤ 1.  Its
derivatives cost no inverse scale, so the same finite jet bound is uniform in δ.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def schwartzScaledCutoff (δ : ℝ) (χ ψ : 𝓢(E, ℂ))
    (hψ : HasCompactSupport (ψ : E → ℂ)) : 𝓢(E, ℂ) :=
  (hψ.mul_right (f' := fun x => χ (δ • x))).toSchwartzMap
    (ψ.smooth'.mul (χ.smooth'.comp (contDiff_id.const_smul δ)))

@[simp] theorem schwartzScaledCutoff_apply (δ : ℝ) (χ ψ : 𝓢(E, ℂ))
    (hψ : HasCompactSupport (ψ : E → ℂ)) (x : E) :
    schwartzScaledCutoff δ χ ψ hψ x = ψ x * χ (δ • x) := rfl

noncomputable def schwartzCutoffJetConstant (χ : 𝓢(E, ℂ)) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 (n - i) χ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLocalL2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact local L² observation

The measure is ordinary Lebesgue measure on the closed Euclidean ball.
The observation agrees almost everywhere with the actual physical Fourier
realization and is compact by the already proved uniform local observation.
-/

open MeasureTheory Set

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousBallMeasure (R : ℝ) :
    Measure (Metric.closedBall (0 : E) R) :=
  (volume.restrict (Metric.closedBall (0 : E) R)).comap Subtype.val

instance homogeneousBallMeasure_finite (R : ℝ) :
    IsFiniteMeasure (homogeneousBallMeasure R) := by
  unfold homogeneousBallMeasure
  let : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : E) R).measure_lt_top.ne
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDerivativeConjugation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical Cartesian derivatives commute with complex conjugation -/

open MeasureTheory LineDeriv
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousPhysicalSchwartzStar (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) f

@[simp] theorem homogeneousPhysicalSchwartzStar_apply (f : 𝓢(E, ℂ)) (x : E) :
    homogeneousPhysicalSchwartzStar f x = star (f x) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationFunction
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

theorem schwartz_periodization_decay (K : 𝓢(E, ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, (1 + ‖x‖) ^ 14 * ‖K x‖ ≤ M := by
  let M := 2 ^ (14 : ℕ) *
    (Finset.Iic (14, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) K
  refine ⟨max M 1, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro x
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
    (m := (14, 0)) (k := 14) (n := 0) (by decide) (by decide) K x
  have h' : (1 + ‖x‖) ^ 14 * ‖K x‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero] using h
  exact h'.trans (le_max_left _ _)

noncomputable def unitTorusProjection (x : E) : UnitAddTorus (Fin 12) :=
  fun j => (x j : UnitAddCircle)

theorem unitTorusProjection_isOpenQuotientMap : IsOpenQuotientMap unitTorusProjection := by
  exact (IsOpenQuotientMap.piMap fun _ : Fin 12 =>
    (QuotientAddGroup.isOpenQuotientMap_mk :
      IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).comp
    (PiLp.homeomorph 2 (fun _ : Fin 12 => ℝ)).isOpenQuotientMap

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationIntegral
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

noncomputable def frequencyCell : Set E :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPoissonSummation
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

noncomputable local instance instMeasureSpaceUnitAddCircle_solutions : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPhysicalSampling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical function of the uniformly bounded sampled vector

With the exact radian Fourier normalization, the sampled `Y_L` vector is
the periodization of the original physical Schwartz function at period `2πL`.
-/

open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def periodizationRescale (L : ℝ) (hL : 0 < L) (ψ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((Units.mk0 (2 * Real.pi * L) (by positivity)) • ContinuousLinearEquiv.refl ℝ E) ψ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzNormSquare
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Squared moduli as Schwartz functions and separated periodizations -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def schwartzNormSquare (K : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (homogeneousPhysicalSchwartzStar K) K

@[simp] theorem schwartzNormSquare_apply (K : 𝓢(E, ℂ)) (x : E) :
    schwartzNormSquare K x = (‖K x‖ ^ 2 : ℝ) := by
  rw [schwartzNormSquare, SchwartzMap.smulLeftCLM_apply_apply
    (homogeneousPhysicalSchwartzStar K).hasTemperateGrowth,
    homogeneousPhysicalSchwartzStar_apply, smul_eq_mul, mul_comm]
  simpa only [Complex.sq_norm, Complex.star_def] using Complex.mul_conj (K x)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusCompactWeightIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact weighted physical integration for a compactly supported torus coefficient -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

noncomputable local instance torusCompactWeightMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzLocalConvolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smooth spatial filtering preserves local uniform limits

A globally bounded sequence that vanishes locally uniformly also vanishes,
on every fixed ball, after convolution by a Schwartz kernel. The proof
uses the compact-ball Banach space, so the conclusion is uniform in space.
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def shiftedBallRestriction (R : ℝ) (u : C(E, ℂ)) (z : E) :
    C(Metric.closedBall (0 : E) R, ℂ) where
  toFun y := u (y - z)
  continuous_toFun := u.continuous.comp (continuous_subtype_val.sub continuous_const)

@[simp] theorem shiftedBallRestriction_apply (R : ℝ) (u : C(E, ℂ)) (z : E)
    (y : Metric.closedBall (0 : E) R) : shiftedBallRestriction R u z y = u (y - z) := rfl

noncomputable def schwartzBallConvolution (R : ℝ) (K : 𝓢(E, ℂ)) (u : C(E, ℂ)) :
    C(Metric.closedBall (0 : E) R, ℂ) :=
  ∫ z : E, K z • shiftedBallRestriction R u z

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_UnitTorusCoefficients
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

noncomputable local instance instMeasureSpaceUnitAddCircle_solutions_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instIsProbabilityMeasureUnitAddCircleVolume_solutions : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

noncomputable def unitTorusCoefficient (n : Fin 12 → ℤ) : C(T, ℂ) →L[ℂ] ℂ :=
  (innerSL ℂ (UnitAddTorus.mFourierLp 2 n)).comp
    (ContinuousMap.toLp 2 volume ℂ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCompactWeightIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical L² identity for the actual sampled torus coefficient -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

noncomputable local instance expandingCompactWeightMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusL2Product
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Multiplication of torus L² functions by continuous coefficients -/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
local notation "H" => Lp ℂ 2 (volume : Measure T)
noncomputable local instance torusL2ProductMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance torusL2ProductProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem torusL2Product_memLp (V : C(T, ℂ)) (f : H) :
    MemLp (fun x => V x * f x) 2 volume := by
  apply (Lp.memLp f).of_le_mul (c := ‖V‖)
    (V.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  filter_upwards [] with x
  change ‖V x * f x‖ ≤ ‖V‖ * ‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm V x) (norm_nonneg _)

noncomputable def torusL2ProductValue (V : C(T, ℂ)) (f : H) : H :=
  (torusL2Product_memLp V f).toLp (fun x => V x * f x)

theorem torusL2ProductValue_ae (V : C(T, ℂ)) (f : H) :
    torusL2ProductValue V f =ᵐ[volume] (fun x => V x * f x) := MemLp.coeFn_toLp _

theorem torusL2ProductValue_norm_le (V : C(T, ℂ)) (f : H) :
    ‖torusL2ProductValue V f‖ ≤ ‖V‖ * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [torusL2ProductValue_ae V f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm V x) (norm_nonneg _)

noncomputable def torusL2Product (V : C(T, ℂ)) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := torusL2ProductValue V
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [torusL2ProductValue_ae V (f + g), torusL2ProductValue_ae V f,
          torusL2ProductValue_ae V g, Lp.coeFn_add f g,
          Lp.coeFn_add (torusL2ProductValue V f) (torusL2ProductValue V g)] with x hfg hf hg ha hb
        rw [hfg, ha, hb]
        simp only [Pi.add_apply]
        rw [hf, hg, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [torusL2ProductValue_ae V (c • f), torusL2ProductValue_ae V f,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (torusL2ProductValue V f)] with x hcf hf ha hb
        simp only [RingHom.id_apply]
        rw [hcf, ha, hb]
        simp only [Pi.smul_apply]
        rw [hf]
        simp only [smul_eq_mul]
        ring }
    ‖V‖ (torusL2ProductValue_norm_le V)

theorem torusL2Product_ae (V : C(T, ℂ)) (f : H) :
    torusL2Product V f =ᵐ[volume] (fun x => V x * f x) :=
  torusL2ProductValue_ae V f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusFourierTranslation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Fourier translation is multiplication by the physical character -/

open MeasureTheory
open scoped ENNReal

namespace DefocusingNLS

noncomputable local instance torusFourierTranslationMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusL2Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous dependence of physical L² multiplication on its coefficient -/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
local notation "H" => Lp ℂ 2 (volume : Measure T)
noncomputable local instance torusL2CoefficientMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance torusL2CoefficientProbability_rb42bf6_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def torusL2Coefficient (f : H) : C(T, ℂ) →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun V => torusL2Product V f
      map_add' := by
        intro V W
        apply Lp.ext
        filter_upwards [torusL2Product_ae (V + W) f,
          torusL2Product_ae V f, torusL2Product_ae W f,
          Lp.coeFn_add (torusL2Product V f) (torusL2Product W f)] with x h hV hW ha
        rw [h, ha]
        simp only [Pi.add_apply, ContinuousMap.add_apply]
        rw [hV, hW, add_mul]
      map_smul' := by
        intro c V
        apply Lp.ext
        filter_upwards [torusL2Product_ae (c • V) f,
          torusL2Product_ae V f, Lp.coeFn_smul c (torusL2Product V f)] with x h hV ha
        simp only [RingHom.id_apply]
        rw [h, ha]
        simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
        rw [hV, mul_assoc] }
    ‖f‖ (by
      intro V
      change ‖torusL2ProductValue V f‖ ≤ ‖f‖ * ‖V‖
      rw [mul_comm]
      exact torusL2ProductValue_norm_le V f)

@[simp] theorem torusL2Coefficient_apply (f : H) (V : C(T, ℂ)) :
    torusL2Coefficient f V = torusL2Product V f := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPrincipalPotential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical principal potential on L²

The actual odd-power derivative acts pointwise on every ordered spatial
derivative. Its L² bound is independent of the derivative order; only the
lower commutator terms require separate compact-error estimates.
-/

open MeasureTheory

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem norm_oddPowerDerivative_le (m : ℕ) (z v : ℂ) :
    ‖oddPowerDerivative m z v‖ ≤ (2 * (m : ℝ) + 1) * ‖z‖ ^ (2 * m) * ‖v‖ := by
  cases m with
  | zero => simp [oddPowerDerivative]
  | succ m =>
      have hp : ‖z‖ ^ (2 * (m + 1)) = ‖z‖ ^ m * ‖z‖ ^ m * ‖z‖ ^ 2 := by
        rw [show 2 * (m + 1) = m + m + 2 by omega, pow_add, pow_add]
      rw [oddPowerDerivative, add_apply]
      calc
        _ ≤ ‖((((m + 1 + 1 : ℕ) : ℂ) * z ^ (m + 1) * star z ^ (m + 1)) • v)‖ +
            ‖((((m + 1 : ℕ) : ℂ) * z ^ (m + 1 + 1) * star z ^ m) • star v)‖ := by
          exact norm_add_le _ _
        _ = _ := by
          rw [hp]
          simp only [norm_smul, norm_mul, norm_pow, norm_star, Complex.norm_natCast]
          simp only [Nat.cast_add, Nat.cast_one, pow_add, pow_one, pow_two]
          ring

theorem norm_schrodingerOddPowerDerivative_le (m : ℕ) (z v : ℂ) :
    ‖-Complex.I * oddPowerDerivative m z v‖ ≤
      (2 * (m : ℝ) + 1) * ‖z‖ ^ (2 * m) * ‖v‖ := by
  simpa only [norm_mul, norm_neg, Complex.norm_I, one_mul] using norm_oddPowerDerivative_le m z v

theorem principalPotential_memLp (m : ℕ) (Q : E → ℂ) (hQ : Continuous Q)
    (M : ℝ) (_hM : 0 ≤ M) (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M)
    (f : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun x => -Complex.I * oddPowerDerivative m (Q x) (f x)) 2 volume := by
  have hq : AEStronglyMeasurable Q (volume : Measure E) := hQ.aestronglyMeasurable
  have hf := Lp.aestronglyMeasurable f
  have hm : AEStronglyMeasurable
      (fun x => -Complex.I * oddPowerDerivative m (Q x) (f x)) volume := by
    simpa only [oddPowerDerivative, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, starL'_apply, smul_eq_mul,
      Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.star_apply] using
      ((((aestronglyMeasurable_const.mul (hq.pow m)).mul (hq.star.pow m)).mul hf).add
        (((aestronglyMeasurable_const.mul (hq.pow (m + 1))).mul
          (hq.star.pow (m - 1))).mul hf.star)).const_mul (-Complex.I)
  apply (((Lp.memLp f).norm.const_mul ((2 * (m : ℝ) + 1) * M))).mono' hm
  filter_upwards [] with x
  exact (norm_schrodingerOddPowerDerivative_le m (Q x) (f x)).trans
    (by gcongr; exact hQB x)

noncomputable def homogeneousPrincipalAction (m : ℕ) (Q : E → ℂ) (hQ : Continuous Q)
    (M : ℝ) (hM : 0 ≤ M) (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M)
    (f : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  (principalPotential_memLp m Q hQ M hM hQB f).toLp
    (fun x => -Complex.I * oddPowerDerivative m (Q x) (f x))

theorem homogeneousPrincipalAction_ae (m : ℕ) (Q : E → ℂ) (hQ : Continuous Q)
    (M : ℝ) (hM : 0 ≤ M) (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M)
    (f : Lp ℂ 2 (volume : Measure E)) :
    homogeneousPrincipalAction m Q hQ M hM hQB f =ᵐ[volume]
      (fun x => -Complex.I * oddPowerDerivative m (Q x) (f x)) := MemLp.coeFn_toLp _

theorem homogeneousPrincipalAction_norm_le (m : ℕ) (Q : E → ℂ) (hQ : Continuous Q)
    (M : ℝ) (hM : 0 ≤ M) (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M)
    (f : Lp ℂ 2 (volume : Measure E)) :
    ‖homogeneousPrincipalAction m Q hQ M hM hQB f‖ ≤ (2 * (m : ℝ) + 1) * M * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [homogeneousPrincipalAction_ae m Q hQ M hM hQB f] with x hx
  rw [hx]
  exact (norm_schrodingerOddPowerDerivative_le m (Q x) (f x)).trans
    (by gcongr; exact hQB x)

noncomputable def homogeneousPrincipalPotential (m : ℕ) (Q : E → ℂ) (hQ : Continuous Q)
    (M : ℝ) (hM : 0 ≤ M) (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M) :
    Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
  let A : Lp ℂ 2 (volume : Measure E) →ₗ[ℝ] Lp ℂ 2 (volume : Measure E) :=
    { toFun := homogeneousPrincipalAction m Q hQ M hM hQB
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [homogeneousPrincipalAction_ae m Q hQ M hM hQB (f + g),
          homogeneousPrincipalAction_ae m Q hQ M hM hQB f,
          homogeneousPrincipalAction_ae m Q hQ M hM hQB g, Lp.coeFn_add f g,
          Lp.coeFn_add (homogeneousPrincipalAction m Q hQ M hM hQB f)
            (homogeneousPrincipalAction m Q hQ M hM hQB g)] with x hfg hf hg ha hb
        rw [hfg, hb, Pi.add_apply, hf, hg, ha, Pi.add_apply, map_add, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [homogeneousPrincipalAction_ae m Q hQ M hM hQB (c • f),
          homogeneousPrincipalAction_ae m Q hQ M hM hQB f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (homogeneousPrincipalAction m Q hQ M hM hQB f)] with x hcf hf ha hb
        simp only [RingHom.id_apply]
        rw [hcf, hb, Pi.smul_apply, hf, ha, Pi.smul_apply, map_smul]
        simp only [Complex.real_smul]
        ring }
  A.mkContinuous ((2 * (m : ℝ) + 1) * M)
    (homogeneousPrincipalAction_norm_le m Q hQ M hM hQB)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusPrincipalPotential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The order-independent principal energy estimate on torus L²

The actual odd-power derivative is applied to each physical derivative
component.  Its bound uses the profile supremum, independently of the
number of derivatives; commutators are treated separately.
-/

open MeasureTheory

namespace DefocusingNLS

local notation "E" => UnitAddTorus (Fin 12)
noncomputable local instance torusPrincipalPotentialMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance torusPrincipalPotentialProbability_rb42bf6_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem torusPrincipalPotential_memLp (m : ℕ) (Q : E → ℂ) (hQ : Continuous Q)
    (M : ℝ) (_hM : 0 ≤ M) (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M)
    (f : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun x => -Complex.I * oddPowerDerivative m (Q x) (f x)) 2 volume := by
  have hq : AEStronglyMeasurable Q (volume : Measure E) := hQ.aestronglyMeasurable
  have hf := Lp.aestronglyMeasurable f
  have hm : AEStronglyMeasurable
      (fun x => -Complex.I * oddPowerDerivative m (Q x) (f x)) volume := by
    simpa only [oddPowerDerivative, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, starL'_apply, smul_eq_mul,
      Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.star_apply] using
      ((((aestronglyMeasurable_const.mul (hq.pow m)).mul (hq.star.pow m)).mul hf).add
        (((aestronglyMeasurable_const.mul (hq.pow (m + 1))).mul
          (hq.star.pow (m - 1))).mul hf.star)).const_mul (-Complex.I)
  apply (((Lp.memLp f).norm.const_mul ((2 * (m : ℝ) + 1) * M))).mono' hm
  filter_upwards [] with x
  exact (norm_schrodingerOddPowerDerivative_le m (Q x) (f x)).trans
    (by gcongr; exact hQB x)

noncomputable def torusPrincipalAction (m : ℕ) (Q : E → ℂ) (hQ : Continuous Q)
    (M : ℝ) (hM : 0 ≤ M) (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M)
    (f : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  (torusPrincipalPotential_memLp m Q hQ M hM hQB f).toLp
    (fun x => -Complex.I * oddPowerDerivative m (Q x) (f x))

theorem torusPrincipalAction_ae (m : ℕ) (Q : E → ℂ) (hQ : Continuous Q)
    (M : ℝ) (hM : 0 ≤ M) (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M)
    (f : Lp ℂ 2 (volume : Measure E)) :
    torusPrincipalAction m Q hQ M hM hQB f =ᵐ[volume]
      (fun x => -Complex.I * oddPowerDerivative m (Q x) (f x)) := MemLp.coeFn_toLp _

theorem torusPrincipalAction_norm_le (m : ℕ) (Q : E → ℂ) (hQ : Continuous Q)
    (M : ℝ) (hM : 0 ≤ M) (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M)
    (f : Lp ℂ 2 (volume : Measure E)) :
    ‖torusPrincipalAction m Q hQ M hM hQB f‖ ≤ (2 * (m : ℝ) + 1) * M * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [torusPrincipalAction_ae m Q hQ M hM hQB f] with x hx
  rw [hx]
  exact (norm_schrodingerOddPowerDerivative_le m (Q x) (f x)).trans
    (by gcongr; exact hQB x)

noncomputable def torusPrincipalPotential (m : ℕ) (Q : E → ℂ) (hQ : Continuous Q)
    (M : ℝ) (hM : 0 ≤ M) (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M) :
    Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
  let A : Lp ℂ 2 (volume : Measure E) →ₗ[ℝ] Lp ℂ 2 (volume : Measure E) :=
    { toFun := torusPrincipalAction m Q hQ M hM hQB
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [torusPrincipalAction_ae m Q hQ M hM hQB (f + g),
          torusPrincipalAction_ae m Q hQ M hM hQB f,
          torusPrincipalAction_ae m Q hQ M hM hQB g, Lp.coeFn_add f g,
          Lp.coeFn_add (torusPrincipalAction m Q hQ M hM hQB f)
            (torusPrincipalAction m Q hQ M hM hQB g)] with x hfg hf hg ha hb
        rw [hfg, hb, Pi.add_apply, hf, hg, ha, Pi.add_apply, map_add, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [torusPrincipalAction_ae m Q hQ M hM hQB (c • f),
          torusPrincipalAction_ae m Q hQ M hM hQB f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (torusPrincipalAction m Q hQ M hM hQB f)] with x hcf hf ha hb
        simp only [RingHom.id_apply]
        rw [hcf, hb, Pi.smul_apply, hf, ha, Pi.smul_apply, map_smul]
        simp only [Complex.real_smul]
        ring }
  A.mkContinuous ((2 * (m : ℝ) + 1) * M)
    (torusPrincipalAction_norm_le m Q hQ M hM hQB)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusOrderedEnergy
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

noncomputable local instance torusOrderedEnergyMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingOrderedCommutator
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

noncomputable local instance expandingOrderedCommutatorMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusConjugation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical complex conjugation under the torus Fourier isometry -/

open MeasureTheory
open scoped ComplexConjugate

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
local notation "H" => Lp ℂ 2 (volume : Measure T)
noncomputable local instance torusConjugationMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance torusConjugationProbability_rb42bf6_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def torusL2Conjugation : H →L[ℝ] H :=
  (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.compLpL 2 volume

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusCircularPotential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The two physical multiplication blocks of the actual principal potential -/

open MeasureTheory

namespace DefocusingNLS

noncomputable local instance torusCircularPotentialMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

attribute [local irreducible] torusPrincipalPotential torusL2Product torusL2Conjugation


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzFrequencyCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A smooth frequency cutoff and its exact radian inverse Fourier kernel -/

open scoped SchwartzMap FourierTransform

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def radianInverseKernel (ψ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((Units.mk0 (2 * Real.pi) (by positivity)) • ContinuousLinearEquiv.refl ℝ E) ψ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCompactWeightLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compactly supported torus coefficients annihilate localized weak-null filtered data -/

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

noncomputable local instance expandingCompactLimitMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusPhysicalL2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical-volume normalization of the continuous torus L² realization -/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
noncomputable local instance torusPhysicalL2Measure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance torusPhysicalL2Probability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

noncomputable def torusPhysicalL2Value (L : ℝ) (f : C(T, ℂ)) : Lp ℂ 2 (volume : Measure T) :=
  ((2 * Real.pi * L) ^ 6 : ℝ) • f.toLp 2 volume ℂ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalFourier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The unweighted physical Fourier vector and volume-normalized mass -/

open MeasureTheory
open scoped ENNReal

namespace DefocusingNLS

noncomputable local instance expandingPhysicalFourierMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance expandingPhysicalFourierProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFilteredPhysicalEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical realization of a filtered ordered derivative -/

open MeasureTheory

namespace DefocusingNLS

noncomputable local instance filteredPhysicalEnergyMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The inverse clock for the physical Schrödinger solution -/

namespace DefocusingNLS

noncomputable def expandingInverseClock (L t : ℝ) : ℝ :=
  -Real.log (1 - L ^ 2 * t)

theorem exp_neg_expandingInverseClock (L t : ℝ) (ht : 0 < 1 - L ^ 2 * t) :
    Real.exp (-expandingInverseClock L t) = 1 - L ^ 2 * t := by
  simp only [expandingInverseClock, neg_neg]
  exact Real.exp_log ht

theorem radius_clock_cancel (L : ℝ) (hL : 0 < L) :
    L ^ 2 * L ^ (-2 : ℝ) = 1 := by
  rw [← Real.rpow_two, ← Real.rpow_add hL]
  norm_num

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalFreeKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual free flow as one physical Fourier kernel

This formula isolates all time dependence in a smooth scalar kernel. The
second Fourier moment supplies an integrable bound for its derivative.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousPhysicalFreeKernel (a b t : ℝ) (y ξ : E) : ℂ :=
  homogeneousPhysicalAmplitude a b t * Complex.exp
    (((-(1 - Real.exp (-t)) * ‖ξ‖ ^ 2 + Real.exp (-t / 2) * ⟪ξ, y⟫ : ℝ) : ℂ) * Complex.I)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalKernelDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiating the exact physical free kernel

The estimates are on the scalar kernel itself. They require only the second
Fourier moment, already proved for every vector in the manuscript's Y space.
-/

open Set
open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousPhysicalFreeKernelDerivative (a b t : ℝ) (y ξ : E) : ℂ :=
  homogeneousPhysicalFreeKernel a b t y ξ *
    ((-(a : ℂ) + Complex.I * (b : ℂ)) +
      ((-Real.exp (-t) * ‖ξ‖ ^ 2 - Real.exp (-t / 2) / 2 * ⟪ξ, y⟫ : ℝ) : ℂ) * Complex.I)

@[simp] theorem homogeneousPhysicalFreeKernel_norm (a b t : ℝ) (y ξ : E) :
    ‖homogeneousPhysicalFreeKernel a b t y ξ‖ = Real.exp (-a * t) := by
  simp only [homogeneousPhysicalFreeKernel, norm_mul, homogeneousPhysicalAmplitude_norm,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, Real.exp_zero, mul_one]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousClassicalGenerator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual strong free generator is the classical differential operator -/

open Set MeasureTheory
open scoped RealInnerProductSpace Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def physicalPhase (x ξ : E) : ℂ :=
  Complex.exp (((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorPropagator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact unitary diagonal propagator in the slow exterior tail system. -/

namespace DefocusingNLS

noncomputable def radialExteriorPhase (t s : ℝ) : ℂ :=
  Complex.exp (Complex.I*((Real.exp (2*s)-Real.exp (2*t))/4 : ℝ))

noncomputable def radialExteriorPropagator (t s : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (v.1,radialExteriorPhase t s*v.2)

theorem radialExteriorPhase_norm (t s : ℝ) : ‖radialExteriorPhase t s‖=1 := by
  change ‖Complex.exp (Complex.I*((Real.exp (2*s)-Real.exp (2*t))/4 : ℝ))‖=1
  rw [Complex.norm_exp]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero]

theorem radialExteriorPropagator_norm (t s : ℝ) (v : ℂ × ℂ) :
    ‖radialExteriorPropagator t s v‖=‖v‖ := by
  simp only [radialExteriorPropagator,Prod.norm_def,norm_mul,radialExteriorPhase_norm,one_mul]

theorem radialExteriorPropagator_self (t : ℝ) (v : ℂ × ℂ) :
    radialExteriorPropagator t t v=v := by
  simp [radialExteriorPropagator,radialExteriorPhase]

theorem radialExteriorPropagator_comp (t s u : ℝ) (v : ℂ × ℂ) :
    radialExteriorPropagator t s (radialExteriorPropagator s u v)=radialExteriorPropagator t u v := by
  apply Prod.ext
  · rfl
  · change radialExteriorPhase t s*(radialExteriorPhase s u*v.2)=radialExteriorPhase t u*v.2
    rw [← mul_assoc]
    congr 1
    unfold radialExteriorPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem radialExteriorPropagator_sub (t s : ℝ) (v w : ℂ × ℂ) :
    radialExteriorPropagator t s (v-w)=radialExteriorPropagator t s v-radialExteriorPropagator t s w := by
  apply Prod.ext
  · rfl
  · exact mul_sub _ _ _

theorem radialExteriorPropagator_hasDerivAt (t s : ℝ) (v : ℂ × ℂ) :
    HasDerivAt (fun r => radialExteriorPropagator r s v)
      ((0 : ℂ),-Complex.I*(Real.exp (2*t)/2 : ℝ)*radialExteriorPhase t s*v.2) t := by
  have he : HasDerivAt (fun r : ℝ => Real.exp (2*r)) (2*Real.exp (2*t)) t := by
    convert ((hasDerivAt_id t).const_mul 2).exp using 1 <;> first | (with_reducible_and_instances rfl) | (simp [mul_comm])
  have hθ := ((he.const_sub (Real.exp (2*s))).div_const 4).ofReal_comp
  have hp := ((hθ.const_mul Complex.I).cexp).mul_const v.2
  have hv : HasDerivAt (fun r => radialExteriorPhase r s*v.2)
      (-Complex.I*(Real.exp (2*t)/2 : ℝ)*radialExteriorPhase t s*v.2) t := by
    apply hp.congr_deriv
    change Complex.exp (Complex.I*((Real.exp (2*s)-Real.exp (2*t))/4 : ℝ))*
      (Complex.I*((-(2*Real.exp (2*t))/4 : ℝ) : ℂ))*v.2=
      -Complex.I*(Real.exp (2*t)/2 : ℝ)*
        Complex.exp (Complex.I*((Real.exp (2*s)-Real.exp (2*t))/4 : ℝ))*v.2
    have heq : ((-(2*Real.exp (2*t))/4 : ℝ) : ℂ) = -((Real.exp (2*t)/2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq]
    ring
  exact (hasDerivAt_const t v.1).prodMk hv

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Absolute convergence and the exact weighted bound for the backward tail integral. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def radialExteriorTailIntegral (κ : ℝ) (g : ℝ → ℂ × ℂ) (t : ℝ) : ℂ × ℂ :=
  -∫ u in Ioi (0 : ℝ), Real.exp (-κ*u) • radialExteriorPropagator t (t+u) (g (t+u))

theorem radialExteriorTailIntegral_integrable (κ C t : ℝ) (hκ : 0 < κ)
    (g : ℝ → ℂ × ℂ) (hg : Continuous g) (hbound : ∀ s, ‖g s‖ ≤ C) :
    IntegrableOn (fun u => Real.exp (-κ*u) • radialExteriorPropagator t (t+u) (g (t+u)))
      (Ioi (0 : ℝ)) := by
  have hc : Continuous (fun u => Real.exp (-κ*u) • radialExteriorPropagator t (t+u) (g (t+u))) := by
    unfold radialExteriorPropagator radialExteriorPhase
    fun_prop
  apply ((exp_neg_integrableOn_Ioi 0 hκ).mul_const C).mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun u => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),radialExteriorPropagator_norm]
    exact mul_le_mul_of_nonneg_left (hbound _) (Real.exp_nonneg _))

theorem radialExteriorTailIntegral_norm (κ C t : ℝ) (hκ : 0 < κ)
    (g : ℝ → ℂ × ℂ) (hg : Continuous g) (hbound : ∀ s, ‖g s‖ ≤ C) :
    ‖radialExteriorTailIntegral κ g t‖ ≤ C/κ := by
  have hi := radialExteriorTailIntegral_integrable κ C t hκ g hg hbound
  unfold radialExteriorTailIntegral
  rw [norm_neg]
  calc
    _ ≤ ∫ u in Ioi (0 : ℝ), ‖Real.exp (-κ*u) • radialExteriorPropagator t (t+u) (g (t+u))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-κ*u)*C := by
      apply integral_mono_ae hi.norm ((exp_neg_integrableOn_Ioi 0 hκ).mul_const C)
      exact Filter.Eventually.of_forall (fun u => by
        change ‖Real.exp (-κ*u) • radialExteriorPropagator t (t+u) (g (t+u))‖ ≤ Real.exp (-κ*u)*C
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),radialExteriorPropagator_norm]
        exact mul_le_mul_of_nonneg_left (hbound _) (Real.exp_nonneg _))
    _ = C/κ := by
      rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr hκ)]
      simp
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The absolutely convergent backward tail integral acts on bounded continuous sources. -/

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExteriorTailIntegral_continuous (κ C : ℝ) (hκ : 0 < κ)
    (g : ℝ → ℂ × ℂ) (hg : Continuous g) (hbound : ∀ s, ‖g s‖ ≤ C) :
    Continuous (radialExteriorTailIntegral κ g) := by
  unfold radialExteriorTailIntegral
  apply Continuous.neg
  apply continuous_of_dominated
    (bound := fun u : ℝ => Real.exp (-κ*u)*C)
  · intro t
    apply Continuous.aestronglyMeasurable
    unfold radialExteriorPropagator radialExteriorPhase
    fun_prop
  · intro t
    exact Eventually.of_forall (fun u => by
      change ‖Real.exp (-κ*u) • radialExteriorPropagator t (t+u) (g (t+u))‖ ≤ Real.exp (-κ*u)*C
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),radialExteriorPropagator_norm]
      exact mul_le_mul_of_nonneg_left (hbound _) (Real.exp_nonneg _))
  · exact (exp_neg_integrableOn_Ioi 0 hκ).mul_const C
  · apply Eventually.of_forall
    intro u
    unfold radialExteriorPropagator radialExteriorPhase
    fun_prop

noncomputable def boundedRadialExteriorTail (κ : ℝ) (hκ : 0 < κ)
    (g : ℝ →ᵇ ℂ × ℂ) : ℝ →ᵇ ℂ × ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (radialExteriorTailIntegral κ g)
    (radialExteriorTailIntegral_continuous κ ‖g‖ hκ g g.continuous g.norm_coe_le_norm)
    (‖g‖/κ) (radialExteriorTailIntegral_norm κ ‖g‖ · hκ g g.continuous g.norm_coe_le_norm)

theorem boundedRadialExteriorTail_norm (κ : ℝ) (hκ : 0 < κ) (g : ℝ →ᵇ ℂ × ℂ) :
    ‖boundedRadialExteriorTail κ hκ g‖ ≤ ‖g‖/κ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro t
  exact radialExteriorTailIntegral_norm κ ‖g‖ t hκ g g.continuous g.norm_coe_le_norm

theorem radialExteriorTailIntegral_sub (κ : ℝ) (hκ : 0 < κ)
    (g h : ℝ →ᵇ ℂ × ℂ) (t : ℝ) :
    radialExteriorTailIntegral κ (g-h) t=
      radialExteriorTailIntegral κ g t-radialExteriorTailIntegral κ h t := by
  unfold radialExteriorTailIntegral
  have hiG := radialExteriorTailIntegral_integrable κ ‖g‖ t hκ g g.continuous g.norm_coe_le_norm
  have hiH := radialExteriorTailIntegral_integrable κ ‖h‖ t hκ h h.continuous h.norm_coe_le_norm
  change -(∫ u in Ioi (0 : ℝ), Real.exp (-κ*u) •
    radialExteriorPropagator t (t+u) (g (t+u)-h (t+u))) = _
  simp only [radialExteriorPropagator_sub,smul_sub]
  rw [integral_sub hiG hiH]
  abel

theorem boundedRadialExteriorTail_difference (κ : ℝ) (hκ : 0 < κ)
    (g h : ℝ →ᵇ ℂ × ℂ) :
    ‖boundedRadialExteriorTail κ hκ g-boundedRadialExteriorTail κ hκ h‖ ≤ ‖g-h‖/κ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro t
  change ‖radialExteriorTailIntegral κ g t-radialExteriorTailIntegral κ h t‖ ≤ _
  rw [← radialExteriorTailIntegral_sub κ hκ g h t]
  exact radialExteriorTailIntegral_norm κ ‖g-h‖ t hκ (g-h) (g-h).continuous (g-h).norm_coe_le_norm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded source fields and their pointwise action in the weighted tail space. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExteriorSource_bound (L C : ℝ) (hL : 0 ≤ L)
    (N : ℝ → (ℂ × ℂ) → ℂ × ℂ)
    (hN0 : ∀ t, ‖N t 0‖ ≤ C)
    (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : ℝ →ᵇ ℂ × ℂ) (t : ℝ) : ‖N t (v t)‖ ≤ L*‖v‖+C := by
  calc
    _ ≤ ‖N t (v t)-N t 0‖+‖N t 0‖ := norm_le_norm_sub_add _ _
    _ ≤ L*‖v t-0‖+C := add_le_add (hLip t _ _) (hN0 t)
    _ ≤ L*‖v‖+C := by
      rw [sub_zero]
      exact (add_le_add_iff_right C).mpr
        (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t) hL)

noncomputable def boundedRadialExteriorSource (L C : ℝ) (hL : 0 ≤ L)
    (N : ℝ → (ℂ × ℂ) → ℂ × ℂ) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C)
    (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : ℝ →ᵇ ℂ × ℂ) : ℝ →ᵇ ℂ × ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => N t (v t))
    (hN.comp (continuous_id.prodMk v.continuous)) (L*‖v‖+C)
    (radialExteriorSource_bound L C hL N hN0 hLip v)

theorem boundedRadialExteriorSource_norm (L C : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (N : ℝ → (ℂ × ℂ) → ℂ × ℂ) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C)
    (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : ℝ →ᵇ ℂ × ℂ) :
    ‖boundedRadialExteriorSource L C hL N hN hN0 hLip v‖ ≤ L*‖v‖+C := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  exact radialExteriorSource_bound L C hL N hN0 hLip v

theorem boundedRadialExteriorSource_difference (L C : ℝ) (hL : 0 ≤ L)
    (N : ℝ → (ℂ × ℂ) → ℂ × ℂ) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C)
    (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (u v : ℝ →ᵇ ℂ × ℂ) :
    ‖boundedRadialExteriorSource L C hL N hN hN0 hLip u-
      boundedRadialExteriorSource L C hL N hN hN0 hLip v‖ ≤ L*‖u-v‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro t
  change ‖N t (u t)-N t (v t)‖ ≤ L*‖u-v‖
  exact (hLip t _ _).trans (mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm t) hL)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorPicard
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The nonlinear backward tail equation is a contraction when the weight exceeds the Lipschitz rate. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def radialExteriorPicard (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L)
    (N : ℝ → (ℂ × ℂ) → ℂ × ℂ) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : ℝ →ᵇ ℂ × ℂ) : ℝ →ᵇ ℂ × ℂ :=
  boundedRadialExteriorTail κ hκ (boundedRadialExteriorSource L C hL N hN hN0 hLip v)

theorem radialExteriorPicard_difference (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L)
    (N : ℝ → (ℂ × ℂ) → ℂ × ℂ) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (u v : ℝ →ᵇ ℂ × ℂ) :
    ‖radialExteriorPicard κ L C hκ hL N hN hN0 hLip u-
      radialExteriorPicard κ L C hκ hL N hN hN0 hLip v‖ ≤ (L/κ)*‖u-v‖ := by
  calc
    _ ≤ ‖boundedRadialExteriorSource L C hL N hN hN0 hLip u-
      boundedRadialExteriorSource L C hL N hN hN0 hLip v‖/κ :=
        boundedRadialExteriorTail_difference κ hκ _ _
    _ ≤ (L*‖u-v‖)/κ := div_le_div_of_nonneg_right
      (boundedRadialExteriorSource_difference L C hL N hN hN0 hLip u v) hκ.le
    _ = _ := by ring

theorem radialExteriorPicard_contracting (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L) (hLκ : L < κ)
    (N : ℝ → (ℂ × ℂ) → ℂ × ℂ) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖) :
    ContractingWith ⟨L/κ,div_nonneg hL hκ.le⟩ (radialExteriorPicard κ L C hκ hL N hN hN0 hLip) := by
  refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
  · change L/κ < 1
    exact (div_lt_one hκ).mpr hLκ
  · intro u v
    rw [dist_eq_norm,dist_eq_norm]
    exact radialExteriorPicard_difference κ L C hκ hL N hN hN0 hLip u v

theorem existsUnique_radialExteriorTail (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L) (hLκ : L < κ)
    (N : ℝ → (ℂ × ℂ) → ℂ × ℂ) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖) :
    ∃! v : ℝ →ᵇ ℂ × ℂ, ∀ t,
      v t=radialExteriorTailIntegral κ (fun s => N s (v s)) t := by
  let P := radialExteriorPicard κ L C hκ hL N hN hN0 hLip
  have hP := radialExteriorPicard_contracting κ L C hκ hL hLκ N hN hN0 hLip
  refine ⟨hP.fixedPoint P,?_,?_⟩
  · intro t
    exact congrArg (fun w : ℝ →ᵇ ℂ × ℂ => w t) hP.fixedPoint_isFixedPt.symm
  · intro v hv
    apply hP.fixedPoint_unique
    apply BoundedContinuousFunction.ext
    intro t
    exact (hv t).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTailCalculus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Differentiation and translation of absolutely convergent backward tails. -/

open Set Filter MeasureTheory
namespace DefocusingNLS

theorem radial_tail_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E)
    (hf : Continuous f) (a t : ℝ) (hat : a < t)
    (hi : IntegrableOn f (Ioi a)) :
    HasDerivAt (fun r => ∫ s in Ioi r, f s) (-f t) t := by
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable a t) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_sub
      (∫ s in Ioi a, f s)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hat] with r hr
  have he := intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi hr.le))
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using he)

theorem radial_tail_translate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (t : ℝ) :
    (∫ u in Ioi (0 : ℝ), f (t+u)) = ∫ s in Ioi t, f s := by
  have he := integral_add_left_eq_self (μ := volume) (fun s => (Ioi t).indicator f s) t
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  convert he using 1
  all_goals try with_reducible_and_instances rfl
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    simp only [indicator_apply, mem_Ioi]
    split_ifs <;> simp_all
    linarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailRepresentation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Factoring the diagonal propagator out of the convergent backward integral. -/

open Set Filter MeasureTheory
namespace DefocusingNLS

noncomputable def radialExteriorPropagatorMap (t s : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    (radialExteriorPhase t s • ContinuousLinearMap.snd ℝ ℂ ℂ)

@[simp] theorem radialExteriorPropagatorMap_apply (t s : ℝ) (v : ℂ × ℂ) :
    radialExteriorPropagatorMap t s v=radialExteriorPropagator t s v := rfl

noncomputable def radialExteriorGauge (κ : ℝ) (g : ℝ → ℂ × ℂ) (s : ℝ) : ℂ × ℂ :=
  Real.exp (-κ*s) • radialExteriorPropagator 0 s (g s)

theorem radialExteriorGauge_continuous (κ : ℝ) (g : ℝ → ℂ × ℂ) (hg : Continuous g) :
    Continuous (radialExteriorGauge κ g) := by
  unfold radialExteriorGauge radialExteriorPropagator radialExteriorPhase
  fun_prop

theorem radialExteriorGauge_integrable (κ C a : ℝ) (hκ : 0 < κ)
    (g : ℝ → ℂ × ℂ) (hg : Continuous g) (hbound : ∀ s, ‖g s‖ ≤ C) :
    IntegrableOn (radialExteriorGauge κ g) (Ioi a) := by
  apply ((exp_neg_integrableOn_Ioi a hκ).mul_const C).mono'
    (radialExteriorGauge_continuous κ g hg).aestronglyMeasurable
  exact Eventually.of_forall (fun s => by
    simp only [radialExteriorGauge,norm_smul,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),radialExteriorPropagator_norm]
    exact mul_le_mul_of_nonneg_left (hbound s) (Real.exp_nonneg _))

theorem radialExteriorTailIntegral_representation (κ C t : ℝ) (hκ : 0 < κ)
    (g : ℝ → ℂ × ℂ) (hg : Continuous g) (hbound : ∀ s, ‖g s‖ ≤ C) :
    radialExteriorTailIntegral κ g t = -Real.exp (κ*t) •
      radialExteriorPropagator t 0 (∫ s in Ioi t, radialExteriorGauge κ g s) := by
  have hi := radialExteriorGauge_integrable κ C t hκ g hg hbound
  have he (u : ℝ) :
      Real.exp (-κ*u) • radialExteriorPropagator t (t+u) (g (t+u)) =
      Real.exp (κ*t) • radialExteriorPropagatorMap t 0 (radialExteriorGauge κ g (t+u)) := by
    simp only [radialExteriorGauge,ContinuousLinearMap.map_smul,
      radialExteriorPropagatorMap_apply,radialExteriorPropagator_comp,smul_smul]
    rw [← Real.exp_add]
    congr 2
    ring
  unfold radialExteriorTailIntegral
  simp_rw [he]
  rw [integral_smul,radial_tail_translate (fun s =>
    radialExteriorPropagatorMap t 0 (radialExteriorGauge κ g s)) t,
    (radialExteriorPropagatorMap t 0).integral_comp_comm hi]
  simp only [radialExteriorPropagatorMap_apply,neg_smul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward integral solves the weighted exterior differential equation. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radialExteriorPhase_hasDerivAt (t s : ℝ) :
    HasDerivAt (fun r => radialExteriorPhase r s)
      (-Complex.I*(Real.exp (2*t)/2 : ℝ)*radialExteriorPhase t s) t := by
  simpa only [radialExteriorPropagator, Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', mul_one] using! (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t
      (radialExteriorPropagator_hasDerivAt t s (0,1))

theorem radialExteriorPropagator_curve_hasDerivAt (t s : ℝ)
    (v : ℝ → ℂ × ℂ) (v' : ℂ × ℂ) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun r => radialExteriorPropagator r s (v r))
      (v'.1, -Complex.I*(Real.exp (2*t)/2 : ℝ)*
        (radialExteriorPropagator t s (v t)).2 + radialExteriorPhase t s*v'.2) t := by
  have hfst : HasDerivAt (fun r => (v r).1) v'.1 t :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hv
  have hsnd : HasDerivAt (fun r => (v r).2) v'.2 t :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hv
  have h := hfst.prodMk ((radialExteriorPhase_hasDerivAt t s).mul hsnd)
  refine h.congr_deriv (Eq.symm ?_)
  · apply Prod.ext
    · rfl
    · dsimp only [radialExteriorPropagator]
      ring

theorem radialExteriorTailIntegral_hasDerivAt (κ C t : ℝ) (hκ : 0 < κ)
    (g : ℝ → ℂ × ℂ) (hg : Continuous g) (hbound : ∀ s, ‖g s‖ ≤ C) :
    HasDerivAt (radialExteriorTailIntegral κ g)
      (κ • radialExteriorTailIntegral κ g t +
        (0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(radialExteriorTailIntegral κ g t).2) + g t) t := by
  let H : ℝ → ℂ × ℂ := fun r => ∫ s in Ioi r, radialExteriorGauge κ g s
  have hH : HasDerivAt H (-radialExteriorGauge κ g t) t :=
    radial_tail_hasDerivAt (radialExteriorGauge κ g)
      (radialExteriorGauge_continuous κ g hg) (t-1) t (by linarith)
      (radialExteriorGauge_integrable κ C (t-1) hκ g hg hbound)
  have hP := radialExteriorPropagator_curve_hasDerivAt t 0 H _ hH
  have he : HasDerivAt (fun r : ℝ => -Real.exp (κ*r)) (-Real.exp (κ*t)*κ) t := by
    simpa [mul_comm] using! (((hasDerivAt_id t).const_mul κ).exp).neg
  have h := he.smul hP
  have heq : radialExteriorTailIntegral κ g =
      fun r => -Real.exp (κ*r) • radialExteriorPropagator r 0 (H r) := by
    funext r
    exact radialExteriorTailIntegral_representation κ C r hκ g hg hbound
  rw [heq]
  apply h.congr_deriv
  have hc : Real.exp (κ*t)*Real.exp (-(κ*t))=1 := by
    rw [← Real.exp_add]
    simp
  have hcancel : -Real.exp (κ*t) •
      radialExteriorPropagator t 0 (-radialExteriorGauge κ g t) = g t := by
    change -Real.exp (κ*t) •
      radialExteriorPropagatorMap t 0 (-radialExteriorGauge κ g t) = g t
    simp only [radialExteriorGauge,map_neg,map_smul,radialExteriorPropagatorMap_apply,
      radialExteriorPropagator_comp,radialExteriorPropagator_self,smul_neg,
      smul_smul,neg_mul,hc,neg_smul,one_smul,neg_neg]
  have hc1 := congrArg Prod.fst hcancel
  have hc2 := congrArg Prod.snd hcancel
  apply Prod.ext
  · simp only [Prod.fst_add,radialExteriorPropagator,Prod.smul_mk] at hc1 ⊢
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg] at hc1 ⊢
    linear_combination hc1
  · simp only [Prod.snd_add,radialExteriorPropagator,Prod.smul_mk] at hc2 ⊢
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg] at hc2 ⊢
    linear_combination hc2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative existence for the actual backward weighted differential equation. -/

open Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExterior_fixedPoint_bound (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L)
    (hLκ : L < κ) (hC : 0 ≤ C)
    (N : ℝ → (ℂ × ℂ) → ℂ × ℂ) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : ℝ →ᵇ ℂ × ℂ)
    (hv : ∀ t, v t=radialExteriorTailIntegral κ (fun s => N s (v s)) t) :
    ‖v‖ ≤ C/(κ-L) := by
  have heq : v=radialExteriorPicard κ L C hκ hL N hN hN0 hLip v := by
    apply BoundedContinuousFunction.ext
    intro t
    exact hv t
  have hb := boundedRadialExteriorTail_norm κ hκ
    (boundedRadialExteriorSource L C hL N hN hN0 hLip v)
  change ‖radialExteriorPicard κ L C hκ hL N hN hN0 hLip v‖ ≤ _ at hb
  rw [← heq] at hb
  have hsource := boundedRadialExteriorSource_norm L C hL hC N hN hN0 hLip v
  have hh : κ*‖v‖ ≤ L*‖v‖+C := by
    have hh := (le_div_iff₀ hκ).mp (hb.trans
      (div_le_div_of_nonneg_right hsource hκ.le))
    nlinarith
  apply (le_div_iff₀ (sub_pos.mpr hLκ)).mpr
  nlinarith

theorem exists_radialExterior_weighted_ODE (κ L C : ℝ) (hκ : 0 < κ)
    (hL : 0 ≤ L) (hLκ : L < κ) (hC : 0 ≤ C)
    (N : ℝ → (ℂ × ℂ) → ℂ × ℂ) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖) :
    ∃ v : ℝ →ᵇ ℂ × ℂ, ‖v‖ ≤ C/(κ-L) ∧
      (∀ t, v t=radialExteriorTailIntegral κ (fun s => N s (v s)) t) ∧
      ∀ t, HasDerivAt (fun r => v r)
        (κ • v t + (0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v t).2) + N t (v t)) t := by
  obtain ⟨v,hv,_⟩ := existsUnique_radialExteriorTail κ L C hκ hL hLκ N hN hN0 hLip
  refine ⟨v,radialExterior_fixedPoint_bound κ L C hκ hL hLκ hC N hN hN0 hLip v hv,hv,?_⟩
  intro t
  let w := boundedRadialExteriorSource L C hL N hN hN0 hLip v
  have hd := radialExteriorTailIntegral_hasDerivAt κ ‖w‖ t hκ w w.continuous w.norm_coe_le_norm
  have heq : (fun r => v r)=radialExteriorTailIntegral κ w := funext hv
  rw [← heq] at hd
  exact hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialOddPowerBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Small polynomial nonlinearities on the subunit annulus used on the exterior. -/

namespace DefocusingNLS

open Filter

theorem radial_oddPower_lipschitz_tendsto (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun m : ℕ => (2*(m : ℝ)+1)*ρ^(2*m)) atTop (nhds 0) := by
  have hq : ρ^2 < 1 := pow_lt_one₀ hρ hρ1 (by decide : 2 ≠ 0)
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) hq
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 (sq_nonneg ρ) hq
  convert (h1.const_mul 2).add h0 using 1
  · funext m
    simp only [pow_one,← pow_mul]
    ring
  · ring_nf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorErrorField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The precise constant matrix and normalized nonlinear increment in the exterior error equation. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def radialExteriorErrorMatrix (ν : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).prod
    (-((2*ν+10) • ContinuousLinearMap.snd ℝ ℂ ℂ +
      (ν*(ν+10)) • ContinuousLinearMap.fst ℝ ℂ ℂ))

noncomputable def radialExteriorWeightedIncrement (κ : ℝ) (N : ℂ → ℂ)
    (f : ℝ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (κ*t) : ℂ)*(N (f t+(Real.exp (-κ*t) : ℂ)*z)-N (f t))

theorem radialExteriorWeightedIncrement_difference (κ L : ℝ)
    (N : ℂ → ℂ) (hLip : ∀ z w, ‖N z-N w‖ ≤ L*‖z-w‖)
    (f : ℝ → ℂ) (t : ℝ) (z w : ℂ) :
    ‖radialExteriorWeightedIncrement κ N f t z-
      radialExteriorWeightedIncrement κ N f t w‖ ≤ L*‖z-w‖ := by
  have he : Real.exp (κ*t)*Real.exp (-κ*t)=1 := by
    rw [← Real.exp_add]
    simp
  unfold radialExteriorWeightedIncrement
  rw [← mul_sub,sub_sub_sub_cancel_right,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (κ*t)*(L*‖f t+(Real.exp (-κ*t) : ℂ)*z-
        (f t+(Real.exp (-κ*t) : ℂ)*w)‖) :=
      mul_le_mul_of_nonneg_left (hLip _ _) (Real.exp_nonneg _)
    _ = L*‖z-w‖ := by
      rw [add_sub_add_left_eq_sub,← mul_sub,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      calc
        _ = (Real.exp (κ*t)*Real.exp (-κ*t))*(L*‖z-w‖) := by ring
        _ = _ := by rw [he,one_mul]

noncomputable def radialExteriorErrorField (κ : ℝ) (ν : ℂ) (N : ℂ → ℂ)
    (f : ℝ → ℂ) (r : ℝ →ᵇ ℂ × ℂ) (t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  radialExteriorErrorMatrix ν z + (0,radialExteriorWeightedIncrement κ N f t z.1) + r t

theorem radialExteriorErrorField_continuous (κ : ℝ) (ν : ℂ) (N : ℂ → ℂ)
    (hN : Continuous N) (f : ℝ → ℂ) (hf : Continuous f) (r : ℝ →ᵇ ℂ × ℂ) :
    Continuous (Function.uncurry (radialExteriorErrorField κ ν N f r)) := by
  unfold radialExteriorErrorField radialExteriorWeightedIncrement Function.uncurry
  fun_prop

theorem radialExteriorErrorField_zero (κ : ℝ) (ν : ℂ) (N : ℂ → ℂ)
    (f : ℝ → ℂ) (r : ℝ →ᵇ ℂ × ℂ) (t : ℝ) :
    radialExteriorErrorField κ ν N f r t 0=r t := by
  simp [radialExteriorErrorField,radialExteriorWeightedIncrement]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorNonlinearTail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exterior error equation with the actual odd-power polynomial on its unclipped region. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def radialExteriorCutoffRate (n : ℕ) (m : ℂ) (δ : ℝ) : ℝ :=
  2*(2*(n : ℝ)+1)*(‖m‖+2*δ)^(2*n)

theorem radialExteriorCutoffRate_nonneg (n : ℕ) (m : ℂ) (δ : ℝ) :
    0 ≤ radialExteriorCutoffRate n m δ := by
  unfold radialExteriorCutoffRate
  rw [pow_mul]
  positivity

theorem radialExteriorCutoffRate_tendsto (m : ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : ‖m‖+2*δ < 1) :
    Filter.Tendsto (fun n => radialExteriorCutoffRate n m δ) Filter.atTop (nhds 0) := by
  convert (radial_oddPower_lipschitz_tendsto (‖m‖+2*δ) (by positivity) hsmall).const_mul 2 using 1
  · funext n
    unfold radialExteriorCutoffRate
    ring
  · ring_nf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual bounded part of the rescaled two-channel spectral system. -/

namespace DefocusingNLS

noncomputable def circularFieldBound (νp νm η : ℂ) (m : ℕ) (M : ℝ) : ℝ :=
  1+‖2*νp+10‖+‖2*νm+10‖+‖νp*(νp+10)-η‖+‖νm*(νm+10)-η‖+
    (2*(m : ℝ)+1)*M^(2*m)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Returning a normalized circular spectral solution to the physical radial variable. -/

namespace DefocusingNLS

noncomputable def spectralPhysicalJet (ν : ℂ) (Y : ℝ → ℂ × ℂ) (r : ℝ) : ℂ × ℂ :=
  (Complex.exp (ν*(Real.log r : ℂ))*(Y (Real.log r)).1,
   Complex.exp (ν*(Real.log r : ℂ))/(r : ℂ)*
     (ν*(Y (Real.log r)).1+(Y (Real.log r)).2))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalCoupling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact recovery of the coupled physical spectral equation from its normalized system. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralPhysicalPair (νp νm : ℂ) (Y : ℝ → E₄) (r : ℝ) : E₄ :=
  (spectralPhysicalJet νp (fun t => (Y t).1) r,
   spectralPhysicalJet νm (fun t => (Y t).2) r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPenaltyLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The varying-vector step in the constrained pressure limit.

Uniformly bounded pressure operators may be tested on strongly convergent
vectors, using convergence of their quadratic forms on fixed vectors.
-/

open Filter Topology
namespace DefocusingNLS

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem spectral_quadratic_difference_bound (P : E →L[ℝ] E) (u v : E) :
    ‖inner ℝ (P u) u-inner ℝ (P v) v‖ ≤
      ‖P‖*‖u-v‖*(‖u‖+‖v‖) := by
  have he : inner ℝ (P u) u-inner ℝ (P v) v=
      inner ℝ (P (u-v)) u+inner ℝ (P v) (u-v) := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    ring
  rw [he]
  calc
    _ ≤ ‖inner ℝ (P (u-v)) u‖+‖inner ℝ (P v) (u-v)‖ := norm_add_le _ _
    _ ≤ ‖P (u-v)‖*‖u‖+‖P v‖*‖u-v‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ (‖P‖*‖u-v‖)*‖u‖+(‖P‖*‖v‖)*‖u-v‖ := by
      gcongr
      · exact P.le_opNorm _
      · exact P.le_opNorm _
    _ = _ := by ring

theorem spectral_quadratic_tendsto (P : ℕ → E →L[ℝ] E) (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ n, ‖P n‖ ≤ C) (u : ℕ → E) (v : E)
    (hu : Tendsto u atTop (𝓝 v)) (q : ℝ)
    (hq : Tendsto (fun n => inner ℝ (P n v) v) atTop (𝓝 q)) :
    Tendsto (fun n => inner ℝ (P n (u n)) (u n)) atTop (𝓝 q) := by
  obtain ⟨M,hM⟩ := hu.norm.isBoundedUnder_le
  have hdist : Tendsto (fun n => ‖u n-v‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hu.sub (tendsto_const_nhds (x := v))).norm
  have hb : Tendsto (fun n => C*‖u n-v‖*(M+‖v‖)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (tendsto_const_nhds.mul hdist).mul (tendsto_const_nhds (x := M+‖v‖))
  have hd : Tendsto
      (fun n => inner ℝ (P n (u n)) (u n)-inner ℝ (P n v) v) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [hM] with n hn
    apply (spectral_quadratic_difference_bound (P n) (u n) v).trans
    gcongr
    · exact hP n
    · exact hn
  simpa only [sub_add_cancel,zero_add] using hd.add hq

end
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialTraceIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An annular integral representation of the outer radial trace. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_radial_trace_identity (R : ℝ) (hR : 0 < R)
    (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ r ∈ Ioo (R/2) R, HasDerivAt f (g r) r) :
    (R/2 : ℝ) • f R=
      ∫ r in (R/2)..R, (f r+(r-R/2 : ℝ) • g r) := by
  let F := fun r : ℝ => (r-R/2 : ℝ) • f r
  have hc : Continuous F := (continuous_id.sub continuous_const).smul hf
  have hD (r : ℝ) (hr : r ∈ Ioo (R/2) R) :
      HasDerivAt F (f r+(r-R/2 : ℝ) • g r) r := by
    have h := ((hasDerivAt_id r).sub_const (R/2)).fun_smul (hfg r hr)
    simpa only [F,Pi.smul_apply,id_eq,one_smul,add_comm] using h
  have hsrc : Continuous (fun r => f r+(r-R/2 : ℝ) • g r) :=
    hf.add ((continuous_id.sub continuous_const).smul hg)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show R/2 ≤ R by linarith) hc.continuousOn hD (hsrc.intervalIntegrable _ _)
  have hhalf : R-R/2=R/2 := by ring
  simpa only [F,hhalf,sub_self,zero_smul,sub_zero] using he.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialCoreSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-harmonic energy pair and its closed constrained core domain. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem coreIndicator_measurable (l : ℝ) :
    Measurable ((Iic l).indicator (fun _ : ℝ => (1 : ℝ))) :=
  measurable_const.indicator measurableSet_Iic

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHilbertWeakSubsequence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Sequential weak compactness for the separable complex Hilbert form domain. -/

open Filter Topology Set
namespace DefocusingNLS

theorem spectralHilbert_weak_subsequence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → E) (M : ℝ) (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ v : E, ‖v‖ ≤ M ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ L : E →L[ℂ] ℂ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L v)) := by
  let R := InnerProductSpace.toDual ℂ E
  let w : ℕ → WeakDual ℂ E := fun n => (R (u n)).toWeakDual
  have hw (n : ℕ) : w n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 M := by
    change R (u n) ∈ Metric.closedBall 0 M
    simpa only [Metric.mem_closedBall,dist_zero_right,R.norm_map] using hu n
  obtain ⟨v',hv',φ,hφ,ht⟩ := (WeakDual.isSeqCompact_closedBall ℂ E 0 M) hw
  let v := R.symm v'.toStrongDual
  have hv : ‖v‖ ≤ M := by
    change ‖R.symm v'.toStrongDual‖ ≤ M
    rw [R.symm.norm_map]
    simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right] using hv'
  refine ⟨v,hv,φ,hφ,fun L => ?_⟩
  let x := R.symm L
  have hn (n : ℕ) : star (w (φ n) x)=L (u (φ n)) := by
    change (starRingEnd ℂ) (inner ℂ (u (φ n)) x)=L (u (φ n))
    rw [inner_conj_symm]
    exact InnerProductSpace.toDual_symm_apply
  have hvx : star (v' x)=L v := by
    have he : R v=v'.toStrongDual := R.apply_symm_apply _
    change star (v'.toStrongDual x)=L v
    rw [← he]
    change (starRingEnd ℂ) (inner ℂ v x)=L v
    rw [inner_conj_symm]
    exact InnerProductSpace.toDual_symm_apply
  have h := ((WeakDual.eval_continuous x).continuousAt.tendsto.comp ht).star
  simpa only [Function.comp_def,hn,hvx] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialPrimitiveKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted Volterra kernels for reconstructing a radial H¹ value from its derivative. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralPrimitiveKernelValue (R r s : ℝ) : ℂ :=
  (Icc r R).indicator (fun t : ℝ => ((t : ℂ)^11)⁻¹) s

theorem spectralPrimitiveKernelValue_bound (R r : ℝ) (hr : 0 < r) (s : ℝ) :
    ‖spectralPrimitiveKernelValue R r s‖ ≤ (r^11)⁻¹ := by
  by_cases hs : s ∈ Icc r R
  · rw [spectralPrimitiveKernelValue,indicator_of_mem hs,norm_inv,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr.trans_le hs.1)]
    exact inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le hs.1 _)
  · simp only [spectralPrimitiveKernelValue,indicator_of_notMem hs,norm_zero]
    positivity

theorem spectralPrimitiveKernelValue_measurable (R r : ℝ) :
    Measurable (spectralPrimitiveKernelValue R r) := by
  apply Measurable.indicator _ measurableSet_Icc
  fun_prop

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialObservation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compact volume-plus-boundary observation in a fixed spherical harmonic. -/

namespace DefocusingNLS

theorem compact_pair {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : E →L[ℂ] F) (g : E →L[ℂ] G) (hf : IsCompactOperator f) (hg : IsCompactOperator g) :
    IsCompactOperator (f.prod g) := by
  have h₁ := hf.clm_comp (ContinuousLinearMap.inl ℂ F G)
  have h₂ := hg.clm_comp (ContinuousLinearMap.inr ℂ F G)
  convert h₁.add h₂ using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  simp only [Function.comp_apply,Pi.add_apply,ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply,ContinuousLinearMap.prod_apply,Prod.mk_add_mk,add_zero,zero_add]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSmoothCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smooth cutoffs on Schwartz functions and their exact L² product identities. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

noncomputable def spectralSmoothCutoff (q : ℝ → ℝ) : 𝓢(ℝ,ℂ) →L[ℂ] 𝓢(ℝ,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun r => (q r : ℂ))

theorem spectralSmoothCutoff_apply (q : ℝ → ℝ) (hq : q.HasTemperateGrowth)
    (f : 𝓢(ℝ,ℂ)) (r : ℝ) : spectralSmoothCutoff q f r=(q r : ℂ)*f r := by
  have hqc : (fun r => (q r : ℂ)).HasTemperateGrowth := Function.Complex.hasTemperateGrowth_ofReal.comp hq
  rw [spectralSmoothCutoff,SchwartzMap.smulLeftCLM_apply_apply hqc]
  rfl

theorem spectralSmoothCutoff_derivative (q dq : ℝ → ℝ) (hq : q.HasTemperateGrowth)
    (hd : ∀ r, HasDerivAt q (dq r) r) (f : 𝓢(ℝ,ℂ)) (r : ℝ) :
    SchwartzMap.derivCLM ℂ ℂ (spectralSmoothCutoff q f) r=
      (dq r : ℂ)*f r+(q r : ℂ)*SchwartzMap.derivCLM ℂ ℂ f r := by
  have he : (spectralSmoothCutoff q f : ℝ → ℂ)=(fun s => (q s : ℂ)*f s) :=
    funext (spectralSmoothCutoff_apply q hq f)
  rw [SchwartzMap.derivCLM_apply,he,SchwartzMap.derivCLM_apply]
  exact ((hd r).ofReal_comp.mul (f.hasDerivAt r)).deriv

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCutoffProfile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smooth cutoffs with a fixed derivative bound after rescaling the collar. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralTransition_fderiv_zero (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) :
    fderiv ℝ Real.smoothTransition x=0 := by
  rcases not_and_or.mp hx with hx | hx
  · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge hx)] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    simpa using h.fderiv_eq (𝕜 := ℝ)
  · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (lt_of_not_ge hx)] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    simpa using h.fderiv_eq (𝕜 := ℝ)

theorem spectralTransition_fderiv_compact :
    HasCompactSupport (fderiv ℝ Real.smoothTransition) :=
  HasCompactSupport.intro isCompact_Icc spectralTransition_fderiv_zero

theorem spectralTransition_temperate : Real.smoothTransition.HasTemperateGrowth := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  apply Function.HasTemperateGrowth.of_fderiv
    (spectralTransition_fderiv_compact.hasTemperateGrowth
      (hs.fderiv_right (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)))
    (hs.differentiable (by simp)) (k := 0) (C := 1)
  intro x
  simpa only [pow_zero,mul_one,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg x)]
    using Real.smoothTransition.le_one x

theorem spectralTransition_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖deriv Real.smoothTransition x‖ ≤ C := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (fun x => ‖fderiv ℝ Real.smoothTransition x‖) :=
    (hs.fderiv_right (m := ∞) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).continuous.norm
  obtain ⟨x,hx⟩ := hc.exists_forall_ge_of_hasCompactSupport
    spectralTransition_fderiv_compact.norm
  refine ⟨‖fderiv ℝ Real.smoothTransition x‖,norm_nonneg _,fun y => ?_⟩
  calc
    ‖deriv Real.smoothTransition y‖ = ‖fderiv ℝ Real.smoothTransition y 1‖ := by
      rw [fderiv_eq_smul_deriv,one_smul]
    _ ≤ ‖fderiv ℝ Real.smoothTransition y‖ := by
      simpa using (fderiv ℝ Real.smoothTransition y).le_opNorm (1 : ℝ)
    _ ≤ _ := hx y

noncomputable def spectralCollarCutoff (l ε r : ℝ) : ℝ :=
  Real.smoothTransition ((r-l-ε)/ε)

noncomputable def spectralCollarCutoffDerivative (l ε r : ℝ) : ℝ :=
  deriv Real.smoothTransition ((r-l-ε)/ε)/ε

theorem spectralCollarCutoff_hasDerivAt (l ε r : ℝ) :
    HasDerivAt (spectralCollarCutoff l ε) (spectralCollarCutoffDerivative l ε r) r := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h := (hs.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) _).hasDerivAt.comp r
    (((hasDerivAt_id r).sub_const l).sub_const ε |>.div_const ε)
  change HasDerivAt (fun x => Real.smoothTransition ((x-l-ε)/ε))
    (deriv Real.smoothTransition ((r-l-ε)/ε)/ε) r
  simpa only [Function.comp_def,id_eq,div_eq_mul_inv,one_mul] using h

theorem spectralCollarCutoff_temperate (l ε : ℝ) :
    (spectralCollarCutoff l ε).HasTemperateGrowth := by
  have ha : (fun r : ℝ => (r-l-ε)*ε⁻¹).HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.id.sub (.const l)).sub (.const ε)).mul (.const ε⁻¹)
  change (fun r => Real.smoothTransition ((r-l-ε)/ε)).HasTemperateGrowth
  simpa only [Function.comp_def,div_eq_mul_inv] using
    spectralTransition_temperate.comp ha

theorem spectralCollarCutoff_zero (l ε r : ℝ) (hε : 0 < ε) (hr : r ≤ l+ε) :
    spectralCollarCutoff l ε r=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le

theorem spectralCollarCutoff_one (l ε r : ℝ) (hε : 0 < ε) (hr : l+2*ε ≤ r) :
    spectralCollarCutoff l ε r=1 := by
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ hε).2 (by linarith)

theorem spectralCollarCutoff_bounds (l ε r : ℝ) :
    0 ≤ spectralCollarCutoff l ε r ∧ spectralCollarCutoff l ε r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem spectralCollarCutoffDerivative_bound (C : ℝ)
    (hC : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ C) (l ε r : ℝ) (hε : 0 < ε) :
    ‖spectralCollarCutoffDerivative l ε r‖ ≤ C/ε := by
  simpa only [spectralCollarCutoffDerivative,norm_div,Real.norm_eq_abs,abs_of_pos hε]
    using div_le_div_of_nonneg_right (hC ((r-l-ε)/ε)) hε.le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCutoffWeights
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The explicit collar cutoffs as bounded coefficients of the harmonic form. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

noncomputable def spectralTransitionBound : ℝ := Classical.choose spectralTransition_deriv_bound

theorem spectralTransitionBound_deriv (r : ℝ) :
    ‖deriv Real.smoothTransition r‖ ≤ spectralTransitionBound :=
  (Classical.choose_spec spectralTransition_deriv_bound).2 r

theorem spectralCollarCutoffDerivative_continuous (l ε : ℝ) :
    Continuous (spectralCollarCutoffDerivative l ε) := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hd := hs.continuous_deriv_one
  exact (hd.comp ((continuous_id.sub continuous_const).sub continuous_const |>.div_const ε)).div_const ε

theorem spectralCollarCutoffDerivative_zero (l ε r : ℝ) (hε : 0 < ε)
    (hr : r ∉ Icc l (l+2*ε)) : spectralCollarCutoffDerivative l ε r=0 := by
  have hx : (r-l-ε)/ε ∉ Icc (0 : ℝ) 1 := by
    intro hx
    have h1 := (le_div_iff₀ hε).mp hx.1
    have h2 := (div_le_iff₀ hε).mp hx.2
    exact hr ⟨by linarith,by linarith⟩
  have h := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (spectralTransition_fderiv_zero _ hx)
  have hd : deriv Real.smoothTransition ((r-l-ε)/ε)=0 := by
    simpa only [fderiv_eq_smul_deriv,one_smul,zero_apply] using h
  simp only [spectralCollarCutoffDerivative,hd,zero_div]

theorem spectralCollarCutoff_tendsto_one (l r : ℝ) (hr : l < r) (ε : ℕ → ℝ)
    (he : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => spectralCollarCutoff l (ε n) r) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hε.eventually (Iio_mem_nhds (show (0 : ℝ) < (r-l)/2 by linarith))] with n hn
  exact (spectralCollarCutoff_one l (ε n) r (he n) (by linarith)).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialLocalEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local derivative energy controls radial increments across the cutoff collar. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem intervalMask_measurable (l r : ℝ) :
    Measurable ((Icc l r).indicator (fun _ : ℝ => (1 : ℝ))) :=
  measurable_const.indicator measurableSet_Icc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralL2Dominated
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Dominated pointwise convergence for the L² coordinates of the harmonic form. -/

open MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralL2_dominated_tendsto (μ : Measure ℝ) (v : ℕ → Lp ℂ 2 μ)
    (u : Lp ℂ 2 μ) (g : ℝ → ℝ) (hg : Integrable g μ)
    (hb : ∀ n, ∀ᵐ r ∂μ, ‖v n r-u r‖^2 ≤ g r)
    (hp : ∀ᵐ r ∂μ, Tendsto (fun n => v n r) atTop (𝓝 (u r))) :
    Tendsto v atTop (𝓝 u) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun r => ‖v n r-u r‖^2) μ :=
    ((Lp.aestronglyMeasurable (v n)).sub (Lp.aestronglyMeasurable u)).norm.pow 2
  have hp' : ∀ᵐ r ∂μ, Tendsto (fun n => ‖v n r-u r‖^2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hp] with r hr
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hr.sub_const (u r)).norm.pow 2
  have hb' (n : ℕ) : ∀ᵐ r ∂μ, ‖‖v n r-u r‖^2‖ ≤ g r := by
    filter_upwards [hb n] with r hr
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖v n r-u r‖)] using hr
  have hi : Tendsto (fun n => ∫ r, ‖v n r-u r‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence g hm hg hb' hp'
  have he (n : ℕ) : ‖v n-u‖^2=∫ r, ‖v n r-u r‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq]
    change (∫ r, inner ℝ ((v n-u) r) ((v n-u) r) ∂μ)=_
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v n) u] with r hr
    rw [hr,Pi.sub_apply,real_inner_self_eq_norm_sq]
  have hn : Tendsto (fun n => ‖v n-u‖^2) atTop (𝓝 0) := by
    simpa only [← he] using hi
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hn
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hroot

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialPrimitiveIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local unweighted integrability and the fundamental theorem for radial energy vectors. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem intervalKernel_cancel (l U r : ℝ) (hl : 0 < l) (hr : 0 ≤ r)
    (f : ℝ → ℂ) :
    (ENNReal.ofReal ((max r 0)^11)).toReal •
      (star (spectralPrimitiveKernelValue U l r)*f r)=(Icc l U).indicator f r := by
  rw [ENNReal.toReal_ofReal (by positivity),max_eq_left hr]
  by_cases hm : r ∈ Icc l U
  · have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (hl.trans_le hm.1).ne'
    simp only [spectralPrimitiveKernelValue,indicator_of_mem hm,map_inv₀,map_pow,
      Complex.star_def,Complex.conj_ofReal,Complex.real_smul,Complex.ofReal_pow]
    field_simp
  · simp [spectralPrimitiveKernelValue,hm]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoerciveRestriction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Restricting a coercive form and its input to a complete closed subspace. -/

open InnerProductSpace
namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def spectralRestrictedForm (B : E →L[ℝ] E →L[ℝ] ℝ) (S : Submodule ℝ E) :
    S →L[ℝ] S →L[ℝ] ℝ := B.bilinearComp S.subtypeL S.subtypeL

theorem spectralRestrictedForm_coercive (B : E →L[ℝ] E →L[ℝ] ℝ) (S : Submodule ℝ E)
    (c : ℝ) (hc : 0 < c) (hB : ∀ u, c*‖u‖^2 ≤ B u u) :
    IsCoercive (spectralRestrictedForm B S) := by
  refine ⟨c,hc,fun u => ?_⟩
  change c*‖(u : E)‖*‖(u : E)‖ ≤ B u u
  simpa only [pow_two,mul_assoc] using hB u

noncomputable def spectralRestrictedInput (S : Submodule ℝ E) :
    StrongDual ℝ E →L[ℝ] StrongDual ℝ S :=
  (ContinuousLinearMap.compL ℝ S E ℝ).flip S.subtypeL

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactWeak
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compact observations send bounded weakly null sequences to strongly null sequences. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralCompact_weakNull {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (hT : IsCompactOperator T)
    (u : ℕ → E) (M : ℝ) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => T (u n)) atTop (𝓝 0) := by
  have hc := hT.isCompact_closure_image_closedBall M
  apply hc.tendsto_nhds_of_unique_mapClusterPt
  · exact Filter.Eventually.of_forall (fun n => subset_closure
      ⟨u n,by simpa only [Metric.mem_closedBall,dist_zero_right] using hu n,rfl⟩)
  · intro g _hg hcluster
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro L
    have he : MapClusterPt (L g) atTop (fun n => L (T (u n))) :=
      hcluster.continuousAt_comp L.continuous.continuousAt
    have hz := hweak (L.comp T)
    exact eq_of_nhds_neBot (he.clusterPt.mono hz)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeakSubsequence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weak subsequences and compact observations for the real variational domain. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRealHilbert_weak_subsequence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → E) (M : ℝ) (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ v : E, ‖v‖ ≤ M ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L v)) := by
  let R := InnerProductSpace.toDual ℝ E
  let w : ℕ → WeakDual ℝ E := fun n => (R (u n)).toWeakDual
  have hw (n : ℕ) : w n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 M := by
    change R (u n) ∈ Metric.closedBall 0 M
    simpa only [Metric.mem_closedBall,dist_zero_right,R.norm_map] using hu n
  obtain ⟨v',hv',φ,hφ,ht⟩ := (WeakDual.isSeqCompact_closedBall ℝ E 0 M) hw
  let v := R.symm v'.toStrongDual
  have hv : ‖v‖ ≤ M := by
    change ‖R.symm v'.toStrongDual‖ ≤ M
    rw [R.symm.norm_map]
    simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right] using hv'
  refine ⟨v,hv,φ,hφ,fun L => ?_⟩
  let x := R.symm L
  have hn (n : ℕ) : w (φ n) x=L (u (φ n)) := by
    change inner ℝ (u (φ n)) x=L (u (φ n))
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hvx : v' x=L v := by
    have he : R v=v'.toStrongDual := R.apply_symm_apply _
    change v'.toStrongDual x=L v
    rw [← he]
    change inner ℝ v x=L v
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have h := (WeakDual.eval_continuous x).continuousAt.tendsto.comp ht
  simpa only [Function.comp_def,hn,hvx] using h

theorem spectralCompact_weakSequence {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (hT : IsCompactOperator T)
    (u : ℕ → E) (u₀ : E) (M : ℝ) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L u₀))) :
    Tendsto (fun n => T (u n)) atTop (𝓝 (T u₀)) := by
  have hb (n : ℕ) : ‖u n-u₀‖ ≤ M+‖u₀‖ :=
    (norm_sub_le _ _).trans (add_le_add (hu n) le_rfl)
  have hw (L : E →L[ℝ] ℝ) : Tendsto (fun n => L (u n-u₀)) atTop (𝓝 0) := by
    simpa only [map_sub,sub_self] using (hweak L).sub_const (L u₀)
  have h := spectralCompact_weakNull T hT (fun n => u n-u₀) (M+‖u₀‖) hb hw
  simpa only [map_sub,sub_add_cancel,zero_add] using h.add_const (T u₀)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDualWeakSubsequence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded sequences in the Hilbert dual have weakly convergent subsequences. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralRealHilbert_dual_weak_subsequence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (F : ℕ → StrongDual ℝ E) (M : ℝ) (hF : ∀ n, ‖F n‖ ≤ M) :
    ∃ F₀ : StrongDual ℝ E, ‖F₀‖ ≤ M ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ L : StrongDual ℝ E →L[ℝ] ℝ,
        Tendsto (fun n => L (F (φ n))) atTop (𝓝 (L F₀)) := by
  let A := InnerProductSpace.toDual ℝ E
  have hb (n : ℕ) : ‖A.symm (F n)‖ ≤ M := (A.symm.norm_map _).le.trans (hF n)
  obtain ⟨u,hu,φ,hφ,ht⟩ := spectralRealHilbert_weak_subsequence (fun n => A.symm (F n)) M hb
  refine ⟨A u,(A.norm_map u).le.trans hu,φ,hφ,fun L => ?_⟩
  have h := ht (L.comp A.toContinuousLinearEquiv.toContinuousLinearMap)
  simpa only [ContinuousLinearMap.comp_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,A.apply_symm_apply] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOperatorNormCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weak subsequence criterion for convergence in operator norm. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralOperatorNorm_criterion {E Z : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : ℕ → E →L[ℝ] Z) (T₀ : E →L[ℝ] Z)
    (hsub : ∀ u : ℕ → E, (∀ n, ‖u n‖ ≤ 1) →
      ∃ v : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L v)))
    (hseq : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∀ u : ℕ → E, ∀ v : E,
      (∀ n, ‖u n‖ ≤ 1) →
      (∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L v))) →
      Tendsto (fun n => T (ns n) (u n)) atTop (𝓝 (T₀ v)))
    (hconst : ∀ u : ℕ → E, ∀ v : E, (∀ n, ‖u n‖ ≤ 1) →
      (∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L v))) →
      Tendsto (fun n => T₀ (u n)) atTop (𝓝 (T₀ v))) :
    Tendsto T atTop (𝓝 T₀) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hn
  have hf : ∃ᶠ n in atTop, ε ≤ dist (T n) T₀ := by
    simpa only [Filter.Frequently,not_le,not_lt] using hn
  obtain ⟨ns,hns,hbad⟩ := exists_seq_forall_of_frequently hf
  have hx (n : ℕ) : ∃ u : E, ‖u‖ ≤ 1 ∧ ε/2 < ‖(T (ns n)-T₀) u‖ := by
    let A := T (ns n)-T₀
    have ha : ε/2 < ‖A‖ := (half_lt_self hε).trans_le
      (by simpa only [dist_eq_norm] using hbad n)
    obtain ⟨u,hu⟩ := A.exists_mul_lt_of_lt_opNorm (half_pos hε).le ha
    have hu0 : ‖u‖ ≠ 0 := by
      intro hz
      have hz' := norm_image_of_norm_eq_zero A A.continuous hz
      rw [hz,hz',mul_zero] at hu
      exact lt_irrefl _ hu
    have hup : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    refine ⟨‖u‖⁻¹ • u,?_,?_⟩
    · simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ hu0,le_refl]
    · simpa only [map_smul,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),div_eq_inv_mul] using
        (lt_div_iff₀ hup).2 hu
  choose u hu hTu using hx
  obtain ⟨v,φ,hφ,hw⟩ := hsub u (fun n => hu n)
  have h₁ := hseq (ns ∘ φ) (hns.comp hφ.tendsto_atTop) (u ∘ φ) v
    (fun n => hu (φ n)) hw
  have h₂ := hconst (u ∘ φ) v (fun n => hu (φ n)) hw
  have hd : Tendsto (fun n => ‖(T (ns (φ n))-T₀) (u (φ n))‖) atTop (𝓝 0) := by
    simpa only [sub_apply,Function.comp_def,sub_self,norm_zero] using
      (h₁.sub h₂).norm
  obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds (half_pos hε))).exists
  exact (not_lt_of_ge (hTu (φ n)).le) hn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralObservedComplexLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complex observation operators for the compact-pencil construction. -/

open Set Filter Topology InnerProductSpace
namespace DefocusingNLS

noncomputable def spectralComplexLimit
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    (T : ℕ → E →L[ℂ] F) (T₀ : E →L[ℝ] F)
    (hT : ∀ u, Tendsto (fun n => T n u) atTop (𝓝 (T₀ u))) : E →L[ℂ] F where
  toFun := T₀
  map_add' := T₀.map_add
  map_smul' := by
    intro c u
    apply tendsto_nhds_unique (hT (c • u))
    simpa only [map_smul,RingHom.id_apply] using (hT u).const_smul c
  cont := T₀.continuous

noncomputable def spectralRealRiesz (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : E →L[ℝ] StrongDual ℝ E :=
  (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap

theorem spectralRieszObservation_pointwise {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : ℕ → StrongDual ℝ E →L[ℝ] Z) (T₀ : StrongDual ℝ E →L[ℝ] Z)
    (hT : Tendsto T atTop (𝓝 T₀)) (u : E) :
    Tendsto (fun n => T n (toDual ℝ E u)) atTop (𝓝 (T₀ (toDual ℝ E u))) :=
  (ContinuousLinearMap.apply ℝ Z (toDual ℝ E u)).continuous.continuousAt.tendsto.comp hT

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing Robin operator obtained from two value/derivative columns.
Only the nonzero value determinant is needed for the local construction. -/

open Filter Topology
namespace DefocusingNLS

noncomputable def spectralTwoColumns (u v : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight u+
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight v

noncomputable def spectralValueDet (u v : ℂ × ℂ) : ℂ := u.1*v.2-u.2*v.1

noncomputable def spectralValueInverse (u v : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (spectralValueDet u v)⁻¹ • spectralTwoColumns (v.2,-u.2) (-v.1,u.1)

noncomputable def spectralRobinOperator (u v du dv : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (spectralTwoColumns du dv).comp (spectralValueInverse u v)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialDefect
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

noncomputable def homogeneousRadialDamping (r : ℝ) : End :=
  spectralTwoColumns (11 / (r : ℂ) + Complex.I * r / 2, 0)
    (0, 11 / (r : ℂ) - Complex.I * r / 2)

noncomputable def homogeneousRadialDefect (A : ℝ → End) (u v : ℝ → V) (r : ℝ) : V :=
  v r - A r (u r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDefectEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A power lower bound for a nonzero transverse radial defect

The large imaginary diagonal in the radial equation does not enter this
energy estimate. An integrable `O(r⁻³)` perturbation only changes the
positive lower-bound constant, not the radial power.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

noncomputable def homogeneousPairEnergy (w : V) : ℝ :=
  Complex.normSq w.1 + Complex.normSq w.2

noncomputable def homogeneousPairReal (u v : V) : ℝ :=
  (star u.1 * v.1 + star u.2 * v.2).re

noncomputable def homogeneousDefectWeight (d M r : ℝ) : ℝ :=
  Real.exp (2 * d * Real.log r - 2 * M / r ^ 2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEulerRecurrence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact finite recurrence for high physical radial derivatives

In logarithmic radius the falling Euler derivatives are represented by two
operator rows. This is an identity for the original second-order equation,
not an asymptotic ansatz for a fast solution.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

noncomputable def homogeneousEulerDeriv (F : ℝ → V) : ℕ → ℝ → V
  | 0 => F
  | n + 1 => fun t => deriv (homogeneousEulerDeriv F n) t -
      (n : ℝ) • homogeneousEulerDeriv F n t

noncomputable def homogeneousEulerRows (B C : ℝ → End) : ℕ → (ℝ → End) × (ℝ → End)
  | 0 => (fun _ => 1, fun _ => 0)
  | n + 1 =>
      let S := (homogeneousEulerRows B C n).1
      let T := (homogeneousEulerRows B C n).2
      (fun t => deriv S t - (n : ℝ) • S t - T t * C t,
       fun t => S t + deriv T t - (n : ℝ) • T t - T t * B t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEulerBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Leading high-derivative row of the radial spectral equation

The original logarithmic damping is an exponential diagonal plus a bounded
matrix. Repeated falling-Euler differentiation produces its powers as the
leading velocity coefficient. The remaining coefficient is two powers of
radius smaller; this is an operator statement for both channels together.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

noncomputable def homogeneousEulerLeading (D : End) (n : ℕ) (t : ℝ) : End :=
  Real.exp (2 * (n : ℝ) * t) • (-D) ^ n

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFiniteRankResolvent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The finite-rank resolvent formula

The time-step decomposition reduces invertibility to the finite-dimensional
factor. This algebraic identity is used with the actual finite-rank factor;
it makes no spectral or evolution assumption.
-/

namespace DefocusingNLS

section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

noncomputable def finiteRankResolvent (R : E →L[𝕜] E) (U : F →L[𝕜] E)
    (V : E →L[𝕜] F) (W : F →L[𝕜] F) : E →L[𝕜] E :=
  R + R.comp (U.comp (W.comp (V.comp R)))

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFiniteRankFactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Canonical finite-dimensional factor of the actual finite-rank remainder

The factor space is the range of the remainder already constructed from
the evolution. No auxiliary factorization or spectral hypothesis is needed.
-/

open Filter Topology Bornology

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

noncomputable def finiteRankRangeMap (K : E →L[ℂ] E) :
    E →L[ℂ] LinearMap.range K.toLinearMap :=
  K.codRestrict (LinearMap.range K.toLinearMap) (fun x => ⟨x, rfl⟩)

noncomputable def finiteRankSchurDet (B K : E →L[ℂ] E) (z : ℂ) : ℂ :=
  (ContinuousLinearMap.id ℂ (LinearMap.range K.toLinearMap) -
    (finiteRankRangeMap K).comp
      ((resolvent B z).comp (LinearMap.range K.toLinearMap).subtypeL)).det

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFrequencySplit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A concrete low/high frequency splitting on the Schwartz domain

The low cutoff equals one up to R and vanishes beyond 2R. Its complement
does not increase any homogeneous Fourier energy.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousFrequencyBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : E) where
  rIn := R
  rOut := 2 * R
  rIn_pos := hR
  rIn_lt_rOut := by linarith

noncomputable def homogeneousFrequencyCutoff (R : ℝ) (hR : 0 < R) : 𝓢(E, ℂ) :=
  ((homogeneousFrequencyBump R hR).hasCompactSupport.comp_left
    (g := Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (homogeneousFrequencyBump R hR).contDiff)

@[simp] theorem homogeneousFrequencyCutoff_apply (R : ℝ) (hR : 0 < R) (ξ : E) :
    homogeneousFrequencyCutoff R hR ξ = ((homogeneousFrequencyBump R hR) ξ : ℂ) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDerivativeInterpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A short-interval derivative estimate used to differentiate outgoing remainders. -/

open Set
namespace DefocusingNLS

theorem radial_derivative_interpolation (f : ℝ → ℂ) (t h A B : ℝ)
    (hh : 0 < h) (hB : 0 ≤ B)
    (hf : ∀ s ∈ Icc t (t+h), DifferentiableAt ℝ f s)
    (hdf : ∀ s ∈ Icc t (t+h), DifferentiableAt ℝ (deriv f) s)
    (hA : ∀ s ∈ Icc t (t+h), ‖f s‖ ≤ A)
    (hdd : ∀ s ∈ Icc t (t+h), ‖deriv (deriv f) s‖ ≤ B) :
    ‖deriv f t‖ ≤ 2*A/h+B*h := by
  have ht : t ∈ Icc t (t+h) := ⟨le_rfl,by linarith⟩
  have hth : t+h ∈ Icc t (t+h) := ⟨by linarith,le_rfl⟩
  have hLip (s : ℝ) (hs : s ∈ Icc t (t+h)) :
      ‖deriv f s-deriv f t‖ ≤ B*h := by
    have hb := Convex.norm_image_sub_le_of_norm_deriv_le hdf hdd
      (convex_Icc t (t+h)) ht hs
    have hn : ‖s-t‖ ≤ h := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]
    exact hb.trans (mul_le_mul_of_nonneg_left hn hB)
  let g : ℝ → ℂ := fun s => f s-f t-((s-t : ℝ) : ℂ)*deriv f t
  have hg (s : ℝ) (hs : s ∈ Icc t (t+h)) :
      HasDerivAt g (deriv f s-deriv f t) s := by
    have hh := ((hf s hs).hasDerivAt.sub_const (f t)).sub
      (((hasDerivAt_id s).sub_const t).ofReal_comp.mul_const (deriv f t))
    convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (simp [g,funext_iff])
  have hrem := (convex_Icc t (t+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hg s hs).hasDerivWithinAt) hLip ht hth
  have hgnorm : ‖g (t+h)‖ ≤ B*h^2 := by
    simpa only [g,sub_self,Complex.ofReal_zero,zero_mul,sub_zero,add_sub_cancel_left,
      Real.norm_eq_abs,abs_of_pos hh,mul_assoc,pow_two] using hrem
  have hidentity : (h : ℂ)*deriv f t=f (t+h)-f t-g (t+h) := by
    dsimp [g]
    push_cast
    ring
  have hbound : h*‖deriv f t‖ ≤ 2*A+B*h^2 := by
    calc
      h*‖deriv f t‖ = ‖(h : ℂ)*deriv f t‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      _ = ‖f (t+h)-f t-g (t+h)‖ := congrArg norm hidentity
      _ ≤ ‖f (t+h)‖+‖f t‖+‖g (t+h)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))
      _ ≤ A+A+B*h^2 := add_le_add (add_le_add (hA _ hth) (hA _ ht)) hgnorm
      _ = _ := by ring
  have hcancel : (2*A/h)*h=2*A := div_mul_cancel₀ _ hh.ne'
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExponentialInterpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Differentiating a rapidly decaying remainder using only a coarse second derivative. -/

open Set
namespace DefocusingNLS

theorem radial_derivative_exp_interpolation (f : ℝ → ℂ) (T A B C N t : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (ht : T ≤ t) (ht0 : 0 ≤ t)
    (hf : ∀ s, T ≤ s → DifferentiableAt ℝ f s)
    (hdf : ∀ s, T ≤ s → DifferentiableAt ℝ (deriv f) s)
    (hb0 : ∀ s, T ≤ s → ‖f s‖ ≤ A*Real.exp (-(2*N+C)*s))
    (hb2 : ∀ s, T ≤ s → ‖deriv (deriv f) s‖ ≤ B*Real.exp (C*s)) :
    ‖deriv f t‖ ≤ (2*A+B*Real.exp C)*Real.exp (-N*t) := by
  let h := Real.exp (-(N+C)*t)
  have hh : 0 < h := Real.exp_pos _
  have hh1 : h ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hb0' : ∀ s ∈ Icc t (t+h), ‖f s‖ ≤ A*Real.exp (-(2*N+C)*t) := by
    intro s hs
    apply (hb0 s (ht.trans hs.1)).trans
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.exp_le_exp.mpr
    nlinarith [hs.1]
  have hb2' : ∀ s ∈ Icc t (t+h), ‖deriv (deriv f) s‖ ≤ B*Real.exp (C*(t+1)) := by
    intro s hs
    apply (hb2 s (ht.trans hs.1)).trans
    apply mul_le_mul_of_nonneg_left _ hB
    apply Real.exp_le_exp.mpr
    nlinarith [hs.2]
  have hd := radial_derivative_interpolation f t h
    (A*Real.exp (-(2*N+C)*t)) (B*Real.exp (C*(t+1))) hh (by positivity)
    (fun s hs => hf s (ht.trans hs.1)) (fun s hs => hdf s (ht.trans hs.1)) hb0' hb2'
  have he1 : Real.exp (-(2*N+C)*t)/h=Real.exp (-N*t) := by
    dsimp only [h]
    rw [← Real.exp_sub]
    congr 1
    ring
  have he2 : Real.exp (C*(t+1))*h=Real.exp C*Real.exp (-N*t) := by
    dsimp only [h]
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  apply hd.trans_eq
  calc
    2*(A*Real.exp (-(2*N+C)*t))/h+B*Real.exp (C*(t+1))*h =
        2*A*(Real.exp (-(2*N+C)*t)/h)+B*(Real.exp (C*(t+1))*h) := by ring
    _ = _ := by rw [he1,he2]; ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorBoundedExpansion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded extensions of the finite exterior expansion and its normalized residual. -/

open Set Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def radialExteriorClampedVariable (t : ℝ) : ℝ :=
  Real.exp (-2*max t 0)

theorem radialExteriorClampedVariable_mem (t : ℝ) :
    radialExteriorClampedVariable t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le,?_⟩
  apply Real.exp_le_one_iff.mpr
  nlinarith [le_max_right t 0]

noncomputable def boundedRadialPolynomial (P : ℂ[X]) : ℝ →ᵇ ℂ := by
  classical
  have hc : Continuous (fun x : ℝ => P.eval (x : ℂ)) := by fun_prop
  have hb := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hc.continuousOn
  exact BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => P.eval (radialExteriorClampedVariable t : ℂ))
    (by unfold radialExteriorClampedVariable; fun_prop) (Classical.choose hb)
    (fun t => Classical.choose_spec hb _ (radialExteriorClampedVariable_mem t))

theorem boundedRadialPolynomial_apply (P : ℂ[X]) (t : ℝ) :
    boundedRadialPolynomial P t=P.eval (radialExteriorClampedVariable t : ℂ) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorCoefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The explicit triangular recurrence for the exterior coefficients. -/

open Polynomial
namespace DefocusingNLS

noncomputable def radialFreeExpansion (ν m : ℂ) : ℕ → ℂ[X]
  | 0 => C m
  | j+1 => let P := radialFreeExpansion ν m j
    P+monomial (j+1) ((ν-2*(j : ℂ))*(ν+10-2*(j : ℂ))*P.coeff j /
      (Complex.I*(j+1 : ℕ)))

theorem radialFreeExpansion_constant (ν m : ℂ) (j : ℕ) :
    (radialFreeExpansion ν m j).coeff 0=m := by
  induction j with
  | zero => simp [radialFreeExpansion]
  | succ j ih => simp [radialFreeExpansion,ih]

theorem radialFreeExpansion_degree (ν m : ℂ) (j : ℕ) :
    (radialFreeExpansion ν m j).natDegree ≤ j := by
  induction j with
  | zero => simp [radialFreeExpansion]
  | succ j ih =>
    exact (natDegree_add_le _ _).trans (max_le (ih.trans (Nat.le_succ j))
      (natDegree_monomial_le _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolynomialCircleBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coefficient bounds for the nonlinear expansion from a fixed small circle. -/

open Polynomial Set Filter
namespace DefocusingNLS

theorem radialPolynomial_coefficient_bound (P : ℂ[X]) (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖ ≤ C) (k : ℕ) : ‖P.coeff k‖ ≤ C := by
  have hs : ‖P.coeff k‖^2 ≤ ∑ i ∈ P.support, ‖P.coeff i‖^2 := by
    by_cases hk : k ∈ P.support
    · exact Finset.single_le_sum (fun i _ => sq_nonneg ‖P.coeff i‖) hk
    · simp only [mem_support_iff,not_not] at hk
      simp only [hk,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  rw [P.sum_sq_norm_coeff_eq_circleAverage] at hs
  have hi : CircleIntegrable (fun z : ℂ => ‖P.eval z‖^2) 0 1 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    fun_prop
  have hb := Real.circleAverage_mono_on_of_le_circle hi (a := C^2) (fun z hz => by
    have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
    exact pow_le_pow_left₀ (norm_nonneg _) (hP z hz1) 2)
  nlinarith [norm_nonneg (P.coeff k)]

theorem radialPolynomial_coefficient_scaled_bound (P : ℂ[X]) (ε C : ℝ)
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hP : ∀ z : ℂ, ‖z‖=ε → ‖P.eval z‖ ≤ C) (k : ℕ) :
    ‖P.coeff k‖*ε^k ≤ C := by
  have hQ : ∀ z : ℂ, ‖z‖=1 → ‖(P.comp (Polynomial.C (ε : ℂ)*X)).eval z‖ ≤ C := by
    intro z hz
    simp only [eval_comp,eval_mul,eval_C,eval_X]
    apply hP
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hε,hz,mul_one]
  have hb := radialPolynomial_coefficient_bound (P.comp (Polynomial.C (ε : ℂ)*X)) C hC hQ k
  simpa only [comp_C_mul_X_coeff,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hε] using hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolynomialNeighborhood
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A common subunit neighborhood for bounded finite-degree exterior expansions. -/

open Polynomial Set
namespace DefocusingNLS

theorem radialPolynomial_eval_near_constant (P : ℂ[X]) (d : ℕ) (hd : P.natDegree ≤ d)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ k, k ≤ d → ‖P.coeff k‖ ≤ B)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖P.eval z-P.coeff 0‖ ≤ (d : ℝ)*B*‖z‖ := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd) z,Finset.sum_range_succ']
  simp only [pow_zero,mul_one,add_sub_cancel_right]
  calc
    _ ≤ ∑ k ∈ Finset.range d, ‖P.coeff (k+1)*z^(k+1)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range d, B*‖z‖ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul,norm_pow,pow_succ]
      have hp : ‖z‖^k ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
      have hc := hb (k+1) (by have := Finset.mem_range.mp hk; omega)
      calc
        _ ≤ B*(1*‖z‖) := by gcongr
        _ = _ := by ring
    _ = _ := by simp [mul_assoc]

theorem exists_radialPolynomial_subunit_circle (d : ℕ) (B ρ₀ ρ₁ : ℝ)
    (hB : 0 ≤ B) (hρ : ρ₀ < ρ₁) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ P : ℂ[X], P.natDegree ≤ d →
      ‖P.coeff 0‖ ≤ ρ₀ → (∀ k, k ≤ d → ‖P.coeff k‖ ≤ B) →
      ∀ z : ℂ, ‖z‖ ≤ ε → ‖P.eval z‖ ≤ ρ₁ := by
  let D : ℝ := (d : ℝ)*B
  have hD : 0 ≤ D := by dsimp [D] <;> positivity
  let ε : ℝ := min 1 ((ρ₁-ρ₀)/(2*(1+D)))
  have he : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hρ) (by positivity))
  have he1 : ε ≤ 1 := min_le_left _ _
  have he2 : ε*(2*(1+D)) ≤ ρ₁-ρ₀ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨ε,he,he1,?_⟩
  intro P hdeg hzero hcoeff z hz
  have hp := radialPolynomial_eval_near_constant P d hdeg B hB hcoeff z (hz.trans he1)
  have hn := norm_le_norm_sub_add (P.eval z) (P.coeff 0)
  have hDE := mul_le_mul_of_nonneg_left hz hD
  change D*‖z‖ ≤ D*ε at hDE
  change ‖P.eval z-P.coeff 0‖ ≤ D*‖z‖ at hp
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolynomialPowerLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed coefficients of the odd power vanish for subunit polynomial limits. -/

open Polynomial Set Filter
namespace DefocusingNLS

theorem radialPolynomial_coefficients_eventually_bounded
    (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d : ℕ)
    (hP : ∀ k, k ≤ d → Tendsto (fun n => (P n).coeff k) atTop (nhds (Q.coeff k))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ k, k ≤ d → ‖(P n).coeff k‖ ≤ B := by
  let B : ℝ := 1+∑ k ∈ Finset.range (d+1), ‖Q.coeff k‖
  have hB : 0 ≤ B := by dsimp [B] <;> positivity
  refine ⟨B,hB,?_⟩
  have he : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (d+1),
      ‖(P n).coeff k‖ < ‖Q.coeff k‖+1 := by
    apply (eventually_all_finset _).mpr
    intro k hk
    exact (hP k (by have := Finset.mem_range.mp hk; omega)).norm.eventually
      (gt_mem_nhds (by linarith))
  filter_upwards [he] with n hn k hk
  have hmem : k ∈ Finset.range (d+1) := Finset.mem_range.mpr (by omega)
  have hsum : ‖Q.coeff k‖ ≤ ∑ i ∈ Finset.range (d+1), ‖Q.coeff i‖ :=
    Finset.single_le_sum (fun i _ => norm_nonneg _) hmem
  dsimp [B]
  linarith [hn k hmem]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolynomialUniform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform evaluation and division bounds for the finite exterior expansions. -/

open Polynomial Set Filter
namespace DefocusingNLS

theorem radialPolynomial_eval_sum_bound (P : ℂ[X]) (d : ℕ) (hd : P.natDegree ≤ d)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖P.eval z‖ ≤ ∑ k ∈ Finset.range (d+1), ‖P.coeff k‖ := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd) z]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

theorem radialPolynomial_eval_difference_bound (P Q : ℂ[X]) (d : ℕ)
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖P.eval z-Q.eval z‖ ≤ ∑ k ∈ Finset.range (d+1), ‖P.coeff k-Q.coeff k‖ := by
  simpa only [eval_sub,coeff_sub] using
    radialPolynomial_eval_sum_bound (P-Q) d ((natDegree_sub_le _ _).trans (max_le hP hQ)) z hz

theorem radialPolynomial_eval_tendstoUniformly (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d : ℕ)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hP : ∀ k, k ≤ d → Tendsto (fun n => (P n).coeff k) atTop (nhds (Q.coeff k))) :
    TendstoUniformlyOn (fun n z => (P n).eval z) (fun z => Q.eval z) atTop
      (Metric.closedBall (0 : ℂ) 1) := by
  have hs : Tendsto (fun n => ∑ k ∈ Finset.range (d+1), ‖(P n).coeff k-Q.coeff k‖)
      atTop (nhds 0) := by
    convert tendsto_finsetSum (Finset.range (d+1)) (fun k hk =>
      ((hP k (by have := Finset.mem_range.mp hk; omega)).sub tendsto_const_nhds).norm) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hdeg,hs.eventually (gt_mem_nhds hε)] with n hn he z hz
  rw [dist_comm,dist_eq_norm]
  exact (radialPolynomial_eval_difference_bound (P n) Q d hn hQ z
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)).trans_lt he

theorem radialPolynomial_eval_le_of_circle (P : ℂ[X]) (ε C : ℝ) (hε : 0 < ε)
    (hP : ∀ z : ℂ, ‖z‖=ε → ‖P.eval z‖ ≤ C) (z : ℂ) (hz : ‖z‖ ≤ ε) :
    ‖P.eval z‖ ≤ C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => P.eval z)
    (U := Metric.ball (0 : ℂ) ε)
    Metric.isBounded_ball P.differentiable.diffContOnCl
  · intro w hw
    apply hP
    simpa only [Metric.mem_sphere,dist_zero_right] using Metric.frontier_ball_subset_sphere hw
  · rw [closure_ball (0 : ℂ) hε.ne']
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz

theorem radialPolynomial_quotient_bound (P Q : ℂ[X]) (j : ℕ) (hPQ : P=X^j*Q)
    (ε C : ℝ) (hε : 0 < ε) (hP : ∀ z : ℂ, ‖z‖=ε → ‖P.eval z‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ ≤ ε) : ‖Q.eval z‖ ≤ C/ε^j := by
  apply radialPolynomial_eval_le_of_circle Q ε (C/ε^j) hε _ z hz
  intro w hw
  have hb := hP w hw
  rw [hPQ,eval_mul,eval_pow,eval_X,norm_mul,norm_pow,hw] at hb
  exact (le_div_iff₀ (pow_pos hε j)).mpr (by nlinarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTerminalUniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Backward uniqueness from a decay rate exceeding the bounded ODE coefficient. -/

open Set Filter
namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_le_backward_gronwall (f f' : ℝ → E) (B T t s : ℝ)
    (hf : ContinuousOn f (Ici T))
    (hd : ∀ r, T ≤ r → HasDerivAt f (f' r) r)
    (hb : ∀ r, T ≤ r → ‖f' r‖ ≤ B*‖f r‖)
    (ht : T ≤ t) (hs : t ≤ s) :
    ‖f t‖ ≤ ‖f s‖*Real.exp (B*(s-t)) := by
  let g : ℝ → E := fun u => f (s-u)
  let g' : ℝ → E := fun u => -(f' (s-u))
  have hc : ContinuousOn g (Icc 0 (s-t)) :=
    hf.comp (continuous_const.sub continuous_id).continuousOn
      (fun u hu => by change T ≤ s-u; have := hu.2; linarith)
  have hder : ∀ u ∈ Ico 0 (s-t), HasDerivWithinAt g (g' u) (Ici u) u := by
    intro u hu
    have hr : T ≤ s-u := by have := hu.2; linarith
    have h := (hd (s-u) hr).scomp u ((hasDerivAt_id u).const_sub s)
    simpa only [g,g',neg_one_smul] using! h.hasDerivWithinAt
  have hbound : ∀ u ∈ Ico 0 (s-t), ‖g' u‖ ≤ B*‖g u‖+0 := by
    intro u hu
    dsimp [g,g']
    rw [norm_neg,add_zero]
    apply hb
    have := hu.2
    linarith
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hder
    (show ‖g 0‖ ≤ ‖f s‖ by simp [g]) hbound (s-t) ⟨by linarith,le_rfl⟩
  have he : gronwallBound ‖f s‖ B 0 (s-t)=‖f s‖*Real.exp (B*(s-t)) := by
    by_cases hB : B=0 <;> simp [gronwallBound,hB]
  simpa only [g,sub_sub_cancel,sub_zero,he] using h

theorem eq_zero_of_fast_exponential_decay (f f' : ℝ → E) (B κ C T : ℝ)
    (hf : ContinuousOn f (Ici T))
    (hd : ∀ r, T ≤ r → HasDerivAt f (f' r) r)
    (hb : ∀ r, T ≤ r → ‖f' r‖ ≤ B*‖f r‖)
    (hdec : ∀ r, T ≤ r → ‖f r‖ ≤ C*Real.exp (-κ*r))
    (hκ : B < κ) (t : ℝ) (ht : T ≤ t) : f t=0 := by
  have hlim : Tendsto (fun s : ℝ => C*Real.exp (-B*t)*Real.exp (-(κ-B)*s))
      atTop (nhds 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr hκ))
    have he : Tendsto (fun s : ℝ => Real.exp (-(κ-B)*s)) atTop (nhds 0) := by
      convert h using 1
      all_goals try with_reducible_and_instances rfl
      funext s
      congr 1
      dsimp
      ring
    simpa only [mul_zero] using he.const_mul (C*Real.exp (-B*t))
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop t] with s hs
  calc
    ‖f t‖ ≤ ‖f s‖*Real.exp (B*(s-t)) := norm_le_backward_gronwall f f' B T t s hf hd hb ht hs
    _ ≤ (C*Real.exp (-κ*s))*Real.exp (B*(s-t)) :=
      mul_le_mul_of_nonneg_right (hdec s (ht.trans hs)) (Real.exp_nonneg _)
    _ = C*Real.exp (-B*t)*Real.exp (-(κ-B)*s) := by
      simp only [mul_assoc,← Real.exp_add]
      congr 2
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorFreeUniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing asymptotic expansion uniquely selects the free exterior solution. -/

open Set
namespace DefocusingNLS

theorem radialExteriorPhase_second_hasDerivAt (s t : ℝ) :
    HasDerivAt (radialExteriorPhase s)
      (Complex.I*(Real.exp (2*t)/2 : ℝ)*radialExteriorPhase s t) t := by
  have he := ((((hasDerivAt_id t).const_mul 2).exp).sub_const
    (Real.exp (2*s))).div_const 4
  have hp := (he.ofReal_comp.const_mul Complex.I).cexp
  refine hp.congr_deriv (Eq.symm ?_)
  · simp only [radialExteriorPhase,id_eq,mul_one]
    push_cast
    ring

theorem radialExterior_free_gauge_derivative (ν : ℂ) (Z : ℝ → ℂ × ℂ) (t : ℝ)
    (hZ : HasDerivAt Z ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).2)+
      radialExteriorErrorMatrix ν (Z t)) t) :
    HasDerivAt (fun s => radialExteriorPropagator 0 s (Z s))
      (radialExteriorPropagator 0 t (radialExteriorErrorMatrix ν (Z t))) t := by
  have h0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZ
  have h1 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZ
  have h := h0.prodMk ((radialExteriorPhase_second_hasDerivAt 0 t).mul h1)
  refine h.congr_deriv (Eq.symm ?_)
  · apply Prod.ext
    · simp [radialExteriorErrorMatrix,radialExteriorPropagator]
    · change radialExteriorPhase 0 t*(radialExteriorErrorMatrix ν (Z t)).2 =
        Complex.I*(Real.exp (2*t)/2 : ℝ)*radialExteriorPhase 0 t*(Z t).2+
          radialExteriorPhase 0 t*(-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).2+
            (radialExteriorErrorMatrix ν (Z t)).2)
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorNonlinearUniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The full outgoing expansion uniquely selects a nonlinear exterior solution. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExterior_forced_gauge_derivative (ν : ℂ) (Z : ℝ → ℂ × ℂ)
    (t : ℝ) (R : ℂ × ℂ)
    (hZ : HasDerivAt Z ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).2)+
      radialExteriorErrorMatrix ν (Z t)+R) t) :
    HasDerivAt (fun s => radialExteriorPropagator 0 s (Z s))
      (radialExteriorPropagator 0 t (radialExteriorErrorMatrix ν (Z t)+R)) t := by
  have h0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZ
  have h1 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZ
  have h := h0.prodMk ((radialExteriorPhase_second_hasDerivAt 0 t).mul h1)
  apply h.congr_deriv
  apply Prod.ext
  · simp [radialExteriorPropagator]
  · change Complex.I*(Real.exp (2*t)/2 : ℝ)*radialExteriorPhase 0 t*(Z t).2+
        radialExteriorPhase 0 t*((-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).2+
          (radialExteriorErrorMatrix ν (Z t)).2)+R.2) =
      radialExteriorPhase 0 t*((radialExteriorErrorMatrix ν (Z t)).2+R.2)
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExpansionDifferentiation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coarse ODE derivative growth upgrades arbitrary-order outgoing expansions. -/

open Set Polynomial
open scoped ContDiff
namespace DefocusingNLS

theorem radial_contDiffOn_iteratedDeriv (F : ℝ → ℂ) (L : ℝ)
    (hF : ContDiffOn ℝ ∞ F (Ioi L)) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv k F) (Ioi L) := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen isOpen_Ioi (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorFieldDifference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative comparison with the linear exterior error field. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def radialExteriorMatrixDifference (ν μ : ℂ) : ℝ :=
  ‖(2*ν+10)-(2*μ+10)‖+‖ν*(ν+10)-μ*(μ+10)‖

theorem radialExteriorErrorMatrix_difference (ν μ : ℂ) (z : ℂ × ℂ) :
    ‖radialExteriorErrorMatrix ν z-radialExteriorErrorMatrix μ z‖ ≤
      radialExteriorMatrixDifference ν μ*‖z‖ := by
  have he : radialExteriorErrorMatrix ν z-radialExteriorErrorMatrix μ z =
      (0,-(((2*ν+10)-(2*μ+10))*z.2+(ν*(ν+10)-μ*(μ+10))*z.1)) := by
    apply Prod.ext
    · simp [radialExteriorErrorMatrix]
    · change -((2*ν+10)*z.2+(ν*(ν+10))*z.1)-
        (-((2*μ+10)*z.2+(μ*(μ+10))*z.1))=_
      ring
  rw [he,Prod.norm_def,norm_zero,norm_neg,max_eq_right (norm_nonneg _)]
  calc
    _ ≤ ‖((2*ν+10)-(2*μ+10))*z.2‖+‖(ν*(ν+10)-μ*(μ+10))*z.1‖ := norm_add_le _ _
    _ = ‖(2*ν+10)-(2*μ+10)‖*‖z.2‖+‖ν*(ν+10)-μ*(μ+10)‖*‖z.1‖ := by rw [norm_mul,norm_mul]
    _ ≤ ‖(2*ν+10)-(2*μ+10)‖*‖z‖+‖ν*(ν+10)-μ*(μ+10)‖*‖z‖ := by
      gcongr
      · exact norm_snd_le z
      · exact norm_fst_le z
    _ = _ := by unfold radialExteriorMatrixDifference; ring

theorem radialExteriorErrorField_linear_difference (κ L : ℝ) (ν μ : ℂ)
    (N : ℂ → ℂ) (hLip : ∀ z w, ‖N z-N w‖ ≤ L*‖z-w‖) (f : ℝ → ℂ)
    (r s : ℝ →ᵇ ℂ × ℂ) (t : ℝ) (z : ℂ × ℂ) :
    ‖radialExteriorErrorField κ ν N f r t z-(radialExteriorErrorMatrix μ z+s t)‖ ≤
      (radialExteriorMatrixDifference ν μ+L)*‖z‖+‖r-s‖ := by
  have hL : 0 ≤ L := by
    have h := hLip 1 0
    simp only [sub_zero,norm_one,mul_one] at h
    exact (norm_nonneg _).trans h
  have hinc : ‖radialExteriorWeightedIncrement κ N f t z.1‖ ≤ L*‖z‖ := by
    have hb := radialExteriorWeightedIncrement_difference κ L N hLip f t z.1 0
    simp only [radialExteriorWeightedIncrement,mul_zero,add_zero,sub_self,mul_zero,sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (norm_fst_le z) hL)
  have he : radialExteriorErrorField κ ν N f r t z-(radialExteriorErrorMatrix μ z+s t) =
      (radialExteriorErrorMatrix ν z-radialExteriorErrorMatrix μ z)+
        (0,radialExteriorWeightedIncrement κ N f t z.1)+(r t-s t) := by
    unfold radialExteriorErrorField
    abel
  rw [he]
  calc
    _ ≤ ‖radialExteriorErrorMatrix ν z-radialExteriorErrorMatrix μ z‖+
        ‖(0,radialExteriorWeightedIncrement κ N f t z.1)‖+‖r t-s t‖ := @norm_add₃_le _ _ _ _ _
    _ ≤ radialExteriorMatrixDifference ν μ*‖z‖+L*‖z‖+‖r-s‖ := by
      apply add_le_add
      · apply add_le_add (radialExteriorErrorMatrix_difference ν μ z)
        simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using hinc
      · exact (r-s).norm_coe_le_norm t
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFiniteIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite-time integral estimates for the exterior ODE continuation. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_finite_integral_hasDerivAt (g : ℝ → ℂ × ℂ) (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun r => ∫ s in 0..r, g s) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

theorem radial_finite_integral_weighted (η t C : ℝ) (hη : 0 < η) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (g : ℝ → ℂ × ℂ) (hg : ∀ s ∈ Icc 0 t, ‖g s‖ ≤ C*Real.exp (η*s)) :
    Real.exp (-η*t)*‖∫ s in 0..t, g s‖ ≤ C/η := by
  have hi : ‖∫ s in 0..t, g s‖ ≤ ∫ s in 0..t, C*Real.exp (η*s) := by
    apply intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall (fun s hs => hg s ⟨hs.1.le,hs.2⟩))
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp hη.ne',integral_exp] at hi
  simp only [mul_zero,Real.exp_zero,smul_eq_mul] at hi
  have he : Real.exp (-η*t)*Real.exp (η*t)=1 := by
    rw [← Real.exp_add]
    simp
  calc
    _ ≤ Real.exp (-η*t)*(C*(η⁻¹*(Real.exp (η*t)-1))) :=
      mul_le_mul_of_nonneg_left hi (Real.exp_nonneg _)
    _ = (C/η)*(1-Real.exp (-η*t)) := by linear_combination C/η*he
    _ ≤ C/η := mul_le_of_le_one_right (div_nonneg hC hη.le) (by linarith [Real.exp_pos (-η*t)])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFinitePicard
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An exponentially weighted Picard map for the finite exterior continuation interval. -/

open Set
namespace DefocusingNLS

noncomputable def radialFiniteTimeWeight (T η : ℝ)
    (u : C(Icc (0 : ℝ) T, ℂ × ℂ)) : C(Icc (0 : ℝ) T, ℂ × ℂ) where
  toFun t := Real.exp (η*t) • u t
  continuous_toFun :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul u.continuous

noncomputable def radialFiniteHistory (T η : ℝ) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × (ℂ × ℂ), ℂ × ℂ))
    (u : C(Icc (0 : ℝ) T, ℂ × ℂ)) (s : ℝ) : ℂ × ℂ :=
  F (projIcc 0 T hT s,radialFiniteTimeWeight T η u (projIcc 0 T hT s))

theorem radialFiniteHistory_continuous (T η : ℝ) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × (ℂ × ℂ), ℂ × ℂ))
    (u : C(Icc (0 : ℝ) T, ℂ × ℂ)) : Continuous (radialFiniteHistory T η hT F u) := by
  exact F.continuous.comp (continuous_projIcc.prodMk
    ((radialFiniteTimeWeight T η u).continuous.comp continuous_projIcc))

noncomputable def radialFinitePicard (T η : ℝ) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × (ℂ × ℂ), ℂ × ℂ)) (x₀ : ℂ × ℂ)
    (u : C(Icc (0 : ℝ) T, ℂ × ℂ)) : C(Icc (0 : ℝ) T, ℂ × ℂ) where
  toFun t := Real.exp (-η*t) • (x₀+∫ s in 0..(t : ℝ), radialFiniteHistory T η hT F u s)
  continuous_toFun := by
    have hi : Continuous (fun r : ℝ => ∫ s in 0..r, radialFiniteHistory T η hT F u s) :=
      (show Differentiable ℝ (fun r : ℝ => ∫ s in 0..r, radialFiniteHistory T η hT F u s) from
        fun r => (radial_finite_integral_hasDerivAt _ (radialFiniteHistory_continuous T η hT F u) r).differentiableAt).continuous
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
      (continuous_const.add (hi.comp continuous_subtype_val))

theorem radialFinitePicard_dist (T η K : ℝ) (hT : 0 ≤ T) (hη : 0 < η) (hK : 0 ≤ K)
    (F : C((Icc (0 : ℝ) T) × (ℂ × ℂ), ℂ × ℂ)) (x₀ : ℂ × ℂ)
    (hF : ∀ t x y, ‖F (t,x)-F (t,y)‖ ≤ K*‖x-y‖)
    (u v : C(Icc (0 : ℝ) T, ℂ × ℂ)) :
    dist (radialFinitePicard T η hT F x₀ u) (radialFinitePicard T η hT F x₀ v) ≤
      K/η*dist u v := by
  apply (ContinuousMap.dist_le (mul_nonneg (div_nonneg hK hη.le) dist_nonneg)).mpr
  intro t
  have hb : ∀ s ∈ Icc 0 (t : ℝ),
      ‖radialFiniteHistory T η hT F u s-radialFiniteHistory T η hT F v s‖ ≤
        (K*dist u v)*Real.exp (η*s) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans t.2.2⟩
    simp only [radialFiniteHistory,projIcc_of_mem hT hsT]
    apply (hF _ _ _).trans
    change K*‖Real.exp (η*s) • u ⟨s,hsT⟩-Real.exp (η*s) • v ⟨s,hsT⟩‖ ≤ _
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hu := ContinuousMap.dist_apply_le_dist (f := u) (g := v) ⟨s,hsT⟩
    rw [dist_eq_norm] at hu
    calc
      _ ≤ K*(Real.exp (η*s)*dist u v) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hu (Real.exp_nonneg _)) hK
      _ = _ := by ring
  have hi := radial_finite_integral_weighted η t (K*dist u v) hη t.2.1
    (mul_nonneg hK dist_nonneg)
    (fun s => radialFiniteHistory T η hT F u s-radialFiniteHistory T η hT F v s) hb
  change dist (Real.exp (-η*(t : ℝ)) •
    (x₀+∫ s in 0..(t : ℝ), radialFiniteHistory T η hT F u s))
    (Real.exp (-η*(t : ℝ)) •
    (x₀+∫ s in 0..(t : ℝ), radialFiniteHistory T η hT F v s)) ≤ _
  rw [dist_eq_norm,← smul_sub,add_sub_add_left_eq_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),← intervalIntegral.integral_sub
      ((radialFiniteHistory_continuous T η hT F u).intervalIntegrable 0 t)
      ((radialFiniteHistory_continuous T η hT F v).intervalIntegrable 0 t)]
  exact hi.trans_eq (by ring)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFiniteExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Existence on every finite interval for the globally clipped exterior ODE. -/

open Set
namespace DefocusingNLS

theorem exists_radial_finite_solution (T : ℝ) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × (ℂ × ℂ), ℂ × ℂ))
    (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ t x y, ‖F (t,x)-F (t,y)‖ ≤ K*‖x-y‖) (x₀ : ℂ × ℂ) :
    ∃ α : ℝ → ℂ × ℂ, Continuous α ∧ α 0=x₀ ∧
      ∀ t (ht : t ∈ Icc 0 T), HasDerivAt α (F (⟨t,ht⟩,α t)) t := by
  let η := K+1
  have hη : 0 < η := by dsimp [η] <;> linarith
  have hratio : 0 ≤ K/η := div_nonneg hK hη.le
  have hlt : K/η < 1 := (div_lt_one hη).mpr (by dsimp [η] <;> linarith)
  let P := radialFinitePicard T η hT F x₀
  have hP : ContractingWith ⟨K/η,hratio⟩ P :=
    ⟨hlt,LipschitzWith.of_dist_le_mul (radialFinitePicard_dist T η K hT hη hK F x₀ hF)⟩
  let v := hP.fixedPoint P
  have hv : P v=v := hP.fixedPoint_isFixedPt
  let α : ℝ → ℂ × ℂ := fun t => x₀+∫ s in 0..t, radialFiniteHistory T η hT F v s
  have hαd (t : ℝ) : HasDerivAt α (radialFiniteHistory T η hT F v t) t :=
    (radial_finite_integral_hasDerivAt _ (radialFiniteHistory_continuous T η hT F v) t).const_add x₀
  have hα (t : Icc (0 : ℝ) T) : α t=radialFiniteTimeWeight T η v t := by
    have h := congrArg (fun f : C(Icc (0 : ℝ) T, ℂ × ℂ) => Real.exp (η*(t : ℝ)) • f t) hv
    change Real.exp (η*(t : ℝ)) • (Real.exp (-η*(t : ℝ)) • α t)=radialFiniteTimeWeight T η v t at h
    rw [smul_smul,← Real.exp_add,show η*(t : ℝ)+ -η*(t : ℝ)=0 by ring,Real.exp_zero,one_smul] at h
    exact h
  refine ⟨α,(show Differentiable ℝ α from fun t => (hαd t).differentiableAt).continuous,?_,?_⟩
  · simp [α]
  · intro t ht
    apply (hαd t).congr_deriv
    simp only [radialFiniteHistory,projIcc_of_mem hT ht]
    rw [← hα ⟨t,ht⟩]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFiniteStability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite-interval stability for the exterior ODE continuation. -/

open Set Filter
namespace DefocusingNLS

theorem radial_finite_difference_bound (T K ε : ℝ) (hK : 0 < K) (hε : 0 ≤ ε)
    (f g f' g' : ℝ → ℂ × ℂ) (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfd : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t)
    (hgd : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t)
    (hbound : ∀ t ∈ Icc 0 T, ‖f' t-g' t‖ ≤ K*‖f t-g t‖+ε)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖f t-g t‖ ≤ (‖f 0-g 0‖+ε/K)*Real.exp (K*T) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (hf.sub hg)
    (fun s hs => ((hfd s ⟨hs.1,hs.2.le⟩).sub (hgd s ⟨hs.1,hs.2.le⟩)).hasDerivWithinAt)
    (le_refl ‖f 0-g 0‖) (fun s hs => hbound s ⟨hs.1,hs.2.le⟩) t ht
  simp only [sub_zero,gronwallBound_of_K_ne_0 hK.ne'] at h
  calc
    _ ≤ ‖f 0-g 0‖*Real.exp (K*t)+ε/K*(Real.exp (K*t)-1) := h
    _ ≤ (‖f 0-g 0‖+ε/K)*Real.exp (K*t) := by
      have := div_nonneg hε hK.le
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK.le))
      (add_nonneg (norm_nonneg _) (div_nonneg hε hK.le))

theorem radial_finite_uniform_limit (T K : ℝ) (hK : 0 < K)
    (f f' : ℕ → ℝ → ℂ × ℂ) (g g' : ℝ → ℂ × ℂ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (nhds 0))
    (hinit : Tendsto (fun n => f n 0) atTop (nhds (g 0)))
    (hc : ∀ n, ContinuousOn (f n) (Icc 0 T)) (hgc : ContinuousOn g (Icc 0 T))
    (hfd : ∀ n t, t ∈ Icc 0 T → HasDerivAt (f n) (f' n t) t)
    (hgd : ∀ t, t ∈ Icc 0 T → HasDerivAt g (g' t) t)
    (hb : ∀ᶠ n in atTop, 0 ≤ ε n ∧
      ∀ t ∈ Icc 0 T, ‖f' n t-g' t‖ ≤ K*‖f n t-g t‖+ε n) :
    TendstoUniformlyOn f g atTop (Icc 0 T) := by
  have hi : Tendsto (fun n => ‖f n 0-g 0‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hinit
  have hrate : Tendsto (fun n => (‖f n 0-g 0‖+ε n/K)*Real.exp (K*T)) atTop (nhds 0) := by
    convert (hi.add (hε.div_const K)).mul_const (Real.exp (K*T)) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [hb,hrate.eventually (gt_mem_nhds hδ)] with n hn hr t ht
  rw [dist_comm,dist_eq_norm]
  exact (radial_finite_difference_bound T K (ε n) hK hn.1 (f n) g (f' n) g'
    (hc n) hgc (hfd n) hgd hn.2 t ht).trans_lt hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolynomialQuotientLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence persists after division by an exactly cancelled monomial. -/

open Polynomial Set Filter
namespace DefocusingNLS

theorem radialPolynomial_quotient_uniform_limit (P Q : ℕ → ℂ[X]) (P₀ Q₀ : ℂ[X])
    (j : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hPQ : ∀ n, P n=X^j*Q n) (hPQ₀ : P₀=X^j*Q₀)
    (hP : TendstoUniformlyOn (fun n z => (P n).eval z) (fun z => P₀.eval z)
      atTop (Metric.closedBall (0 : ℂ) ε)) :
    TendstoUniformlyOn (fun n z => (Q n).eval z) (fun z => Q₀.eval z)
      atTop (Metric.closedBall (0 : ℂ) ε) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hj : 0 < ε^j := pow_pos hε j
  have hδ : 0 < (η/2)*ε^j := mul_pos (by positivity) hj
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hP) ((η/2)*ε^j) hδ] with n hn z hz
  have hbound : ∀ w : ℂ, ‖w‖=ε → ‖(P n-P₀).eval w‖ ≤ (η/2)*ε^j := by
    intro w hw
    have he := (hn w (by simpa only [Metric.mem_closedBall,dist_zero_right] using hw.le)).le
    rw [dist_comm,dist_eq_norm] at he
    simpa only [eval_sub] using he
  have heq : P n-P₀=X^j*(Q n-Q₀) := by rw [hPQ n,hPQ₀,mul_sub]
  have hb := radialPolynomial_quotient_bound (P n-P₀) (Q n-Q₀) j heq ε
    ((η/2)*ε^j) hε hbound z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
  rw [mul_div_cancel_right₀ _ hj.ne'] at hb
  rw [dist_comm,dist_eq_norm]
  have hb' : ‖(Q n).eval z-Q₀.eval z‖ ≤ η/2 := by simpa only [eval_sub] using hb
  exact hb'.trans_lt (by linarith : η/2 < η)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolynomialSubunitLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform disappearance of the polynomial odd power near a subunit constant term. -/

open Polynomial Set Filter
namespace DefocusingNLS

theorem radialPolynomial_eventually_subunit_circle (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d : ℕ)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ d)
    (hP : ∀ j, j ≤ d → Tendsto (fun n => (P n).coeff j) atTop (nhds (Q.coeff j)))
    (hzero : ‖Q.coeff 0‖ < 1) :
    ∃ ε ρ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ ε → ‖(P n).eval z‖ ≤ ρ := by
  obtain ⟨B,hB,hbound⟩ := radialPolynomial_coefficients_eventually_bounded P Q d hP
  let ρ₀ : ℝ := (‖Q.coeff 0‖+1)/2
  let ρ₁ : ℝ := (ρ₀+1)/2
  have h01 : ρ₀ < ρ₁ := by dsimp [ρ₀,ρ₁] <;> linarith
  have h1 : ρ₁ < 1 := by dsimp [ρ₀,ρ₁] <;> linarith
  have hpos : 0 ≤ ρ₁ := by dsimp [ρ₀,ρ₁] <;> positivity
  have h0 : ‖Q.coeff 0‖ < ρ₀ := by dsimp [ρ₀] <;> linarith
  have he0 : ∀ᶠ n in atTop, ‖(P n).coeff 0‖ ≤ ρ₀ :=
    ((hP 0 (Nat.zero_le _)).norm.eventually (gt_mem_nhds h0)).mono (fun _ h => h.le)
  obtain ⟨ε,hε,hε1,hcircle⟩ := exists_radialPolynomial_subunit_circle d B ρ₀ ρ₁ hB h01
  refine ⟨ε,ρ₁,hε,hε1,hpos,h1,?_⟩
  filter_upwards [hdeg,hbound,he0] with n hn hb hz z he
  exact hcircle (P n) hn hz hb z he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorBoundedFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Common real-tail extensions of the uniformly convergent polynomial families. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def radialExteriorTailVariable (T t : ℝ) : ℝ := Real.exp (-2*max t T)

theorem radialExteriorTailVariable_mem (T t : ℝ) :
    radialExteriorTailVariable T t ∈ Icc (0 : ℝ) (Real.exp (-2*T)) := by
  refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
  nlinarith [le_max_right t T]

noncomputable def boundedRadialPolynomialAfter (T : ℝ) (P : ℂ[X]) : ℝ →ᵇ ℂ := by
  classical
  have hc : Continuous (fun x : ℝ => P.eval (x : ℂ)) := by fun_prop
  have hb := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (Real.exp (-2*T)))).exists_bound_of_continuousOn
    hc.continuousOn
  exact BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => P.eval (radialExteriorTailVariable T t : ℂ))
    (by unfold radialExteriorTailVariable; fun_prop) (Classical.choose hb)
    (fun t => Classical.choose_spec hb _ (radialExteriorTailVariable_mem T t))

theorem boundedRadialPolynomialAfter_apply (T : ℝ) (P : ℂ[X]) (t : ℝ) :
    boundedRadialPolynomialAfter T P t=P.eval (radialExteriorTailVariable T t : ℂ) := rfl

theorem boundedRadialPolynomialAfter_limit (T ε : ℝ) (hT : Real.exp (-2*T) ≤ ε)
    (P : ℕ → ℂ[X]) (Q : ℂ[X])
    (hP : TendstoUniformlyOn (fun n z => (P n).eval z) (fun z => Q.eval z)
      atTop (Metric.closedBall (0 : ℂ) ε)) :
    Tendsto (fun n => boundedRadialPolynomialAfter T (P n)) atTop
      (nhds (boundedRadialPolynomialAfter T Q)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hP) (η/2) (by positivity)] with n hn
  rw [dist_eq_norm]
  have hb : ‖boundedRadialPolynomialAfter T (P n)-boundedRadialPolynomialAfter T Q‖ ≤ η/2 := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro t
    have hx := radialExteriorTailVariable_mem T t
    have hmem : (radialExteriorTailVariable T t : ℂ) ∈ Metric.closedBall (0 : ℂ) ε := by
      simp only [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hx.1]
      exact hx.2.trans hT
    have he := (hn _ hmem).le
    rw [dist_comm,dist_eq_norm] at he
    exact he
  exact hb.trans_lt (by linarith)

noncomputable def boundedRadialResidualAfter (T : ℝ) (P : ℂ[X]) : ℝ →ᵇ ℂ × ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (0,-boundedRadialPolynomialAfter T P t))
    (continuous_const.prodMk (boundedRadialPolynomialAfter T P).continuous.neg)
    ‖boundedRadialPolynomialAfter T P‖ (fun t => by
      simp only [Prod.norm_def,norm_zero,norm_neg,max_eq_right (norm_nonneg _)]
      exact (boundedRadialPolynomialAfter T P).norm_coe_le_norm t)

theorem boundedRadialResidualAfter_apply (T : ℝ) (P : ℂ[X]) (t : ℝ) :
    boundedRadialResidualAfter T P t=(0,-boundedRadialPolynomialAfter T P t) := rfl

theorem boundedRadialResidualAfter_difference (T : ℝ) (P Q : ℂ[X]) :
    ‖boundedRadialResidualAfter T P-boundedRadialResidualAfter T Q‖ ≤
      ‖boundedRadialPolynomialAfter T P-boundedRadialPolynomialAfter T Q‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro t
  change ‖((0 : ℂ),-boundedRadialPolynomialAfter T P t)-
    ((0 : ℂ),-boundedRadialPolynomialAfter T Q t)‖ ≤ _
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    neg_sub_neg,norm_sub_rev,max_eq_right (norm_nonneg _)]
  exact (boundedRadialPolynomialAfter T P-boundedRadialPolynomialAfter T Q).norm_coe_le_norm t

theorem boundedRadialResidualAfter_limit (T ε : ℝ) (hT : Real.exp (-2*T) ≤ ε)
    (P : ℕ → ℂ[X]) (Q : ℂ[X])
    (hP : TendstoUniformlyOn (fun n z => (P n).eval z) (fun z => Q.eval z)
      atTop (Metric.closedBall (0 : ℂ) ε)) :
    Tendsto (fun n => boundedRadialResidualAfter T (P n)) atTop
      (nhds (boundedRadialResidualAfter T Q)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (fun n => boundedRadialResidualAfter_difference T (P n) Q))
  exact tendsto_iff_norm_sub_tendsto_zero.mp (boundedRadialPolynomialAfter_limit T ε hT P Q hP)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorParameter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed-power continuity of the actual exterior expansion and residual coefficients. -/

open Polynomial Set Filter
namespace DefocusingNLS

theorem continuous_radialPolynomial_mul_coeff
    (P Q : ℂ × ℂ → ℂ[X])
    (hP : ∀ k, Continuous (fun z => (P z).coeff k))
    (hQ : ∀ k, Continuous (fun z => (Q z).coeff k)) (k : ℕ) :
    Continuous (fun z => (P z*Q z).coeff k) := by
  simp_rw [coeff_mul]
  exact continuous_finsetSum _ (fun i _ => (hP i.1).mul (hQ i.2))

theorem continuous_radialPolynomial_pow_coeff (P : ℂ × ℂ → ℂ[X])
    (hP : ∀ k, Continuous (fun z => (P z).coeff k)) (n k : ℕ) :
    Continuous (fun z => ((P z)^n).coeff k) := by
  induction n generalizing k with
  | zero => simp only [pow_zero]; exact continuous_const
  | succ n ih =>
    simp only [pow_succ]
    exact continuous_radialPolynomial_mul_coeff _ P ih hP k

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Stability of the actual backward integral equation under changes of its field. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExterior_fixedPoint_difference
    (κ L K C D E : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hLκ : L < κ) (hE : 0 ≤ E)
    (N M : ℝ → (ℂ × ℂ) → ℂ × ℂ)
    (hN : Continuous (Function.uncurry N)) (hM : Continuous (Function.uncurry M))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hM0 : ∀ t, ‖M t 0‖ ≤ D)
    (hNL : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (hML : ∀ t z w, ‖M t z-M t w‖ ≤ K*‖z-w‖)
    (v w : ℝ →ᵇ ℂ × ℂ)
    (hv : ∀ t, v t=radialExteriorTailIntegral κ (fun s => N s (v s)) t)
    (hw : ∀ t, w t=radialExteriorTailIntegral κ (fun s => M s (w s)) t)
    (hNM : ∀ t, ‖N t (w t)-M t (w t)‖ ≤ E) :
    ‖v-w‖ ≤ E/(κ-L) := by
  let U := boundedRadialExteriorSource L C hL N hN hN0 hNL v
  let W := boundedRadialExteriorSource K D hK M hM hM0 hML w
  have hev : v=boundedRadialExteriorTail κ hκ U := by
    apply BoundedContinuousFunction.ext
    intro t
    exact hv t
  have hew : w=boundedRadialExteriorTail κ hκ W := by
    apply BoundedContinuousFunction.ext
    intro t
    exact hw t
  have hs : ‖U-W‖ ≤ L*‖v-w‖+E := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro t
    change ‖N t (v t)-M t (w t)‖ ≤ _
    calc
      _ ≤ ‖N t (v t)-N t (w t)‖+‖N t (w t)-M t (w t)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (N t (v t)) (N t (w t)) (M t (w t))
      _ ≤ L*‖v t-w t‖+E := add_le_add (hNL t _ _) (hNM t)
      _ ≤ L*‖v-w‖+E := by
        gcongr
        exact (v-w).norm_coe_le_norm t
  have hb : ‖v-w‖ ≤ (L*‖v-w‖+E)/κ := by
    calc
      _ = ‖boundedRadialExteriorTail κ hκ U-boundedRadialExteriorTail κ hκ W‖ := by rw [← hev,← hew]
      _ ≤ ‖U-W‖/κ := boundedRadialExteriorTail_difference κ hκ U W
      _ ≤ _ := div_le_div_of_nonneg_right hs hκ.le
  have hb' := (le_div_iff₀ hκ).mp hb
  apply (le_div_iff₀ (sub_pos.mpr hLκ)).mpr
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded polynomial residual data and decay after removing the exterior weight. -/

open Set Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def boundedRadialResidual (P : ℂ[X]) : ℝ →ᵇ ℂ × ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (0,-boundedRadialPolynomial P t))
    (continuous_const.prodMk (boundedRadialPolynomial P).continuous.neg)
    ‖boundedRadialPolynomial P‖ (fun t => by
      simp only [Prod.norm_def,norm_zero,norm_neg,max_eq_right (norm_nonneg _)]
      exact (boundedRadialPolynomial P).norm_coe_le_norm t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorUniformTail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence provides a single tail on which cutoff removal is valid. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radial_uniform_tail_near_limit {E : Type*} [NormedAddCommGroup E]
    (F : ℕ → ℝ → E) (F₀ : ℝ → E) (m : E) (δ : ℝ) (hδ : 0 < δ)
    (hF : TendstoUniformlyOn F F₀ atTop (Ici (0 : ℝ)))
    (hF₀ : Tendsto F₀ atTop (nhds m)) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n in atTop, ∀ t, S ≤ t → ‖F n t-m‖ < δ := by
  have he : ∀ᶠ t in atTop, ‖F₀ t-m‖ < δ/2 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hF₀).eventually (gt_mem_nhds (by positivity))
  obtain ⟨S,hS⟩ := eventually_atTop.mp he
  refine ⟨max S 0,le_max_right _ _,?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hF) (δ/2) (by positivity)] with n hn t ht
  have ht0 : 0 ≤ t := (le_max_right S 0).trans ht
  have h1 := hn t ht0
  rw [dist_comm,dist_eq_norm] at h1
  have h2 := hS t ((le_max_left S 0).trans ht)
  have hb : ‖F n t-m‖ ≤ ‖F n t-F₀ t‖+‖F₀ t-m‖ := by
    simpa only [dist_eq_norm] using dist_triangle (F n t) (F₀ t) m
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorLocalFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonvanishing outgoing family on an open parameter neighborhood, at fixed power. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem boundedRadialPolynomialAfter_shift (T t : ℝ) (hT : 0 ≤ T) (P : ℂ[X]) :
    boundedRadialPolynomialAfter T P t=boundedRadialPolynomialAfter 0 P (max t T) := by
  simp only [boundedRadialPolynomialAfter_apply,radialExteriorTailVariable,
    max_eq_left (hT.trans (le_max_right t T))]

theorem boundedRadialResidualAfter_norm_le (T : ℝ) (hT : 0 ≤ T) (P : ℂ[X]) :
    ‖boundedRadialResidualAfter T P‖ ≤ ‖boundedRadialResidualAfter 0 P‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro t
  have he : boundedRadialResidualAfter T P t=boundedRadialResidualAfter 0 P (max t T) := by
    simp only [boundedRadialResidualAfter_apply,boundedRadialPolynomialAfter_shift T t hT P]
  rw [he]
  exact (boundedRadialResidualAfter 0 P).norm_coe_le_norm _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialLogarithmicSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Symbol estimates in logarithmic radius before composition with the radial coordinate. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS

theorem radial_complexExp_contDiff (ν : ℂ) :
    ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (ν*(t : ℂ))) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem radial_complexExp_iteratedDeriv (ν : ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => Complex.exp (ν*(t : ℂ))) =
      fun t : ℝ => ν^k*Complex.exp (ν*(t : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have hd := (((hasDerivAt_id t).ofReal_comp.const_mul ν).cexp).const_mul (ν^k)
    simp only [id_eq,Complex.ofReal_one,mul_one] at hd
    rw [hd.deriv]
    simp only [pow_succ]
    ring

theorem radial_logarithmic_product_bound (ν : ℂ) (F : ℝ → ℂ) (L : ℝ)
    (hF : ContDiffOn ℝ ∞ F (Ioi L))
    (hb : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℝ in atTop, ‖iteratedDeriv k F t‖ ≤ B)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      ‖iteratedDeriv k (fun s : ℝ => Complex.exp (ν*(s : ℂ))*F s) t‖ ≤
        C*Real.exp (ν.re*t) := by
  choose B hB hbound using hb
  let C := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*‖ν‖^i*B (k-i)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _)) (hB _))
  have he : ∀ᶠ t : ℝ in atTop, ∀ i ∈ Finset.range (k+1), ‖iteratedDeriv (k-i) F t‖ ≤ B (k-i) :=
    (eventually_all_finset _).mpr (fun i _ => hbound (k-i))
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_gt_atTop L] with t ht hLt
  have hf : ContDiffAt ℝ k F t :=
    ((hF t hLt).contDiffAt (Ioi_mem_nhds hLt)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  rw [iteratedDeriv_fun_mul ((radial_complexExp_contDiff ν).contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hf]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),
        ((k.choose i : ℝ)*‖ν‖^i*B (k-i))*Real.exp (ν.re*t) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [radial_complexExp_iteratedDeriv]
      simp only [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_exp]
      have hre : (ν*(t : ℂ)).re=ν.re*t := by simp
      rw [hre]
      have hh := mul_le_mul_of_nonneg_left (ht i hi)
        (show 0 ≤ (k.choose i : ℝ)*(‖ν‖^i*Real.exp (ν.re*t)) by positivity)
      convert hh using 1
      all_goals try with_reducible_and_instances rfl
      ring
    _ = _ := by rw [← Finset.sum_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogCoefficients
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

noncomputable def homogeneousLogFastDiagonal : End :=
  spectralTwoColumns (Complex.I / 2, 0) (0, -Complex.I / 2)

noncomputable def homogeneousLogRadialDamping (t : ℝ) : End :=
  (10 : End) + Real.exp (2 * t) • homogeneousLogFastDiagonal

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralGrowthEquation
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

noncomputable def homogeneousSpectralState (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄)
    (t : ℝ) : Fin 6 → ℂ :=
  ![(q t).1, (q t).2, (Y t).1.1, (Y t).1.2, (Y t).2.1, (Y t).2.2]

@[simp] theorem homogeneousSpectralState_zero (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (t : ℝ) :
    homogeneousSpectralState q Y t 0 = (q t).1 := rfl
@[simp] theorem homogeneousSpectralState_one (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (t : ℝ) :
    homogeneousSpectralState q Y t 1 = (q t).2 := rfl
@[simp] theorem homogeneousSpectralState_two (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (t : ℝ) :
    homogeneousSpectralState q Y t 2 = (Y t).1.1 := rfl
@[simp] theorem homogeneousSpectralState_three (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (t : ℝ) :
    homogeneousSpectralState q Y t 3 = (Y t).1.2 := rfl
@[simp] theorem homogeneousSpectralState_four (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (t : ℝ) :
    homogeneousSpectralState q Y t 4 = (Y t).2.1 := rfl
@[simp] theorem homogeneousSpectralState_five (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (t : ℝ) :
    homogeneousSpectralState q Y t 5 = (Y t).2.2 := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularFieldBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A uniform Lipschitz bound for the actual rescaled circular field on bounded profiles. -/

namespace DefocusingNLS

theorem circularRow_bound (A B C D : ℂ) (v w : ℂ × ℂ) :
    ‖(v.2,A*v.2+B*v.1+C*v.1+D*w.1)‖ ≤
      (1+‖A‖+‖B‖+‖C‖+‖D‖)*max ‖v‖ ‖w‖ := by
  have hv1 : ‖v.1‖ ≤ max ‖v‖ ‖w‖ := (norm_fst_le v).trans (le_max_left _ _)
  have hv2 : ‖v.2‖ ≤ max ‖v‖ ‖w‖ := (norm_snd_le v).trans (le_max_left _ _)
  have hw1 : ‖w.1‖ ≤ max ‖v‖ ‖w‖ := (norm_fst_le w).trans (le_max_right _ _)
  have hM : 0 ≤ max ‖v‖ ‖w‖ := (norm_nonneg v).trans (le_max_left _ _)
  change max ‖v.2‖ ‖A*v.2+B*v.1+C*v.1+D*w.1‖ ≤ _
  apply max_le
  · nlinarith [mul_nonneg (norm_nonneg A) hM,mul_nonneg (norm_nonneg B) hM,
      mul_nonneg (norm_nonneg C) hM,mul_nonneg (norm_nonneg D) hM]
  · calc
      _ ≤ ‖A*v.2+B*v.1+C*v.1‖+‖D*w.1‖ := norm_add_le _ _
      _ ≤ (‖A*v.2+B*v.1‖+‖C*v.1‖)+‖D*w.1‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖A*v.2‖+‖B*v.1‖)+‖C*v.1‖)+‖D*w.1‖ := by gcongr; exact norm_add_le _ _
      _ = ((‖A‖*‖v.2‖+‖B‖*‖v.1‖)+‖C‖*‖v.1‖)+‖D‖*‖w.1‖ := by simp only [norm_mul]
      _ ≤ ((‖A‖*max ‖v‖ ‖w‖+‖B‖*max ‖v‖ ‖w‖)+‖C‖*max ‖v‖ ‖w‖)+
          ‖D‖*max ‖v‖ ‖w‖ := by gcongr
      _ ≤ _ := by nlinarith

theorem circularFieldBound_nonneg (νp νm η : ℂ) (m : ℕ) (M : ℝ) :
    0 ≤ circularFieldBound νp νm η m M := by
  unfold circularFieldBound
  have hpow : 0 ≤ M^(2*m) := by rw [Nat.mul_comm 2 m,pow_mul]; exact sq_nonneg (M^m)
  positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularUniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The unitary circular gauge and uniqueness of a sufficiently rapidly decaying tail. -/

open Set
namespace DefocusingNLS
local notation "E₂" => ℂ × ℂ
local notation "E₄" => E₂ × E₂

noncomputable def circularGauge (t : ℝ) (z : E₄) : E₄ :=
  ((z.1.1,radialExteriorPhase 0 t*z.1.2),
   (z.2.1,star (radialExteriorPhase 0 t)*z.2.2))


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoefficientContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local Lipschitz control of the actual odd-power coefficient pair. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def circularCoefficientAction (A B : ℂ) (z : E₄) : E₄ :=
  ((0,A*z.1.1+B*z.2.1),(0,star A*z.2.1+star B*z.1.1))

theorem circularCoefficientAction_norm (A B : ℂ) (z : E₄) :
    ‖circularCoefficientAction A B z‖ ≤ (‖A‖+‖B‖)*‖z‖ := by
  have h1 : ‖z.1.1‖ ≤ ‖z‖ := (norm_fst_le z.1).trans (norm_fst_le z)
  have h2 : ‖z.2.1‖ ≤ ‖z‖ := (norm_fst_le z.2).trans (norm_snd_le z)
  change max (max ‖(0 : ℂ)‖ ‖A*z.1.1+B*z.2.1‖)
    (max ‖(0 : ℂ)‖ ‖star A*z.2.1+star B*z.1.1‖) ≤ _
  simp only [norm_zero,max_eq_right (norm_nonneg _)]
  apply max_le
  · calc
      _ ≤ ‖A*z.1.1‖+‖B*z.2.1‖ := norm_add_le _ _
      _ = ‖A‖*‖z.1.1‖+‖B‖*‖z.2.1‖ := by simp only [norm_mul]
      _ ≤ ‖A‖*‖z‖+‖B‖*‖z‖ := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ ‖star A*z.2.1‖+‖star B*z.1.1‖ := norm_add_le _ _
      _ = ‖A‖*‖z.2.1‖+‖B‖*‖z.1.1‖ := by simp only [norm_mul,norm_star]
      _ ≤ ‖A‖*‖z‖+‖B‖*‖z‖ := by gcongr
      _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailLinear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward circular integral is a bounded complex-linear operator. -/

open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem boundedRadialExteriorTail_zero (κ : ℝ) (hκ : 0 < κ) :
    boundedRadialExteriorTail κ hκ 0=0 := by
  apply BoundedContinuousFunction.ext
  intro t
  change radialExteriorTailIntegral κ (0 : ℝ →ᵇ ℂ × ℂ) t=0
  simp [radialExteriorTailIntegral,radialExteriorPropagator]

theorem boundedRadialExteriorTail_smul (κ : ℝ) (hκ : 0 < κ)
    (a : ℂ) (g : ℝ →ᵇ ℂ × ℂ) :
    boundedRadialExteriorTail κ hκ (a • g)=a • boundedRadialExteriorTail κ hκ g := by
  apply BoundedContinuousFunction.ext
  intro t
  change radialExteriorTailIntegral κ (a • g) t=a • radialExteriorTailIntegral κ g t
  have hp (u : ℝ) : radialExteriorPropagator t (t+u) ((a • g) (t+u))=
      a • radialExteriorPropagator t (t+u) (g (t+u)) := by
    apply Prod.ext <;> simp [radialExteriorPropagator,smul_eq_mul,mul_left_comm]
  unfold radialExteriorTailIntegral
  change -(∫ u in Ioi (0 : ℝ), Real.exp (-κ*u) •
    radialExteriorPropagator t (t+u) ((a • g) (t+u))) =
      a • -(∫ u in Ioi (0 : ℝ), Real.exp (-κ*u) •
        radialExteriorPropagator t (t+u) (g (t+u)))
  simp_rw [hp,smul_comm (Real.exp (-κ * _)) a]
  rw [integral_smul,smul_neg]

theorem boundedRadialExteriorTail_add (κ : ℝ) (hκ : 0 < κ)
    (g h : ℝ →ᵇ ℂ × ℂ) :
    boundedRadialExteriorTail κ hκ (g+h)=
      boundedRadialExteriorTail κ hκ g+boundedRadialExteriorTail κ hκ h := by
  have hs : boundedRadialExteriorTail κ hκ (-h)= -boundedRadialExteriorTail κ hκ h := by
    have he : boundedRadialExteriorTail κ hκ (0-h)=
        boundedRadialExteriorTail κ hκ 0-boundedRadialExteriorTail κ hκ h := by
      apply BoundedContinuousFunction.ext
      intro t
      exact radialExteriorTailIntegral_sub κ hκ 0 h t
    simpa only [zero_sub,boundedRadialExteriorTail_zero] using he
  have he : boundedRadialExteriorTail κ hκ (g-(-h))=
      boundedRadialExteriorTail κ hκ g-boundedRadialExteriorTail κ hκ (-h) := by
      apply BoundedContinuousFunction.ext
      intro t
      exact radialExteriorTailIntegral_sub κ hκ g (-h) t
  simpa only [sub_neg_eq_add,hs] using he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoefficientForcing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded coefficient functions for the normalized actual-profile error. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def boundedZeroFirst : (ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ × ℂ) :=
  ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)).compLeftContinuousBounded ℝ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNormalizedResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A canonical, holomorphic choice of the normalized finite spectral residual. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def spectralDropPolynomial (P : ℂ[X]) (j : ℕ) : ℂ[X] :=
  (Polynomial.divX^[j]) P

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingLogJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Normalized falling-Euler derivatives of the outgoing columns

Factoring the exact physical exponential leaves only a finite recurrence
in the bounded normalized jets. This is the value-row estimate needed in
the transverse-defect argument.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

noncomputable def homogeneousNormalizedEuler (ν : ℂ) (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | n + 1 => fun t => deriv (homogeneousNormalizedEuler ν f n) t +
      (ν - (n : ℂ)) * homogeneousNormalizedEuler ν f n t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalTrace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Value and radial-derivative traces of the two-component physical jet. -/

open Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralPhysicalValueMap : E₄ →L[ℂ] ℂ × ℂ :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ))).prod
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)))

noncomputable def spectralPhysicalDerivativeMap : E₄ →L[ℂ] ℂ × ℂ :=
  ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ))).prod
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinPlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The Robin condition is precisely the two-column outgoing plane whenever
the value columns are invertible. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralJetRobin (U V : E₄) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  spectralRobinOperator (spectralPhysicalValueMap U) (spectralPhysicalValueMap V)
    (spectralPhysicalDerivativeMap U) (spectralPhysicalDerivativeMap V)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded normalized inverse for the actual outgoing value matrix

The two physical channel factors have the same modulus. Consequently
conjugation by their diagonal does not enlarge an operator norm. No
derivative of the inverse matrix is used in the high-derivative estimate.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

noncomputable def homogeneousDiagonal (a b : ℂ) : End :=
  spectralTwoColumns (a, 0) (0, b)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingEstimates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded physical derivative rows from the normalized outgoing columns

The radial powers in the value matrix and its inverse cancel. The
remaining bound depends only on the bounded normalized jets and inverse.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

noncomputable def homogeneousPhysicalLogColumn (νp νm : ℂ)
    (f g : ℝ → ℂ) (t : ℝ) : V :=
  (Complex.exp (νp * (t : ℂ)) * f t, Complex.exp (νm * (t : ℂ)) * g t)

noncomputable def homogeneousNormalizedEulerColumn (νp νm : ℂ)
    (f g : ℝ → ℂ) (n : ℕ) (t : ℝ) : V :=
  (homogeneousNormalizedEuler νp f n t, homogeneousNormalizedEuler νm g n t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingRobin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The outgoing Robin error in logarithmic radius

The normalized first derivatives decay like `exp (-2t)`. The equal-modulus
physical diagonal transfers that decay to the full two-channel Robin map.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

noncomputable def homogeneousPhysicalLogDerivativeColumn (νp νm : ℂ)
    (f g : ℝ → ℂ) (t : ℝ) : V :=
  homogeneousDiagonal (Complex.exp (νp * (t : ℂ))) (Complex.exp (νm * (t : ℂ)))
    (homogeneousDiagonal νp νm (f t, g t) + (deriv f t, deriv g t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorSplice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Joining the finite continuation to the original nonlinear exterior tail. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def radialExteriorSplice (S : ℝ) (X Y : ℝ → ℂ × ℂ) (t : ℝ) : ℂ × ℂ :=
  if t ≤ S then X t else Y t

theorem radialExteriorSplice_continuous (S : ℝ) (X Y : ℝ → ℂ × ℂ)
    (hX : Continuous X) (hY : Continuous Y) (he : X S=Y S) :
    Continuous (radialExteriorSplice S X Y) := by
  apply hX.if_le hY continuous_id continuous_const
  intro t ht
  change t=S at ht
  subst t
  exact he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_CompactifiedSlowContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous extension of the normalized slow solution at inverse radius zero -/

open Filter Topology Set

namespace DefocusingNLS

theorem slow_div_real_re_nonneg {x : ℂ} {t : ℝ} (hx : 0 ≤ x.re) (ht : 0 < t) :
    0 ≤ (x / (t : ℂ)).re := by
  simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_div, add_zero]
  exact div_nonneg (mul_nonneg hx ht.le) (Complex.normSq_nonneg _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_CompactifiedSlowSmoothness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smoothness and exact jets of the compactified slow solution -/

open Set
open scoped ContDiff

namespace DefocusingNLS

noncomputable def slowAsymptoticJet (q : ℂ) (m : ℕ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => q * ((m : ℂ) - 1 - q) * slowAsymptoticJet (q + 1) m n

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowAllOrdersAsymptotic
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

noncomputable def slowAsymptoticPolynomial (q : ℂ) (m n : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹) • (slowAsymptoticJet q m j / x ^ j)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowAsymptoticCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Explicit Pochhammer coefficients of the outgoing expansion -/

open Polynomial

namespace DefocusingNLS

theorem slowAsymptoticJet_eq_pochhammer (q : ℂ) (m n : ℕ) :
    slowAsymptoticJet q m n =
      (ascPochhammer ℂ n).eval q *
        (descPochhammer ℂ n).eval ((m : ℂ) - 1 - q) := by
  induction n generalizing q with
  | zero => simp [slowAsymptoticJet]
  | succ n ih =>
      rw [slowAsymptoticJet, ih, ascPochhammer_succ_left, descPochhammer_succ_left]
      simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one, eval_sub]
      have he : (m : ℂ) - 1 - (q + 1) = (m : ℂ) - 1 - q - 1 := by ring
      rw [he]
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreePochhammer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Identify the free exterior coefficients with the actual outgoing H expansion. -/

open Polynomial
namespace DefocusingNLS

theorem slowAsymptoticJet_succ_right (q : ℂ) (M k : ℕ) :
    slowAsymptoticJet q M (k+1)=
      (q+k)*((M : ℂ)-1-q-k)*slowAsymptoticJet q M k := by
  rw [slowAsymptoticJet_eq_pochhammer,ascPochhammer_succ_right,descPochhammer_succ_right,
    slowAsymptoticJet_eq_pochhammer]
  simp only [eval_mul,eval_add,eval_sub,eval_X,eval_natCast]
  ring

noncomputable def radialFreePochhammerCoefficient (ν m : ℂ) (k : ℕ) : ℂ :=
  m*(4*Complex.I)^k*slowAsymptoticJet (-ν/2) 6 k/(k.factorial : ℂ)

theorem radialFreePochhammerCoefficient_zero (ν m : ℂ) :
    radialFreePochhammerCoefficient ν m 0=m := by
  simp [radialFreePochhammerCoefficient,slowAsymptoticJet]

theorem radialFreePochhammerCoefficient_succ (ν m : ℂ) (k : ℕ) :
    radialFreePochhammerCoefficient ν m (k+1)=
      (ν-2*(k : ℂ))*(ν+10-2*(k : ℂ))*radialFreePochhammerCoefficient ν m k/
        (Complex.I*(k+1 : ℕ)) := by
  have hk : (k+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp only [radialFreePochhammerCoefficient,slowAsymptoticJet_succ_right,pow_succ,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem radialFreeExpansion_topCoefficient (ν m : ℂ) (j : ℕ) :
    (radialFreeExpansion ν m j).coeff j=radialFreePochhammerCoefficient ν m j := by
  induction j with
  | zero => simp [radialFreeExpansion,radialFreePochhammerCoefficient_zero]
  | succ j ih =>
    have hz : (radialFreeExpansion ν m j).coeff (j+1)=0 :=
      coeff_eq_zero_of_natDegree_lt ((radialFreeExpansion_degree ν m j).trans_lt (Nat.lt_succ_self _))
    simp only [radialFreeExpansion,coeff_add,coeff_monomial,ite_true, if_true,hz,zero_add,ih]
    exact (radialFreePochhammerCoefficient_succ ν m j).symm

theorem radialFreeExpansion_coefficient (ν m : ℂ) (j k : ℕ) (hk : k ≤ j) :
    (radialFreeExpansion ν m j).coeff k=radialFreePochhammerCoefficient ν m k := by
  induction j with
  | zero =>
    have h := Nat.eq_zero_of_le_zero hk
    subst k
    exact radialFreeExpansion_topCoefficient ν m 0
  | succ j ih =>
    by_cases he : k=j+1
    · subst k
      exact radialFreeExpansion_topCoefficient ν m (j+1)
    · have hkj : k ≤ j := by omega
      have hne : j+1 ≠ k := Ne.symm he
      simp only [radialFreeExpansion,coeff_add,coeff_monomial,hne,ite_false, if_false,add_zero]
      exact ih hkj

theorem radialFreeExpansion_eval_slowAsymptotic (ν m x z : ℂ) (j : ℕ)
    (hxz : (4*Complex.I*z)*x=1) :
    (radialFreeExpansion ν m j).eval z=m*slowAsymptoticPolynomial (-ν/2) 6 j x := by
  have hx : x ≠ 0 := by intro h; simp [h] at hxz
  have hi : x⁻¹=4*Complex.I*z := by
    have h := (div_eq_iff hx).mpr hxz.symm
    simpa only [one_div] using h
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (radialFreeExpansion_degree ν m j)) z,
    slowAsymptoticPolynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [radialFreeExpansion_coefficient ν m j k (by have := Finset.mem_range.mp hk; omega)]
  simp only [radialFreePochhammerCoefficient,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,div_eq_mul_inv,← inv_pow,hi,mul_pow]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorHIdentification
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Identify the constructed free correction with the actual outgoing H solution. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExterior_free_difference_hasDerivAt (ν : ℂ)
    (Z W : ℝ → ℂ × ℂ) (t : ℝ)
    (hZ : HasDerivAt Z ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).2)+
      radialExteriorErrorMatrix ν (Z t)) t)
    (hW : HasDerivAt W ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(W t).2)+
      radialExteriorErrorMatrix ν (W t)) t) :
    HasDerivAt (fun s => Z s-W s)
      ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t-W t).2)+
        radialExteriorErrorMatrix ν (Z t-W t)) t := by
  apply (hZ.sub hW).congr_deriv
  rw [map_sub]
  apply Prod.ext
  all_goals simp
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialParameterSubsequence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Extend convergent parameter subsequences to all integer nonlinearity powers. -/

open Filter
namespace DefocusingNLS

noncomputable def radialParameterExtension (s : ℕ → ℕ) (z : ℕ → ℂ) (w : ℂ) (n : ℕ) : ℂ := by
  classical
  exact if h : ∃ i, s i=n then z (Classical.choose h) else w

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialRiccatiSign
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The short initial shell turns the tiny free logarithmic slope strictly negative. -/

open Set
namespace DefocusingNLS

theorem radial_phase_nonneg (u v : ℝ → ℝ) (R U : ℝ)
    (hv : ContinuousOn v (Icc R U)) (hvR : 0 ≤ v R)
    (hvd : ∀ r ∈ Icc R U,
      HasDerivAt v (-(2*u r+11/r)*v r+3) r) :
    ∀ r ∈ Icc R U, 0 ≤ v r := by
  have h := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun r => -v r) (f' := fun r => -(-(2*u r+11/r)*v r+3))
    hv.neg (fun r hr => (hvd r ⟨hr.1,hr.2.le⟩).neg.hasDerivWithinAt)
    (B := fun _ => 0) (B' := fun _ => 0) (by linarith)
    (fun r => hasDerivAt_const r 0) (by
      intro r _ he
      have hz : v r=0 := by linarith
      simp only [hz,mul_zero,zero_add]
      norm_num)
  intro r hr
  have := h hr
  linarith

theorem radial_free_potential_lower (b r v : ℝ) (hb : (334/1000 : ℝ) ≤ b)
    (_hr : 0 ≤ r) (hr2 : r^2 ≤ (49/4 : ℝ)) (hv : 0 ≤ v) (hvu : v ≤ (543/2000 : ℝ)*r) :
    (18/100 : ℝ) < b+r^2/16-v^2 := by
  have hs : v^2 ≤ ((543/2000 : ℝ)*r)^2 :=
    pow_le_pow_left₀ hv hvu 2
  nlinarith

theorem radial_riccati_shell (u v : ℝ → ℝ) (b R S : ℝ)
    (hR : (3 : ℝ) ≤ R) (hRS : R ≤ S) (hwidth : S-R ≤ (1/1000 : ℝ))
    (hgap : (1/100000 : ℝ) ≤ S-R) (huc : ContinuousOn u (Icc R S))
    (hstart : u R ≤ (1/100000000 : ℝ))
    (hud : ∀ r ∈ Icc R S,
      HasDerivAt u (-(u r)^2-11/r*u r+(v r)^2-r^2/16-b) r)
    (hpot : ∀ r ∈ Icc R S, (18/100 : ℝ) < b+r^2/16-(v r)^2) :
    u S < 0 := by
  let B := fun r : ℝ => (1/100000000 : ℝ)-(r-R)/10
  have h := image_le_of_deriv_right_lt_deriv_boundary huc
    (fun r hr => (hud r ⟨hr.1,hr.2.le⟩).hasDerivWithinAt)
    (B := B) (B' := fun _ => -(1/10 : ℝ)) (by simpa [B] using hstart)
    (fun r => by
      convert (((hasDerivAt_id r).sub_const R).div_const 10).const_sub (1/100000000 : ℝ)
        using 1
      all_goals try with_reducible_and_instances rfl
      norm_num [B]) (by
      intro r hr he
      have hr0 : 0 < r := by linarith [hr.1]
      have hd : 0 ≤ 11/r := div_nonneg (by norm_num) hr0.le
      have hdu : 11/r ≤ (11/3 : ℝ) := (div_le_iff₀ hr0).mpr (by linarith [hr.1])
      have hul : -(1/1000 : ℝ) ≤ u r := by dsimp [B] at he <;> linarith [hr.2]
      have hmul := mul_le_mul_of_nonneg_left hul hd
      have hpotr := hpot r ⟨hr.1,hr.2.le⟩
      nlinarith [sq_nonneg (u r)])
  have hS := h ⟨hRS,le_rfl⟩
  dsimp [B] at hS
  linarith

theorem radial_riccati_nonpos (u v : ℝ → ℝ) (b S U : ℝ)
    (huc : ContinuousOn u (Icc S U)) (hstart : u S ≤ 0)
    (hud : ∀ r ∈ Icc S U,
      HasDerivAt u (-(u r)^2-11/r*u r+(v r)^2-r^2/16-b) r)
    (hpot : ∀ r ∈ Icc S U, 0 < b+r^2/16-(v r)^2) :
    ∀ r ∈ Icc S U, u r ≤ 0 := by
  apply image_le_of_deriv_right_lt_deriv_boundary huc
    (fun r hr => (hud r ⟨hr.1,hr.2.le⟩).hasDerivWithinAt)
    (B := fun _ => 0) (B' := fun _ => 0) hstart (fun r => hasDerivAt_const r 0)
  intro r hr he
  have hp := hpot r ⟨hr.1,hr.2.le⟩
  rw [he]
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeModulus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Modulus monotonicity and the exact normalization factor for the outgoing free H solution. -/

open Set
namespace DefocusingNLS

theorem complex_normSq_log_derivative (F : ℝ → ℂ) (r : ℝ) (f' : ℂ)
    (hd : HasDerivAt F f' r) (hn : F r ≠ 0) :
    HasDerivAt (fun t => Complex.normSq (F t))
      (2*Complex.normSq (F r)*(f'/F r).re) r := by
  apply (hasDerivAt_complex_normSq hd).congr_deriv
  have he : star (F r)*f' = ((‖F r‖^2 : ℝ) : ℂ)*(f'/F r) := by
    calc
      _ = (star (F r)*F r)*(f'/F r) := by field_simp [hn]
      _ = _ := by rw [Complex.star_def,Complex.conj_mul']; push_cast; rfl
  rw [he]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.normSq_eq_norm_sq]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolarBalance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The real and imaginary balances in the stationary amplitude-phase equation. -/

namespace DefocusingNLS

theorem radialPolar_real_balance (A A₁ A₂ w r b P : ℝ)
    (hA : -A₂-11/r*A₁+P*A=(b+r^2/16-w^2/4)*A) :
    A₂+11/r*A₁-A*((w-r/2)/2)^2-r/2*A*((w-r/2)/2)+b*A=P*A := by
  nlinarith

theorem radialPolar_imag_balance (A A₁ w w₁ r a : ℝ) (hA : A ≠ 0) (hr : r ≠ 0)
    (hw : w₁=6-2*a-11/r*w-2*w*A₁/A) :
    2*A₁*((w-r/2)/2)+A*((w₁-1/2)/2)+11/r*A*((w-r/2)/2)+r/2*A₁+a*A=0 := by
  rw [hw]
  field_simp [hA,hr]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolarDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Derivatives of the actual complex amplitude-phase reconstruction. -/

namespace DefocusingNLS

theorem radialPhaseExp_hasDerivAt (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) (r : ℝ) :
    HasDerivAt (fun t => Complex.exp (Complex.I*(φ t : ℂ)))
      (Complex.I*((deriv φ r : ℝ) : ℂ)*Complex.exp (Complex.I*(φ r : ℂ))) r := by
  convert! (((hφ r).hasDerivAt.ofReal_comp).const_mul Complex.I).cexp using 1
  all_goals try with_reducible_and_instances rfl
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolarJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A local first-order polar jet, requiring regularity only at the point in question. -/

namespace DefocusingNLS

noncomputable def radialPolarSlope (A D v φ : ℝ → ℝ) (r : ℝ) : ℂ :=
  ((D r : ℂ)+Complex.I*(A r : ℂ)*(v r : ℂ))*Complex.exp (Complex.I*(φ r : ℂ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarDerivativeBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform first and second derivative bounds from the exact radial integral equation. -/

open Set
namespace DefocusingNLS

theorem radial_scalar_forcing_bound (p : ℕ) (hp : 1 ≤ p) (R : ℝ) (A V : ℝ → ℝ)
    (hA : ∀ r ∈ Icc 0 R, A r ∈ Icc 0 1)
    (hP : ∀ r ∈ Icc 0 R, (A r)^(p-1) ≤ (1/2 : ℝ))
    (hV : ∀ r ∈ Icc 0 R, V r ∈ Icc (3/10 : ℝ) (1/2)) :
    ∀ r ∈ Icc 0 R, ‖(A r)^p-V r*A r‖ ≤ (1/2 : ℝ) := by
  intro r hr
  have ha := hA r hr
  have hpw := hP r hr
  have hv := hV r hr
  have he : (A r)^p=(A r)^(p-1)*A r := by
    rw [← pow_succ]
    congr 1
    omega
  rw [he,Real.norm_eq_abs]
  have hPn := pow_nonneg ha.1 (p-1)
  have hPV := mul_le_mul_of_nonneg_right hpw ha.1
  have hVV := mul_le_mul_of_nonneg_right hv.2 ha.1
  have hPA := mul_nonneg hPn ha.1
  have hVA := mul_nonneg (le_trans (by norm_num) hv.1) ha.1
  exact abs_le.2 ⟨by nlinarith [ha.2],by nlinarith [ha.2]⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialIntegralUniform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed radial integral is continuous for uniform convergence on its interval. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_integral_uniform (R : ℝ) (hR : 0 ≤ R) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ n, ContinuousOn (f n) (Icc 0 R)) (hg : ContinuousOn g (Icc 0 R))
    (hT : TendstoUniformlyOn f g atTop (Icc 0 R)) :
    TendstoUniformlyOn (fun n r => ∫ t in (0 : ℝ)..r, f n t)
      (fun r => ∫ t in (0 : ℝ)..r, g t) atTop (Icc 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε/(R+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδC : δ*(R+1)=ε := div_mul_cancel₀ _ (by linarith)
  have hevent := (Metric.tendstoUniformlyOn_iff.mp hT) δ hδ
  filter_upwards [hevent] with n hn r hr
  have hfn := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hr.1
    ((hf n).mono (fun t ht => ⟨ht.1,ht.2.trans hr.2⟩))
  have hgn := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hr.1
    (hg.mono (fun t ht => ⟨ht.1,ht.2.trans hr.2⟩))
  have hi : ‖∫ t in (0 : ℝ)..r, f n t-g t‖ ≤ δ*r := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := r) (C := δ) (f := fun t => f n t-g t) (fun t ht => by
        have htI : t ∈ Icc 0 R := ⟨(uIoc_of_le hr.1 ▸ ht).1.le, (uIoc_of_le hr.1 ▸ ht).2.trans hr.2⟩
        have he := (hn t htI).le
        rwa [dist_comm,dist_eq_norm] at he)
    simpa only [sub_zero,abs_of_nonneg hr.1] using hh
  rw [dist_comm,dist_eq_norm,← intervalIntegral.integral_sub hfn hgn]
  have hprod := mul_le_mul_of_nonneg_left hr.2 hδ.le
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressurePrimitive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual pressure has an exact radial primitive, whose limit follows from C1 convergence. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_uniform_product (R : ℝ) (f g : ℕ → ℝ → ℝ) (F G : ℝ → ℝ)
    (hf : TendstoUniformlyOn f F atTop (Icc 0 R))
    (hg : TendstoUniformlyOn g G atTop (Icc 0 R))
    (hF : ContinuousOn F (Icc 0 R)) (hG : ContinuousOn G (Icc 0 R)) :
    TendstoUniformlyOn (fun n r => f n r*g n r) (fun r => F r*G r) atTop (Icc 0 R) := by
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    (hf.tendstoLocallyUniformlyOn.mul₀ hg.tendstoLocallyUniformlyOn hF hG)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialModulusComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative direction of the free starting-radius perturbation. -/

open Set
namespace DefocusingNLS

theorem complex_norm_decrease_of_small_left_direction (z d : ℂ) (x : ℝ)
    (hx : 0 < x) (hxsmall : x ≤ (1/1000 : ℝ)) (hz : ‖z-1‖ ≤ (1/1000 : ℝ))
    (hdre : d.re ≤ -(16/100 : ℝ)*x) (hd : ‖d‖ ≤ (35/100 : ℝ)*x) :
    ‖z+d‖ < ‖z‖ := by
  have hc : (starRingEnd ℂ z*d).re=d.re+(starRingEnd ℂ (z-1)*d).re := by
    simp only [map_sub,map_one,sub_mul,one_mul,Complex.sub_re]
    ring
  have hcNorm : (starRingEnd ℂ (z-1)*d).re ≤ (1/1000 : ℝ)*‖d‖ := calc
    _ ≤ ‖starRingEnd ℂ (z-1)*d‖ := Complex.re_le_norm _
    _ = ‖z-1‖*‖d‖ := by rw [norm_mul,Complex.norm_conj]
    _ ≤ _ := mul_le_mul_of_nonneg_right hz (norm_nonneg d)
  have hcB : (starRingEnd ℂ z*d).re ≤ -(16/100 : ℝ)*x+(1/1000 : ℝ)*‖d‖ := by
    rw [hc]; linarith
  have hds : ‖d‖ ≤ (1/1000 : ℝ) := by nlinarith
  have hsq : ‖d‖^2 ≤ (1/1000 : ℝ)*‖d‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hds (norm_nonneg d)]
  have hid : ‖z+d‖^2=‖z‖^2+2*(starRingEnd ℂ z*d).re+‖d‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hlt : ‖z+d‖^2 < ‖z‖^2 := by nlinarith
  nlinarith [norm_nonneg (z+d),norm_nonneg z]

theorem radial_free_difference_direction (b δ v : ℝ) (d : ℂ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hδ : 0 ≤ δ) (hv : 0 ≤ v)
    (he : ‖d+(b : ℂ)/2*(δ : ℂ)^2+(b : ℂ)*(δ : ℂ)*(v : ℂ)‖ ≤
      (6/1000 : ℝ)*δ*(δ+v)) :
    d.re ≤ -(16/100 : ℝ)*δ*(δ+v) ∧ ‖d‖ ≤ (35/100 : ℝ)*δ*(δ+v) := by
  have hb0 : 0 ≤ b := by linarith [hb.1]
  let t := b/2*δ^2+b*δ*v
  have ht0 : 0 ≤ t := by dsimp [t] <;> positivity
  have heq : d+(b : ℂ)/2*(δ : ℂ)^2+(b : ℂ)*(δ : ℂ)*(v : ℂ)=d+(t : ℂ) := by
    dsimp [t]; push_cast <;> ring
  rw [heq] at he
  have htlo : (167/1000 : ℝ)*δ*(δ+v) ≤ t := by
    have h₁ := mul_le_mul_of_nonneg_right hb.1 (sq_nonneg δ)
    have h₂ := mul_le_mul_of_nonneg_right hb.1 (mul_nonneg hδ hv)
    dsimp [t]
    nlinarith [mul_nonneg hδ hv]
  have hthi : t ≤ (335/1000 : ℝ)*δ*(δ+v) := by
    have h₁ := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg δ)
    have h₂ := mul_le_mul_of_nonneg_right hb.2 (mul_nonneg hδ hv)
    dsimp [t]
    nlinarith [sq_nonneg δ]
  have hr := (Complex.re_le_norm (d+(t : ℂ))).trans he
  have hn : ‖d‖ ≤ ‖d+(t : ℂ)‖+t := by
    have hh := norm_sub_le (d+(t : ℂ)) (t : ℂ)
    simpa only [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht0] using hh
  simp only [Complex.add_re,Complex.ofReal_re] at hr
  constructor <;> nlinarith [mul_nonneg hδ hv,sq_nonneg δ]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerCompactness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform C¹ subsequence extraction for the inner amplitudes. -/

open Set Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS

/-- The exact bounds proved for inner profiles give compactness of their amplitude/derivative
pairs in the uniform topology. -/
theorem radial_inner_jet_subsequence (R : ℝ) (_hR : 1 ≤ R) (hR2 : R^2 ≤ 11)
    (H : ℕ → ℝ → ℝ) (hH : ∀ n, Differentiable ℝ (H n))
    (hDC : ∀ n, ContinuousOn (deriv (H n)) (Icc 0 R))
    (hB : ∀ n r, r ∈ Icc 0 R → ‖H n r‖ ≤ 1 ∧ ‖deriv (H n) r‖ ≤ r/24)
    (hL : ∀ n, LipschitzOnWith 1 (deriv (H n)) (Icc 0 R)) :
    ∃ J : (Icc (0 : ℝ) R) →ᵇ ℝ × ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun n (r : Icc (0 : ℝ) R) =>
        (H (φ n) r, deriv (H (φ n)) r)) J atTop := by
  have hR24 : R/24 ≤ 1 := by nlinarith [_hR,sq_nonneg (R-12)]
  have hA : ∀ n, LipschitzOnWith 1 (H n) (Icc 0 R) := by
    intro n
    apply (convex_Icc (0 : ℝ) R).lipschitzOnWith_of_nnnorm_deriv_le
      (fun r _ => hH n r)
    intro r hr
    change ‖deriv (H n) r‖₊ ≤ (1 : NNReal)
    have hb := (hB n r hr).2
    have hr24 : r/24 ≤ 1 := (div_le_div_of_nonneg_right hr.2 (by norm_num)).trans hR24
    exact_mod_cast hb.trans hr24
  let F : ℕ → (Icc (0 : ℝ) R) →ᵇ ℝ × ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun (r : Icc (0 : ℝ) R) => (H n r, deriv (H n) r),
        ((hH n).continuous.comp continuous_subtype_val).prodMk
          (continuousOn_iff_continuous_domRestrict.mp (hDC n))⟩
  have hFL : ∀ n, LipschitzWith 1 (F n) := by
    intro n
    change LipschitzWith 1 (fun (r : Icc (0 : ℝ) R) => (H n r, deriv (H n) r))
    simpa only [max_self,Set.domRestrict_apply] using (hA n).to_restrict.prodMk (hL n).to_restrict
  have hFB : ∀ n (r : Icc (0 : ℝ) R), ‖F n r‖ ≤ 1 := by
    intro n r
    change max ‖H n r‖ ‖deriv (H n) r‖ ≤ 1
    exact max_le (hB n r r.2).1
      ((hB n r r.2).2.trans ((div_le_div_of_nonneg_right r.2.2 (by norm_num)).trans hR24))
  have hEq : Equicontinuous ((↑) : range F → (Icc (0 : ℝ) R) → ℝ × ℝ) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ 1
    rintro ⟨f,n,rfl⟩
    exact hFL n
  have hC : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ × ℝ) 1)
      (isCompact_closedBall _ _) (range F)
      (by
        rintro f r ⟨n,rfl⟩
        simpa only [Metric.mem_closedBall,dist_zero_right] using hFB n r) hEq
  obtain ⟨J,_,φ,hφ,hT⟩ := hC.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨J,φ,hφ,?_⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hT

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureDecay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The high power pressure vanishes uniformly wherever the limiting amplitude is below one. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_pressure_uniform_decay {s : Set ℝ} (p : ℕ → ℕ)
    (hp : Tendsto p atTop atTop) (H : ℕ → ℝ → ℝ) (A : ℝ → ℝ)
    (hH : ∀ n r, r ∈ s → 0 ≤ H n r)
    (hT : TendstoUniformlyOn H A atTop s)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hA : ∀ r ∈ s, A r ≤ q) :
    TendstoUniformlyOn (fun n r => (H n r)^(p n-1)) (fun _ => 0) atTop s := by
  let q' := (q+1)/2
  have hq'0 : 0 ≤ q' := by dsimp [q'] <;> linarith
  have hq'1 : q' < 1 := by dsimp [q'] <;> linarith
  have hgap : 0 < q'-q := by dsimp [q'] <;> linarith
  have hb : ∀ᶠ n in atTop, ∀ r ∈ s, H n r ≤ q' := by
    have ht := (Metric.tendstoUniformlyOn_iff.mp hT) (q'-q) hgap
    filter_upwards [ht] with n hn r hr
    have hd := hn r hr
    rw [Real.dist_eq] at hd
    have he := (abs_lt.mp hd).1
    have ha := hA r hr
    linarith
  have hpow : Tendsto (fun n => q'^(p n-1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq'0 hq'1).comp ((tendsto_sub_atTop_nat 1).comp hp)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hεn : ∀ᶠ n in atTop, q'^(p n-1) < ε := hpow.eventually (Iio_mem_nhds hε)
  filter_upwards [hb,hεn] with n hn hεn r hr
  rw [dist_zero_left,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hH n r hr) _)]
  exact (pow_le_pow_left₀ (hH n r hr) (hn r hr) _).trans_lt hεn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTailDecrease
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive free tail is strictly decreasing after leaving the core. -/

open Set
namespace DefocusingNLS

theorem radial_free_tail_decreasing (ρ R : ℝ) (hρ : 0 < ρ) (hρR : ρ < R)
    (A D V : ℝ → ℝ) (hA : Continuous A) (hD : Continuous D)
    (hAN : ∀ r ∈ Ioo ρ R, 0 < A r) (hVN : ∀ r ∈ Ioo ρ R, 0 < V r)
    (hAD : ∀ r ∈ Ioo ρ R, HasDerivAt A (D r) r)
    (hDE : ∀ r ∈ Ioo ρ R, HasDerivAt D (-11/r*D r-V r*A r) r)
    (hDρ : D ρ=0) :
    (∀ r ∈ Ioo ρ R, D r < 0) ∧ StrictAntiOn A (Icc ρ R) := by
  let F := fun r : ℝ => r^11*D r
  have hF : ∀ r ∈ Ioo ρ R, HasDerivAt F (-(r^11*V r*A r)) r := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt (hρ.trans hr.1)
    convert! ((hasDerivAt_id r).pow 11).mul (hDE r hr) using 1
    all_goals try with_reducible_and_instances rfl
    simp only [Pi.pow_apply,id_eq,mul_one]
    field_simp [hr0]
    ring
  have hFA : StrictAntiOn F (Icc ρ R) :=
    strictAntiOn_of_deriv_neg (convex_Icc ρ R)
      ((continuous_id.pow 11).mul hD).continuousOn (by
        intro r hr
        rw [interior_Icc] at hr
        rw [(hF r hr).deriv]
        exact neg_lt_zero.mpr (mul_pos (mul_pos (pow_pos (hρ.trans hr.1) 11) (hVN r hr)) (hAN r hr)))
  have hDn : ∀ r ∈ Ioo ρ R, D r < 0 := by
    intro r hr
    have hlt := hFA (show ρ ∈ Icc ρ R from ⟨le_rfl,hρR.le⟩) ⟨hr.1.le,hr.2.le⟩ hr.1
    change r^11*D r < ρ^11*D ρ at hlt
    rw [hDρ,mul_zero] at hlt
    have hp : 0 < r^11 := pow_pos (hρ.trans hr.1) 11
    nlinarith
  refine ⟨hDn,strictAntiOn_of_deriv_neg (convex_Icc ρ R) hA.continuousOn ?_⟩
  intro r hr
  rw [interior_Icc] at hr
  rw [(hAD r hr).deriv]
  exact hDn r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialLimitUniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniqueness and subsequence criteria for the C1 core limit. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_derivative_limit_unique (R : ℝ) (hR : 0 < R)
    (A B D E : ℝ → ℝ) (hD : Continuous D) (hE : Continuous E)
    (hAB : EqOn A B (Icc 0 R))
    (hAD : ∀ r ∈ Ioo 0 R, HasDerivAt A (D r) r)
    (hBE : ∀ r ∈ Ioo 0 R, HasDerivAt B (E r) r) : EqOn D E (Icc 0 R) := by
  have hi : Ioo 0 R ⊆ {r | D r=E r} := by
    intro r hr
    have hd : HasDerivAt B (D r) r := (hAD r hr).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
      exact (hAB ⟨ht.1.le,ht.2.le⟩).symm)
    exact hd.unique (hBE r hr)
  have hc := closure_minimal hi (isClosed_eq hD hE)
  rw [closure_Ioo hR.ne] at hc
  exact hc

theorem radial_uniform_limit_of_subsequences {ι : Type*} {s : Set ι}
    (H : ℕ → ι → ℝ) (A : ι → ℝ)
    (hs : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ ms : ℕ → ℕ, TendstoUniformlyOn (fun n => H (ns (ms n))) A atTop s) :
    TendstoUniformlyOn H A atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  have hf : ∃ᶠ n in atTop, ¬∀ r ∈ s, dist (A r) (H n r) < ε := by
    simpa only [Filter.Frequently,not_not] using hn
  obtain ⟨ns,hns,hbad⟩ := exists_seq_forall_of_frequently hf
  obtain ⟨ms,hms⟩ := hs ns hns
  have hgood := (Metric.tendstoUniformlyOn_iff.mp hms) ε hε
  obtain ⟨n,hn⟩ := hgood.exists
  exact hbad (ms n) hn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPlateauPotential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact plateau potential and derivative identities, including both endpoints. -/

open Set
namespace DefocusingNLS

theorem radial_plateau_derivative_zero (l : ℝ) (hl : 0 < l) (A D : ℝ → ℝ)
    (hD : Continuous D) (hA : EqOn A (fun _ => 1) (Icc 0 l))
    (hAD : ∀ r ∈ Ioo 0 l, HasDerivAt A (D r) r) : EqOn D (fun _ => 0) (Icc 0 l) :=
  radial_derivative_limit_unique l hl A (fun _ => 1) D (fun _ => 0) hD continuous_const hA hAD
    (fun r _ => hasDerivAt_const r (1 : ℝ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexConvergence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the actual complex amplitude-phase jets. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_uniform_complex_product (R : ℝ) (f g : ℕ → ℝ → ℂ) (F G : ℝ → ℂ)
    (hf : TendstoUniformlyOn f F atTop (Icc 0 R))
    (hg : TendstoUniformlyOn g G atTop (Icc 0 R))
    (hF : ContinuousOn F (Icc 0 R)) (hG : ContinuousOn G (Icc 0 R)) :
    TendstoUniformlyOn (fun n r => f n r*g n r) (fun r => F r*G r) atTop (Icc 0 R) := by
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    (hf.tendstoLocallyUniformlyOn.mul₀ hg.tendstoLocallyUniformlyOn hF hG)

theorem radial_uniform_ofReal {s : Set ℝ} (f : ℕ → ℝ → ℝ) (F : ℝ → ℝ)
    (h : TendstoUniformlyOn f F atTop s) :
    TendstoUniformlyOn (fun n r => (f n r : ℂ)) (fun r => (F r : ℂ)) atTop s := by
  exact Complex.isometry_ofReal.uniformContinuous.comp_tendstoUniformlyOn h

theorem radial_uniform_phase_exp {s : Set ℝ} (f : ℕ → ℝ → ℝ) (F : ℝ → ℝ)
    (h : TendstoUniformlyOn f F atTop s) :
    TendstoUniformlyOn (fun n r => Complex.exp (Complex.I*(f n r : ℂ)))
      (fun r => Complex.exp (Complex.I*(F r : ℂ))) atTop s := by
  have hi : Isometry (fun t : ℝ => Complex.I*(t : ℂ)) := by
    rw [isometry_iff_dist_eq]
    intro x y
    simp only [dist_eq_norm,← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_I,
      one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually
    (Eventually.of_forall (fun _ _ _ => by simp)) (fun _ _ => by simp)
    (UniformContinuousOn.cexp 0) (hi.uniformContinuous.comp_tendstoUniformlyOn h)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual physical inner and outer boundary values and derivatives agree. -/

open Filter
namespace DefocusingNLS

noncomputable def radialPhysicalExteriorSlope (ν : ℂ) (Z : ℝ → ℂ × ℂ) (r : ℝ) : ℂ :=
  Complex.exp (ν*(Real.log r : ℂ))/(r : ℂ)*(ν*(Z (Real.log r)).1+(Z (Real.log r)).2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhysicalFactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Elementary norm identities for the radial complex power. -/

namespace DefocusingNLS

theorem radialPhysicalFactor_norm (ν : ℂ) (r : ℝ) (hr : 0 < r) :
    ‖Complex.exp (ν*(Real.log r : ℂ))‖ = r^ν.re := by
  rw [Complex.norm_exp,Real.rpow_def_of_pos hr]
  congr 1
  simp [Complex.mul_re,mul_comm]

theorem radialPhysicalFactor_norm_power (k : ℕ) (hk : 0 < k) (b r : ℝ) (hr : 0 < r) :
    ‖Complex.exp ((-1/(k : ℂ)+2*Complex.I*(b : ℂ))*(Real.log r : ℂ))‖^(2*k)=1/r^2 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  have he : ((-1/(k : ℂ)+2*Complex.I*(b : ℂ))*(Real.log r : ℂ)).re=
      -(Real.log r)/(k : ℝ) := by
    simp [Complex.mul_re,Complex.mul_im,Complex.div_re]
    field_simp
  rw [Complex.norm_exp,he,← Real.exp_nat_mul]
  have hexp : ((2*k : ℕ) : ℝ)*(-(Real.log r)/(k : ℝ))=-(2*Real.log r) := by
    push_cast
    field_simp
  rw [hexp,Real.exp_neg,two_mul,Real.exp_add,Real.exp_log hr]
  simp [pow_two,one_div]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The regular complex radial flux identity, including its vanishing endpoint at zero. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def radialComplexFlux (Q : ℝ → ℂ) (r : ℝ) : ℂ :=
  (r : ℂ)^11*Complex.exp (Complex.I*(r^2/4 : ℝ))*deriv Q r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSquareRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The squared-radius profile has a regular first derivative at the origin. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def radialSquareProfile (Q : ℝ → ℂ) (x : ℝ) : ℂ := Q (Real.sqrt x)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDifferentiateIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Differentiating the regular radial integral along a one-sided interval. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_hasDerivWithinAt_integral (F : ℝ → ℝ → ℂ) (D : ℝ → ℂ)
    (s : Set ℝ) (x₀ C : ℝ)
    (hF : ∀ x ∈ s, IntegrableOn (F x) (Icc (0 : ℝ) 1))
    (hF₀ : IntegrableOn (F x₀) (Icc (0 : ℝ) 1))
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun x => F x t) (D t) s x₀)
    (hB : ∀ᶠ x in nhdsWithin x₀ (s \ {x₀}),
      ∀ t ∈ Icc (0 : ℝ) 1, ‖slope (fun y => F y t) x₀ x‖ ≤ C) :
    HasDerivWithinAt (fun x => ∫ t in Icc (0 : ℝ) 1, F x t)
      (∫ t in Icc (0 : ℝ) 1, D t) s x₀ := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have hm : ∀ᶠ x in nhdsWithin x₀ (s \ {x₀}),
      AEStronglyMeasurable (fun t => slope (fun y => F y t) x₀ x) μ := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ((hF x hx.1).aestronglyMeasurable.sub hF₀.aestronglyMeasurable).const_smul _
  have hb : ∀ᶠ x in nhdsWithin x₀ (s \ {x₀}),
      ∀ᵐ t ∂μ, ‖slope (fun y => F y t) x₀ x‖ ≤ C := by
    filter_upwards [hB] with x hx
    exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hx)
  have hd : ∀ᵐ t ∂μ, Tendsto (fun x => slope (fun y => F y t) x₀ x)
      (nhdsWithin x₀ (s \ {x₀})) (nhds (D t)) := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    exact Eventually.of_forall (fun t ht => hasDerivWithinAt_iff_tendsto_slope.mp (hD t ht))
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun _ => C) hm hb (integrableOn_const (by simp)) hd
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [slope_def_module]
  rw [integral_smul,integral_sub (hF x hx.1) hF₀]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialRectangleIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity and first differentiation of the origin integral on a closed rectangle. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_rectangle_integral_hasDerivWithinAt (R : ℝ) (_hR : 0 ≤ R)
    (F D : ℝ × ℝ → ℂ)
    (hF : ContinuousOn F (Icc 0 R ×ˢ Icc 0 1))
    (hD : ContinuousOn D (Icc 0 R ×ˢ Icc 0 1))
    (hd : ∀ x ∈ Icc 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y => F (y,t)) (D (x,t)) (Icc 0 R) x)
    (x₀ : ℝ) (hx₀ : x₀ ∈ Icc 0 R) :
    HasDerivWithinAt (fun x => ∫ t in Icc (0 : ℝ) 1, F (x,t))
      (∫ t in Icc (0 : ℝ) 1, D (x₀,t)) (Icc 0 R) x₀ := by
  have hI (x : ℝ) (hx : x ∈ Icc 0 R) : IntegrableOn (fun t => F (x,t)) (Icc (0 : ℝ) 1) :=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hx,ht⟩)).integrableOn_compact isCompact_Icc
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hD
  let C := max B 0
  have hDC (x : ℝ) (hx : x ∈ Icc 0 R) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖D (x,t)‖ ≤ C := (hB (x,t) ⟨hx,ht⟩).trans (le_max_left _ _)
  apply radial_hasDerivWithinAt_integral (fun x t => F (x,t)) (fun t => D (x₀,t))
    (Icc 0 R) x₀ C hI (hI x₀ hx₀) (hd x₀ hx₀)
  filter_upwards [self_mem_nhdsWithin] with x hx t ht
  have hne : x-x₀ ≠ 0 := sub_ne_zero.mpr (by simpa only [mem_singleton_iff] using hx.2)
  have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => hd y hy t ht) (fun y hy => hDC y hy t ht) (convex_Icc 0 R) hx₀ hx.1
  rw [slope_def_module,norm_smul,norm_inv,inv_mul_eq_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr hne)).2 (by simpa only [mul_comm] using hl)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicTestSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact annular harmonic tests

A compact scalar test in the positive squared radius removes the apparent
singularity of a degree-zero angular extension at the origin.
-/

open Set Filter Topology
open scoped ContDiff SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def squaredHarmonicTest (ψ : 𝓢(ℝ, ℂ)) (Y : E → ℂ) (x : E) : ℂ :=
  ψ (‖x‖ ^ 2) * Y x

theorem squaredHarmonicTest_contDiff (ψ : 𝓢(ℝ, ℂ)) (Y : E → ℂ)
    (hs : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x) :
    ContDiff ℝ ∞ (squaredHarmonicTest ψ Y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hz : (0 : ℝ) ∉ tsupport ψ := fun h => (lt_irrefl 0) (Set.mem_Ioi.mp (hs h))
    have he : (fun y : E => ψ (‖y‖ ^ 2)) =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) := by
      have ht := (notMem_tsupport_iff_eventuallyEq.mp hz)
      have hn : Tendsto (fun y : E => ‖y‖ ^ 2) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous (fun y : E => ‖y‖ ^ 2) := by fun_prop
        simpa only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
          hcont.tendsto (0 : E)
      exact ht.comp_tendsto hn
    have he' : squaredHarmonicTest ψ Y =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) := by
      filter_upwards [he] with y hy
      simp only [squaredHarmonicTest, hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he'
  · exact ((ψ.smooth ⊤).contDiffAt.comp x (contDiff_norm_sq ℝ).contDiffAt).mul (hY x hx)

theorem squaredHarmonicTest_hasCompactSupport (ψ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport ψ) (Y : E → ℂ) :
    HasCompactSupport (squaredHarmonicTest ψ Y) := by
  obtain ⟨B, hB⟩ := hc.isBounded.exists_norm_le
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (max B 1))
  intro x hx
  have hψ : ψ (‖x‖ ^ 2) ≠ 0 := by
    intro hz
    exact hx (by simp [squaredHarmonicTest, hz])
  have hs := hB (‖x‖ ^ 2) (subset_tsupport ψ (Function.mem_support.mpr hψ))
  have hs' : ‖x‖ ^ 2 ≤ B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖x‖))] using hs
  change dist x 0 ≤ max B 1
  rw [dist_zero_right]
  have hb := le_max_left B (1 : ℝ)
  have hb1 := le_max_right B (1 : ℝ)
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- The actual Schwartz test used in the Cartesian weak equation. -/
noncomputable def squaredHarmonicSchwartz (ψ : 𝓢(ℝ, ℂ)) (Y : E → ℂ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x) : 𝓢(E, ℂ) :=
  (squaredHarmonicTest_hasCompactSupport ψ hc Y).toSchwartzMap
    (squaredHarmonicTest_contDiff ψ Y hs hY)

@[simp] theorem squaredHarmonicSchwartz_apply (ψ : 𝓢(ℝ, ℂ)) (Y : E → ℂ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x) (x : E) :
    squaredHarmonicSchwartz ψ Y hc hs hY x = ψ (‖x‖ ^ 2) * Y x := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialSquareTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Every annular test is a smooth test of the squared radius

The scalar test vanishes near zero, so its square-root pullback is smooth
on the whole line. This removes the squared-radius restriction in the
Cartesian-to-radial weak Laplacian identity.
-/

open Set Filter Topology
open scoped ContDiff SchwartzMap

namespace DefocusingNLS

noncomputable def radialSquarePullback (φ : 𝓢(ℝ, ℂ)) (s : ℝ) : ℂ :=
  φ (Real.sqrt s)

theorem radialSquarePullback_contDiff (φ : 𝓢(ℝ, ℂ))
    (hs : tsupport φ ⊆ Ioi (0 : ℝ)) :
    ContDiff ℝ ∞ (radialSquarePullback φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases hz : s = 0
  · subst s
    have hzero : (0 : ℝ) ∉ tsupport φ := fun h => (lt_irrefl 0) (Set.mem_Ioi.mp (hs h))
    have he : radialSquarePullback φ =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) := by
      have ht := notMem_tsupport_iff_eventuallyEq.mp hzero
      have hsqrt : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto (0 : ℝ)
      exact ht.comp_tendsto hsqrt
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (φ.smooth ⊤).contDiffAt.comp s (Real.contDiffAt_sqrt hz)

theorem radialSquarePullback_hasCompactSupport (φ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi (0 : ℝ)) :
    HasCompactSupport (radialSquarePullback φ) := by
  obtain ⟨B, hB⟩ := hc.isBounded.exists_norm_le
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ) ((max B 1) ^ 2))
  intro s hs'
  have hφ : Real.sqrt s ∈ Function.support φ := hs'
  have hpos : 0 < s := Real.sqrt_pos.mp (hs (subset_tsupport φ hφ))
  have hb : Real.sqrt s ≤ max B 1 := by
    have := hB (Real.sqrt s) (subset_tsupport φ hφ)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s)] using
      this.trans (le_max_left B 1)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg s) hb 2
  rw [Real.sq_sqrt hpos.le] at hsq
  simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_pos hpos] using hsq

noncomputable def radialSquareSchwartz (φ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi (0 : ℝ)) : 𝓢(ℝ, ℂ) :=
  (radialSquarePullback_hasCompactSupport φ hc hs).toSchwartzMap
    (radialSquarePullback_contDiff φ hs)

@[simp] theorem radialSquareSchwartz_apply (φ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi (0 : ℝ)) (s : ℝ) :
    radialSquareSchwartz φ hc hs s = φ (Real.sqrt s) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialMeasure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact radial Jacobian and Schwartz radial tests in dimension twelve -/

open MeasureTheory Set LineDeriv
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

/-- Absorb the twelve-dimensional radial Jacobian into a Schwartz test. -/
noncomputable def radialWeightedSchwartzTest (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun r : ℝ => (r : ℂ) ^ (11 : ℕ)) ψ

@[simp] theorem radialWeightedSchwartzTest_apply (ψ : 𝓢(ℝ, ℂ)) (r : ℝ) :
    radialWeightedSchwartzTest ψ r = (r : ℂ) ^ (11 : ℕ) * ψ r := by
  exact SchwartzMap.smulLeftCLM_apply_apply
    (Function.Complex.hasTemperateGrowth_ofReal.pow 11) ψ r

/-- The transposed radial derivative includes the exact Jacobian. -/
noncomputable def radialTransposedTest (N : ℕ) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  ∂^{fun _ : Fin N => (1 : ℝ)} (radialWeightedSchwartzTest ψ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicSmoothness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smooth exterior regularity of projected eigenfunctions

The C² angular coefficients satisfy a smooth first-order system away from
zero. The ODE regularity theorem supplies all higher derivatives.
-/

open Set
open scoped ContDiff

namespace DefocusingNLS

local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def harmonicRadialState (f g : ℝ → ℂ) (r : ℝ) : E₄ :=
  ((f r, deriv f r), (g r, deriv g r))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRegularState
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The regular solution as an exact first-order four-component spectral state. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralRegularField (d : ℕ) (A B cp cm : ℂ) (r : ℝ) (Z : E₄) : E₄ :=
  ((Z.1.2,-((d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2)*Z.1.2+A*Z.1.1+B*Z.2.1-cp*Z.1.1),
   (Z.2.2,-((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)*Z.2.2+
     star B*Z.1.1+star A*Z.2.1-cm*Z.2.1))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRegularUniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniqueness of the regular four-component equation on an annulus away from zero. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def spectralRegularFieldBound (d : ℕ) (A B cp cm : ℂ) (r : ℝ) : ℝ :=
  1+‖(d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2‖+
    ‖(d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2‖+‖A‖+‖B‖+‖cp‖+‖cm‖

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWeightedFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact weighted velocity divergence identity for the true stationary profile. -/

namespace DefocusingNLS
open Set
open scoped ContDiff

noncomputable def radialWeightedFlux (Q : ℝ → ℂ) (r : ℝ) : ℝ :=
  r/2*Complex.normSq (Q r)+2*(star (Q r)*deriv Q r).im

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFieldParameterLimit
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

noncomputable def circularExponentDifference (νp νm μp μm : ℂ) : ℝ :=
  2*‖νp-μp‖+‖νp*(νp+10)-μp*(μp+10)‖+
  (2*‖νm-μm‖+‖νm*(νm+10)-μm*(μm+10)‖)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzOuterAnnulusSampling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The outer annulus in the uniform cutoff estimate

The radius-R annulus with L ≤ R ≤ 2L is reduced to a bounded dilation at
effective period one.  This covers the final annulus in a dyadic decomposition.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def schwartzDoubleScale (χ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((Units.mk0 (2 : ℝ) (by norm_num)) • ContinuousLinearEquiv.refl ℝ E) χ

@[simp] theorem schwartzDoubleScale_apply (χ : 𝓢(E, ℂ)) (x : E) :
    schwartzDoubleScale χ x = χ ((2 : ℝ) • x) := by simp [schwartzDoubleScale]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialLogNormDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Homogeneous derivative estimates for the logarithmic radial coordinate. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radial_iteratedFDeriv_comp_pos_smul (f : E → ℝ) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (fun z => f (r • z)) x =
      r^k • iteratedFDeriv ℝ k f (r • x) := by
  let e : E ≃L[ℝ] E := (Units.mk0 r hr.ne') • ContinuousLinearEquiv.refl ℝ E
  have he := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (x := x) (mem_univ (e x)) k
  simp only [preimage_univ,iteratedFDerivWithin_univ] at he
  change iteratedFDeriv ℝ k (fun z => f (r • z)) x = _ at he
  rw [he]
  ext v
  change (iteratedFDeriv ℝ k f (r • x)) (fun i => r • v i) =
    r^k • (iteratedFDeriv ℝ k f (r • x)) v
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

theorem radialLogNorm_contDiffAt (x : E) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : E => Real.log ‖y‖) x :=
  (contDiffAt_norm ℝ hx).log (norm_ne_zero_iff.mpr hx)

theorem radialLogNorm_derivative_scaling (r : ℝ) (hr : 0 < r) (x : E) (hx : x ≠ 0)
    (k : ℕ) (hk : 0 < k) :
    r^k • iteratedFDeriv ℝ k (fun y : E => Real.log ‖y‖) (r • x) =
      iteratedFDeriv ℝ k (fun y : E => Real.log ‖y‖) x := by
  have he : (fun y : E => Real.log ‖r • y‖) =ᶠ[nhds x]
      (fun y : E => Real.log r + Real.log ‖y‖) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,Real.log_mul hr.ne'
      (norm_ne_zero_iff.mpr hy)]
  rw [← radial_iteratedFDeriv_comp_pos_smul _ r hr k x,
    (he.iteratedFDeriv ℝ k).eq_of_nhds]
  rw [fun_iteratedFDeriv_add_apply contDiffAt_const
    ((radialLogNorm_contDiffAt x hx).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)),
    iteratedFDeriv_const_of_ne (Nat.ne_of_gt hk)]
  simp only [Pi.zero_apply,zero_add]

theorem radialLogNorm_derivative_bound (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, x ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun y : E => Real.log ‖y‖) x‖ ≤
        C*‖x‖^(-(k : ℝ)) := by
  have hc : ContinuousOn (iteratedFDeriv ℝ k (fun y : E => Real.log ‖y‖))
      (Metric.sphere (0 : E) 1) := by
    intro x hx
    have hn : ‖x‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hx
    exact ((radialLogNorm_contDiffAt x (by intro hz; simp [hz] at hn)).continuousAt_iteratedFDeriv
      (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖=1 := by
    simp only [u,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_cancel₀ hr.ne']
  have hu0 : u ≠ 0 := by intro hz; simp [hz] at hu
  have hxu : ‖x‖ • u=x := by
    simp only [u,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hs := congrArg norm (radialLogNorm_derivative_scaling ‖x‖ hr u hu0 k hk)
  rw [hxu,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr k)] at hs
  have hb := (hC u (by simpa only [Metric.mem_sphere,dist_zero_right] using hu)).trans
    (le_max_left C 0)
  rw [← hs] at hb
  rw [Real.rpow_neg hr.le,Real.rpow_natCast]
  simpa only [div_eq_mul_inv] using
    (le_div_iff₀ (pow_pos hr k)).mpr (by simpa only [mul_comm] using hb)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCartesianSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Cartesian symbol estimates obtained from the actual outgoing expansion. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radial_log_composition_symbol (H : ℝ → ℂ) (L σ : ℝ)
    (hH : ContDiffOn ℝ ∞ H (Ioi L))
    (hb : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv i H t‖ ≤ C*Real.exp (σ*t)) (k : ℕ) :
    ∃ D R : ℝ, 0 ≤ D ∧ 0 < R ∧ ∀ y : E, R ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (fun x : E => H (Real.log ‖x‖)) y‖ ≤
        D*‖y‖^(σ-(k : ℝ)) := by
  choose C hC hbound using hb
  have he : ∀ᶠ t in atTop, ∀ i ∈ Finset.range (k+1),
      ‖iteratedDeriv i H t‖ ≤ C i*Real.exp (σ*t) :=
    (eventually_all_finset _).mpr (fun i _ => hbound i)
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  choose B hB hlog using (fun j : ℕ => radialLogNorm_derivative_bound (j+1) (by omega))
  let A := ∑ i ∈ Finset.range (k+1), C i
  let D := 1+∑ i ∈ Finset.range k, B i
  let U := max T (L+1)
  let S : Set E := {y | Real.exp U < ‖y‖}
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => hC i)
  have hD : 1 ≤ D := by
    dsimp [D]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hB i))
  have hS : IsOpen S := isOpen_lt continuous_const continuous_norm
  have hSL (y : E) (hy : y ∈ S) : L < Real.log ‖y‖ := by
    have hl := Real.log_lt_log (Real.exp_pos U) hy
    rw [Real.log_exp] at hl
    exact lt_trans (lt_of_lt_of_le (by linarith : L < L+1) (le_max_right _ _)) hl
  have hSy (y : E) (hy : y ∈ S) : y ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos U).trans hy)
  have hf : ContDiffOn ℝ ∞ (fun y : E => Real.log ‖y‖) S :=
    fun y hy => (radialLogNorm_contDiffAt y (hSy y hy)).contDiffWithinAt
  have hm : MapsTo (fun y : E => Real.log ‖y‖) S (Ioi L) := hSL
  refine ⟨(k.factorial : ℝ)*A*D^k,Real.exp (U+1),by positivity,Real.exp_pos _,?_⟩
  intro y hy
  have hyS : y ∈ S :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith : U < U+1)) hy
  have hyr : 0 < ‖y‖ := norm_pos_iff.mpr (hSy y hyS)
  have hyL : L < Real.log ‖y‖ := hSL y hyS
  have hyT : T ≤ Real.log ‖y‖ := by
    have hl := Real.log_lt_log (Real.exp_pos U) hyS
    rw [Real.log_exp] at hl
    exact (le_max_left _ _).trans hl.le
  have houter (i : ℕ) (hi : i ≤ k) :
      ‖iteratedFDerivWithin ℝ i H (Ioi L) (Real.log ‖y‖)‖ ≤
        A*Real.exp (σ*Real.log ‖y‖) := by
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi hyL,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hmem : i ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
    exact (hT _ hyT i hmem).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hC j) hmem) (Real.exp_pos _).le)
  have hinner (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
      ‖iteratedFDerivWithin ℝ i (fun x : E => Real.log ‖x‖) S y‖ ≤ (D/‖y‖)^i := by
    rw [iteratedFDerivWithin_of_isOpen i hS hyS]
    have hmem : i-1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hBi : B (i-1) ≤ D := by
      have hh := Finset.single_le_sum (fun j _ => hB j) hmem
      dsimp [D]
      linarith
    have hpow : B (i-1) ≤ D^i := hBi.trans (le_self_pow₀ hD (by omega))
    have hh := hlog (i-1) y (hSy y hyS)
    rw [show i-1+1=i by omega] at hh
    apply hh.trans
    calc
      B (i-1)*‖y‖^(-(i : ℝ)) ≤ D^i*‖y‖^(-(i : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hyr.le _)
      _ = (D/‖y‖)^i := by rw [Real.rpow_neg hyr.le,Real.rpow_natCast,div_pow,div_eq_mul_inv]
  have hh := norm_iteratedFDerivWithin_comp_le hH hf (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
    isOpen_Ioi.uniqueDiffOn hS.uniqueDiffOn hm hyS houter hinner
  rw [iteratedFDerivWithin_of_isOpen k hS hyS] at hh
  apply hh.trans_eq
  have hrpow : Real.exp (σ*Real.log ‖y‖)=‖y‖^σ := by
    rw [Real.rpow_def_of_pos hyr]
    congr 1
    ring
  rw [hrpow,div_pow,Real.rpow_sub hyr,Real.rpow_natCast]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Full physical symbol bounds and homogeneous-space membership for the matched profile. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radial_symbol_extend_to_unit (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (k : ℕ) (σ D R : ℝ)
    (hb : ∀ y : E, R ≤ ‖y‖ → ‖iteratedFDeriv ℝ k Q y‖ ≤ D*‖y‖^σ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : E, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k Q y‖ ≤ B*‖y‖^σ := by
  let S : Set E := Metric.closedBall 0 (max 1 R) ∩ {y | 1 ≤ ‖y‖}
  have hs : IsCompact S := (isCompact_closedBall (0 : E) (max 1 R)).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hnonzero (y : E) (hy : y ∈ S) : ‖y‖ ≠ 0 := by
    have h : 1 ≤ ‖y‖ := hy.2
    linarith
  have hc : ContinuousOn (fun y : E => ‖y‖^(-σ)*‖iteratedFDeriv ℝ k Q y‖) S :=
    (continuous_norm.continuousOn.rpow_const (fun y hy => Or.inl (hnonzero y hy))).mul
      ((hQ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)).continuous_iteratedFDeriv'.norm.continuousOn)
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨max (max C 0) D,(le_max_right C 0).trans (le_max_left _ _),?_⟩
  intro y hy
  have hr : 0 < ‖y‖ := by linarith
  by_cases hlarge : R ≤ ‖y‖
  · exact (hb y hlarge).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hr.le _))
  · have hmem : y ∈ S := ⟨by
        simp only [Metric.mem_closedBall,dist_zero_right]
        exact (lt_of_not_ge hlarge).le.trans (le_max_right _ _),hy⟩
    have hbC : ‖y‖^(-σ)*‖iteratedFDeriv ℝ k Q y‖ ≤ C := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hr.le _) (norm_nonneg _))] using hC y hmem
    have hbC' := mul_le_mul_of_nonneg_right hbC (Real.rpow_nonneg hr.le σ)
    have hcancel : ‖y‖^(-σ)*‖y‖^σ=1 := by
      rw [← Real.rpow_add hr,neg_add_cancel,Real.rpow_zero]
    have hbC'' : ‖iteratedFDeriv ℝ k Q y‖ ≤ C*‖y‖^σ := by
      calc
        _ = (‖y‖^(-σ)*‖iteratedFDeriv ℝ k Q y‖)*‖y‖^σ := by
          rw [mul_right_comm, hcancel,one_mul]
        _ ≤ _ := hbC'
    exact hbC''.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C 0).trans (le_max_left _ _)) (Real.rpow_nonneg hr.le _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialHardyWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial Hardy weight in dimension twelve, with its exact flux derivative. -/

open scoped ContDiff
namespace DefocusingNLS

noncomputable def radialHardyWeight (a r : ℝ) : ℝ := (1+r^2)^(-2*a)

noncomputable def radialHardyFlux (a r : ℝ) : ℝ := r^10*radialHardyWeight a r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralQuotientJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact exterior jet after dividing an outgoing column by the background profile. -/

namespace DefocusingNLS

noncomputable def spectralQuotientJet (ν : ℂ) (Y Q : ℝ → ℂ × ℂ) (r : ℝ) : ℂ × ℂ :=
  let y := Y (Real.log r)
  let q := Q (Real.log r)
  let A := Complex.exp (ν*(Real.log r : ℂ))
  (A*(y.1*q.1⁻¹),A/(r : ℂ)*((ν*y.1+y.2)*q.1⁻¹-y.1*q.2*(q.1⁻¹)^2))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLowerOrderOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The lower-order weak operator from volume and boundary observations.
The two real multipliers are the mass and weighted radial flux. The boundary
operator contains the outgoing Robin matrix and its transport correction. -/

open InnerProductSpace
namespace DefocusingNLS

noncomputable def spectralPairSkew (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    F × F →L[ℂ] F × F :=
  (ContinuousLinearMap.snd ℂ F F).prod (-ContinuousLinearMap.fst ℂ F F)

noncomputable def spectralPairRiesz {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F × F) : F × F →L[ℂ] E :=
  (((ContinuousLinearMap.fst ℂ F F).comp A).adjoint).comp
    (ContinuousLinearMap.fst ℂ F F) +
  (((ContinuousLinearMap.snd ℂ F F).comp A).adjoint).comp
    (ContinuousLinearMap.snd ℂ F F)

noncomputable def spectralWeakOperator {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V D : E →L[ℂ] F × F) (T : E →L[ℂ] ℂ × ℂ)
    (Q A : F →L[ℂ] F) (c ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) :
    (F × F) × (ℂ × ℂ) →L[ℂ] E :=
  let P := ContinuousLinearMap.fst ℂ (F × F) (ℂ × ℂ)
  let H := ContinuousLinearMap.snd ℂ (F × F) (ℂ × ℂ)
  let J := spectralPairSkew F
  ((spectralPairRiesz V).comp (Q.prodMap Q)).comp P +
    (c-ζ) • (((spectralPairRiesz V).comp (Q.prodMap Q)).comp (J.comp P)) +
    ((spectralPairRiesz D).comp (A.prodMap A)).comp (J.comp P) +
    ((spectralPairRiesz T).comp B).comp H

noncomputable def spectralWeakPairing {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (V D : E →L[ℂ] F × F) (T : E →L[ℂ] ℂ × ℂ)
    (Q A : F →L[ℂ] F) (c ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (θ : E) (z : (F × F) × (ℂ × ℂ)) : ℂ :=
      (inner ℂ (V θ).1 (Q z.1.1)+inner ℂ (V θ).2 (Q z.1.2))+
      (c-ζ)*(inner ℂ (V θ).1 (Q z.1.2)-inner ℂ (V θ).2 (Q z.1.1))+
      (inner ℂ (D θ).1 (A z.1.2)-inner ℂ (D θ).2 (A z.1.1))+
      (inner ℂ (T θ).1 (B z.2).1+inner ℂ (T θ).2 (B z.2).2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralEulerInvariants
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two first integrals of the twelve-dimensional radial harmonic equation. -/

open Set
namespace DefocusingNLS

noncomputable def spectralEulerGrowing (n : ℕ) (g P : ℝ → ℂ) (r : ℝ) : ℂ :=
  (P r/(r : ℂ)^10+((n : ℂ)+10)*g r)/(r : ℂ)^n

noncomputable def spectralEulerSingular (n : ℕ) (g P : ℝ → ℂ) (r : ℝ) : ℂ :=
  (r : ℂ)^(n+10)*((n : ℂ)*g r-P r/(r : ℂ)^10)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactRadialTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Real compact tests as Schwartz functions and as full-line radial integrals. -/

open Set MeasureTheory
open scoped SchwartzMap ContDiff
namespace DefocusingNLS

noncomputable def spectralRealSchwartzTest (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : 𝓢(ℝ,ℂ) :=
  (hc.comp_left (g := Complex.ofReal) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFluxSystem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weak limiting equation is a classical four-component flux ODE outside the core. -/

open Set MeasureTheory
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralFluxField (ell : ℕ) (μ A : ℝ) (c ζ : ℂ) (r : ℝ) (U : E₄) : E₄ :=
  (((U.2.1/(r : ℂ)^11+(A : ℂ)*U.1.2)/(μ : ℂ),
    (U.2.2/(r : ℂ)^11-(A : ℂ)*U.1.1)/(μ : ℂ)),
   (((ell : ℂ)*((ell : ℂ)+10)*(r : ℂ)^9*(μ : ℂ)*U.1.1-
     (c-ζ)*(r : ℂ)^11*(μ : ℂ)*U.1.2),
    ((ell : ℂ)*((ell : ℂ)+10)*(r : ℂ)^9*(μ : ℂ)*U.1.2+
     (c-ζ)*(r : ℂ)^11*(μ : ℂ)*U.1.1)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedCircularEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Classical circular equation obtained from the weighted divergence flux. -/

namespace DefocusingNLS

noncomputable def spectralWeightedCircularFlux (σ : ℂ) (μ A : ℝ → ℝ)
    (u : ℝ → ℂ) (r : ℝ) : ℂ :=
  (r : ℂ)^11*((μ r : ℂ)*deriv u r+σ*Complex.I*(A r : ℂ)*u r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFluxCircular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Both circular weighted fluxes are consequences of the actual four-coordinate ODE. -/

open Set Filter
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralFluxCircularValue (σ : ℂ) (U : ℝ → E₄) (r : ℝ) : ℂ :=
  (U r).1.1+σ*Complex.I*(U r).1.2

noncomputable def spectralFluxCircularCurrent (σ : ℂ) (U : ℝ → E₄) (r : ℝ) : ℂ :=
  (U r).2.1+σ*Complex.I*(U r).2.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeFluxGauge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual limiting flux system gives the two decoupled free physical equations. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralFluxGaugeJet (Q : ℝ → ℂ) (σ : ℂ) (U : ℝ → E₄) (r : ℝ) : ℂ × ℂ :=
  (Q r*spectralFluxCircularValue σ U r,
   deriv Q r*spectralFluxCircularValue σ U r+Q r*deriv (spectralFluxCircularValue σ U) r)

noncomputable def spectralFreePhysicalField (σ b ζ η : ℂ) (r : ℝ) (V : ℂ × ℂ) : ℂ × ℂ :=
  (V.2,-(11/(r : ℂ)+σ*Complex.I*(r : ℂ)/2)*V.2-
    (b+σ*Complex.I*ζ-η/(r : ℂ)^2)*V.1)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowPolynomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The angular H coefficients are the coefficients of the free outgoing construction. -/

open Polynomial
namespace DefocusingNLS

noncomputable def spectralFreeSlowCoefficient (ell : ℕ) (q c : ℂ) (k : ℕ) : ℂ :=
  c*(4*Complex.I)^k*slowAsymptoticJet q (ell+6) k/(k.factorial : ℂ)

noncomputable def spectralFreeSlowPolynomial (ell : ℕ) (q c : ℂ) (j : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (j+1), monomial k (spectralFreeSlowCoefficient ell q c k)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeCoreBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The constrained free core conditions give exactly the certified H determinant. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

/-- The free core has zero first real channel and a regular harmonic second channel. -/
noncomputable def spectralFreeCoreBoundary (ell : ℕ) (r : ℝ) (U : E₄) : Fin 2 → ℂ :=
  ![U.1.1+U.2.1,U.1.2-U.2.2-(ell : ℂ)/(r : ℂ)*(U.1.1-U.2.1)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeRobin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact passage from the physical two-channel boundary condition to the
profile gauge used by the coercive weak formulation. -/

open Filter Topology
namespace DefocusingNLS

noncomputable def spectralGaugeColumns (q : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  spectralTwoColumns (q,star q) (Complex.I*q,-Complex.I*star q)

noncomputable def spectralGaugeInverse (q : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  spectralValueInverse (q,star q) (Complex.I*q,-Complex.I*star q)

noncomputable def spectralGaugeRobin (q dq : ℂ) (M : ℂ × ℂ →L[ℂ] ℂ × ℂ) :
    ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (spectralGaugeInverse q).comp (M.comp (spectralGaugeColumns q)-spectralGaugeColumns dq)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalGaugePair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Value, slope and core traces of the physical two-channel profile gauge. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralPhysicalGaugePair (Q f g : ℝ → ℂ) (r : ℝ) : E₄ :=
  ((Q r*(f r+Complex.I*g r),
     deriv Q r*(f r+Complex.I*g r)+Q r*(deriv f r+Complex.I*deriv g r)),
   (star (Q r)*(f r-Complex.I*g r),
     star (deriv Q r)*(f r-Complex.I*g r)+star (Q r)*(deriv f r-Complex.I*deriv g r)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousGaugeAngular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The real angular system of the actual complex gauge equation -/

open Set Filter Topology Asymptotics
open scoped ContDiff
namespace DefocusingNLS

noncomputable def homogeneousGaugeRealChannels (f g : ℝ → ℂ) : Fin 4 → ℝ → ℝ :=
  ![fun r => (f r).re, fun r => (f r).im, fun r => (g r).re, fun r => (g r).im]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLocalRadialTesting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Local radial integration by parts with a smooth test

Only derivatives on the support of the test are used. This is the local
classical side of the distributional identification; exterior solutions
need no artificial extension through the origin.
-/

open MeasureTheory Set
open scoped SchwartzMap

namespace DefocusingNLS

noncomputable def scalarSchwartzJet (N : ℕ) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (SchwartzMap.derivCLM ℂ ℂ)^[N] ψ

@[simp] theorem scalarSchwartzJet_apply (N : ℕ) (ψ : 𝓢(ℝ, ℂ)) (r : ℝ) :
    scalarSchwartzJet N ψ r = iteratedDeriv N ψ r := by
  induction N generalizing ψ with
  | zero => rfl
  | succ N ih =>
      rw [scalarSchwartzJet, Function.iterate_succ_apply]
      change scalarSchwartzJet N (SchwartzMap.derivCLM ℂ ℂ ψ) r = _
      rw [ih, iteratedDeriv_succ']
      rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolarTesting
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

theorem physicalCZero_norm_le (f : C₀(E, ℂ)) (x : E) : ‖f x‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm f.toBCF x).trans_eq
    ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialPowerCalculus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Real powers of the squared radius away from the origin -/

open Set Filter Topology
open scoped ContDiff Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def physicalRadiusPower (c : ℝ) (x : E) : ℂ :=
  ((‖x‖ ^ 2) ^ c : ℝ)

theorem realPowerComplex_contDiffAt (c s : ℝ) (hs : s ≠ 0) :
    ContDiffAt ℝ ∞ (fun t : ℝ => ((t ^ c : ℝ) : ℂ)) s :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp s (Real.contDiffAt_rpow_const_of_ne hs)

theorem physicalRadiusPower_contDiffAt (c : ℝ) (x : E) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (physicalRadiusPower c) x := by
  change ContDiffAt ℝ ∞ (fun y : E => (((‖y‖ ^ 2) ^ c : ℝ) : ℂ)) x
  have h := (realPowerComplex_contDiffAt c (‖x‖ ^ 2)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).comp x (contDiff_norm_sq ℝ).contDiffAt
  simpa only [Function.comp_def] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousResolventCircle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The resolvent contour operator

This is the contour operator on the circle used to split the actual linearized
time step.  Its action on eigenvectors is proved directly.  Idempotence and
finite rank are separate obligations; no spectral splitting is assumed here.
-/

open Complex Set MeasureTheory

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

noncomputable def circleResolventOperator (T : E →L[ℂ] E) (r : ℝ) : E →L[ℂ] E :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, r), resolvent T z

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousResolventMoments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Power decay on the range of the resolvent contour operator

Resolvent moments satisfy the exact recurrence obtained by multiplying by the
time-step operator.  A circle of radius less than one therefore gives a
geometric estimate on these moments and on powers applied to the contour range.
-/

open Complex Set

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

noncomputable def circleResolventMoment (T : E →L[ℂ] E) (r : ℝ) (n : ℕ) :
    E →L[ℂ] E :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, r), z ^ n • resolvent T z

omit [CompleteSpace E] in
@[simp] theorem circleResolventMoment_zero (T : E →L[ℂ] E) (r : ℝ) :
    circleResolventMoment T r 0 = circleResolventOperator T r := by
  simp only [circleResolventMoment, pow_zero, one_smul, circleResolventOperator]

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationGauge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial Liouville transform used at unbounded spectral parameters. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def homogeneousSpectralLocalizationFactor (h r : ℝ) : ℂ :=
  Complex.exp ((11 / 2 : ℂ) * (Real.log r : ℂ) + (h : ℂ) * Complex.I * (r : ℂ)^2 / 8)

noncomputable def homogeneousSpectralLocalizationSlope (h r : ℝ) : ℂ :=
  11 / (2 * (r : ℂ)) + (h : ℂ) * Complex.I * (r : ℂ) / 4

noncomputable def homogeneousSpectralLocalizationSlopeDeriv (h r : ℝ) : ℂ :=
  -11 / (2 * (r : ℂ)^2) + (h : ℂ) * Complex.I / 4

noncomputable def homogeneousSpectralLocalizationState (h : ℝ)
    (U : ℝ → ℂ × ℂ) (r : ℝ) : ℂ × ℂ :=
  (homogeneousSpectralLocalizationFactor h r * (U r).1,
    homogeneousSpectralLocalizationFactor h r *
      ((U r).2 + homogeneousSpectralLocalizationSlope h r * (U r).1))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact two-channel Schrodinger equations after the radial Liouville transform. -/

namespace DefocusingNLS

noncomputable def homogeneousSpectralLocalizationFrequency
    (h b eta omega r : ℝ) : ℝ :=
  r^2 / 16 + b - h * omega - (eta + 99 / 4) / r^2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationRemote
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two remote leading eigenvectors have a uniform gap.  The scalar
`c` is the actual combination `h * omega / r² + ell * (ell + 10) / r⁴`. -/

namespace DefocusingNLS

noncomputable def homogeneousSpectralLocalizationRemoteRoot (h j c : ℝ) : ℂ :=
  (h : ℂ) * Complex.I * ((-1 / 4 + j * Real.sqrt (1 / 16 - c) : ℝ) : ℂ)

noncomputable def homogeneousSpectralLocalizationRemoteField
    (h c : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (v.2, (c : ℂ) * v.1 - (h : ℂ) * Complex.I / 2 * v.2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationSubunit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform finite-order bounds for the polynomial nonlinearity on strictly
subunit balls.  Complexifying the two real variables permits Cauchy estimates
with constants independent of the power. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

noncomputable def homogeneousSubunitPolynomial (n : ℕ) (x : ℂ × ℂ) : ℂ :=
  x.1 ^ (n + 1) * x.2 ^ n

noncomputable def homogeneousSubunitDiagonal : ℂ →ₗᵢ[ℝ] ℂ × ℂ where
  toLinearMap := ((ContinuousLinearMap.id ℝ ℂ).prod
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap).toLinearMap
  norm_map' z := by simp [Prod.norm_def]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationWKB
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact residual of the scalar WKB logarithmic derivative.  The same
identity covers both exponential and oscillatory outer intervals. -/

namespace DefocusingNLS

noncomputable def homogeneousSpectralWKBLog (chi p v : ℂ) : ℂ :=
  chi * p - v / (2 * p)

noncomputable def homogeneousSpectralWKBResidual (p v w : ℂ) : ℂ :=
  (3 / 4 : ℂ) * (v / p)^2 - w / (2 * p)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ObservationDecay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Decay of the scalar observation term in the energy inequality -/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

noncomputable def observationDecayIntegral (c d T : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T, Real.exp (-c * (T - s)) * Real.exp (-d * s)

noncomputable def escapedEnergyBound (c d M C T : ℝ) : ℝ :=
  Real.exp (-c * T) * M ^ 2 + C * observationDecayIntegral c d T

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzCutoffDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The derivative of the cutoff contributes only an inverse-radius error -/

open Set Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzCutoff_lineDeriv_compact (χ : 𝓢(E, ℂ))
    (hχ : HasCompactSupport (χ : E → ℂ)) (v : E) :
    HasCompactSupport ((∂_{v} χ : 𝓢(E, ℂ)) : E → ℂ) :=
  HasCompactSupport.fderiv_apply ℝ hχ v

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPartialDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Partial Cartesian symbols and their compactly supported Schwartz derivatives -/

open Set
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousPartialSymbol (N : ℕ) (j : Fin N → Fin 12)
    (s : Finset (Fin N)) (ξ : E) : ℂ := ∏ i ∈ s, ((ξ (j i) : ℂ) * Complex.I)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSampledNonlinearity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact nonlinear Fourier coefficients of a compact physical profile -/

open scoped SchwartzMap ComplexConjugate

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def schwartzPointConjugate (ψ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) ψ

@[simp] theorem schwartzPointConjugate_apply (ψ : 𝓢(E, ℂ)) (x : E) :
    schwartzPointConjugate ψ x = conj (ψ x) := rfl

noncomputable def schwartzOddPower : ℕ → 𝓢(E, ℂ) → 𝓢(E, ℂ)
  | 0, ψ => ψ
  | m + 1, ψ =>
      SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) ψ.hasTemperateGrowth
        (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
          (schwartzPointConjugate ψ).hasTemperateGrowth (schwartzOddPower m ψ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffFourierDefect
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact Fourier transform of the normalized cutoff defect -/

open scoped SchwartzMap Laplacian ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def cutoffVelocitySchwartz (χ : 𝓢(E, ℂ))
    (hχ : HasCompactSupport (χ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (R : ℝ) : 𝓢(E, ℂ) :=
  (hχ.mul_right (f' := fun x => fderiv ℝ Q (R • x) ((R / 2) • x))).toSchwartzMap
    (χ.smooth'.mul (((contDiff_infty_iff_fderiv.mp hQ).2.comp
      (contDiff_id.const_smul R)).clm_apply (contDiff_id.const_smul (R / 2))))

theorem hasCompactSupport_complexCutoff (χ : 𝓢(E, ℝ))
    (hχ : HasCompactSupport (χ : E → ℝ)) :
    HasCompactSupport (χ.postcompCLM Complex.ofRealCLM : E → ℂ) :=
  hχ.comp_left (g := fun r : ℝ => (r : ℂ)) rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalQuadraticWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Two physical derivatives cost two Sobolev orders, uniformly in the radius -/

namespace DefocusingNLS

theorem physical_quadratic_weight (a k x r : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hr : 0 ≤ r) :
    r ^ 4 * ((x + r ^ 2) ^ (6 - a) + r ^ (2 * k)) ≤
      (2 ^ (6 - a) + 1) * ((x + r ^ 2) ^ (6 - a) + r ^ (2 * (k + 2))) := by
  have hA : 0 ≤ (x + r ^ 2) ^ (6 - a) := Real.rpow_nonneg (by positivity) _
  have hP : 0 ≤ r ^ (2 * (k + 2)) := Real.rpow_nonneg hr _
  have hC : 0 ≤ (2 : ℝ) ^ (6 - a) := Real.rpow_nonneg (by norm_num) _
  have hpow : r ^ 4 * r ^ (2 * k) = r ^ (2 * (k + 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add' hr]
    · congr 1
      ring
    · push_cast
      linarith
  by_cases hr1 : r ≤ 1
  · have hr4 : r ^ 4 ≤ 1 := pow_le_one₀ hr hr1
    have ht := mul_le_mul_of_nonneg_right hr4 hA
    rw [mul_add, hpow]
    nlinarith
  · have hrr : 1 ≤ r := (lt_of_not_ge hr1).le
    have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hrr
    have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hrr
    have hb : (x + r ^ 2) ^ (6 - a) ≤
        (2 : ℝ) ^ (6 - a) * r ^ (2 * (6 - a)) := by
      calc
        _ ≤ (2 * r ^ 2) ^ (6 - a) := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        _ = _ := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg r),
            ← Real.rpow_natCast, ← Real.rpow_mul hr]
          norm_num
    have he : r ^ 4 * r ^ (2 * (6 - a)) = r ^ (4 + 2 * (6 - a)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hrp]
      norm_num
    have hp : r ^ (4 + 2 * (6 - a)) ≤ r ^ (2 * (k + 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le hrr
      linarith
    have hbound := mul_le_mul_of_nonneg_left hb (pow_nonneg hr 4)
    have ht := mul_le_mul_of_nonneg_left hp hC
    rw [mul_left_comm, he] at hbound
    rw [mul_add, hpow]
    nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SpacetimeBallObservation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous compact-ball observations of a local space-time limit -/

open Set Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def spacetimeBallPath (T R : ℝ) (v : C(Icc (0 : ℝ) T × E, ℂ)) :
    C(Icc (0 : ℝ) T, C(Metric.closedBall (0 : E) R, ℂ)) :=
  ContinuousMap.curry (v.comp
    ⟨fun p => (p.1, (p.2 : E)), continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩)

@[simp] theorem spacetimeBallPath_apply (T R : ℝ) (v : C(Icc (0 : ℝ) T × E, ℂ))
    (t : Icc (0 : ℝ) T) (y : Metric.closedBall (0 : E) R) :
    spacetimeBallPath T R v t y = v (t, (y : E)) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphSequence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The weighted sequence space for the nonlinear stable graph

A bounded sequence records `2^n` times the physical perturbation.  Thus the
ambient sequence space is Banach without imposing an auxiliary completeness
assumption on decaying sequences.  These are supporting lemmas for `nl:graph`;
no spectral splitting or nonlinear evolution is assumed here.
-/

open Filter Topology

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual value of a perturbation encoded in the weighted sequence space. -/
noncomputable def stableSequenceValue (x : ℕ →ᵇ E) (n : ℕ) : E :=
  (1 / 2 : ℝ) ^ n • x n

theorem norm_stableSequenceValue_le (x : ℕ →ᵇ E) (n : ℕ) :
    ‖stableSequenceValue x n‖ ≤ (1 / 2 : ℝ) ^ n * ‖x‖ := by
  unfold stableSequenceValue
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (x.norm_coe_le_norm n) (by positivity)

theorem stableSequence_geometric_source_bound (ε r : ℝ) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hr' : 2 * r ≤ 1) (n : ℕ) :
    (2 : ℝ) ^ n * (ε * r ^ n) ≤ ε := by
  have hp : (2 * r) ^ n ≤ (1 : ℝ) := pow_le_one₀ (by positivity) hr'
  calc
    (2 : ℝ) ^ n * (ε * r ^ n) = ε * (2 * r) ^ n := by rw [mul_pow]; ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hp hε
    _ = ε := mul_one _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphBackward
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The convergent backward sum in the graph construction

The inverse unstable evolution only needs operator norm at most one.  The
factor `2⁻ʲ` from the weighted sequence space supplies summability, including
the neutral phase coordinate.  The bound is exactly the geometric cost two.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem stableBackward_term_bound (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (f : ℕ →ᵇ E) (n j : ℕ) :
    ‖(1 / 2 : ℝ) ^ j • (R ^ (j + 1)) (f (n + j))‖ ≤
      (1 / 2 : ℝ) ^ j * ‖f‖ := by
  have hpow_all (i : ℕ) : ‖R ^ i‖ ≤ 1 := by
    induction i with
    | zero => simpa only [pow_zero, ContinuousLinearMap.one_def] using (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
    | succ i hi =>
        calc
          ‖R ^ (i + 1)‖ ≤ ‖R ^ i‖ * ‖R‖ := by rw [pow_succ]; exact norm_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul hi hR (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul _
  have hpow := hpow_all (j + 1)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ‖(R ^ (j + 1)) (f (n + j))‖ ≤ ‖R ^ (j + 1)‖ * ‖f (n + j)‖ :=
      (R ^ (j + 1)).le_opNorm _
    _ ≤ 1 * ‖f‖ := mul_le_mul hpow (f.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)
    _ = ‖f‖ := one_mul _

theorem stableBackward_summable (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (f : ℕ →ᵇ E) (n : ℕ) :
    Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j • (R ^ (j + 1)) (f (n + j))) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right ‖f‖)
  exact stableBackward_term_bound R hR f n

theorem stableBackward_sum_bound (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (f : ℕ →ᵇ E) (n : ℕ) :
    ‖∑' j : ℕ, (1 / 2 : ℝ) ^ j • (R ^ (j + 1)) (f (n + j))‖ ≤ 2 * ‖f‖ := by
  have hs : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j * ‖f‖) (2 * ‖f‖) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right ‖f‖ using 1
    all_goals try with_reducible_and_instances rfl
    norm_num
  exact (stableBackward_summable R hR f n).hasSum.norm_le_of_bounded hs
    (stableBackward_term_bound R hR f n)

/-- Negative backward solution of the normalized unstable recurrence. -/
noncomputable def stableBackward (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (f : ℕ →ᵇ E) : ℕ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => -(∑' j : ℕ, (1 / 2 : ℝ) ^ j • (R ^ (j + 1)) (f (n + j))))
    (2 * ‖f‖) (fun n => by simpa using stableBackward_sum_bound R hR f n)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphForward
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The forward part of the weighted graph map

In weighted coordinates the stable recurrence has a factor two.  Rescaling
the unstable coordinates by a fixed constant makes the mixed block small.
The resulting estimates use the product sup norm, equivalent to the sum
norm in the manuscript and complete on the same weighted sequences.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem stableForward_term_bound (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ n, ‖A n‖ ≤ a) (hB : ∀ n, ‖B n‖ ≤ b)
    (w : ℕ →ᵇ E) (u : ℕ →ᵇ F) (r : ℕ →ᵇ E) (n : ℕ) :
    ‖(2 : ℝ) • (A n (w n) + B n (u n) + r n)‖ ≤
      2 * (a * ‖w‖ + b * ‖u‖ + ‖r‖) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ‖A n (w n) + B n (u n) + r n‖ ≤ ‖A n (w n)‖ + ‖B n (u n)‖ + ‖r n‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ a * ‖w‖ + b * ‖u‖ + ‖r‖ := by
      apply add_le_add _ (r.norm_coe_le_norm n)
      apply add_le_add
      · exact ((A n).le_opNorm _).trans
          (mul_le_mul (hA n) (w.norm_coe_le_norm n) (norm_nonneg _) ha)
      · exact ((B n).le_opNorm _).trans
          (mul_le_mul (hB n) (u.norm_coe_le_norm n) (norm_nonneg _) hb)

noncomputable def stableForward (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ n, ‖A n‖ ≤ a) (hB : ∀ n, ‖B n‖ ≤ b)
    (w₀ : E) (w : ℕ →ᵇ E) (u : ℕ →ᵇ F) (r : ℕ →ᵇ E) : ℕ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => match n with
      | 0 => w₀
      | j + 1 => (2 : ℝ) • (A j (w j) + B j (u j) + r j))
    (max ‖w₀‖ (2 * (a * ‖w‖ + b * ‖u‖ + ‖r‖)))
    (fun n => by
      cases n with
      | zero => exact le_max_left _ _
      | succ j =>
          exact (stableForward_term_bound A B a b ha hb hA hB w u r j).trans (le_max_right _ _))

@[simp] theorem stableForward_zero (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ n, ‖A n‖ ≤ a) (hB : ∀ n, ‖B n‖ ≤ b)
    (w₀ : E) (w : ℕ →ᵇ E) (u : ℕ →ᵇ F) (r : ℕ →ᵇ E) :
    stableForward A B a b ha hb hA hB w₀ w u r 0 = w₀ := rfl

@[simp] theorem stableForward_succ (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ n, ‖A n‖ ≤ a) (hB : ∀ n, ‖B n‖ ≤ b)
    (w₀ : E) (w : ℕ →ᵇ E) (u : ℕ →ᵇ F) (r : ℕ →ᵇ E) (n : ℕ) :
    stableForward A B a b ha hb hA hB w₀ w u r (n + 1) =
      (2 : ℝ) • (A n (w n) + B n (u n) + r n) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphContraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A Banach contraction for the forward/backward recurrence

All inputs are explicit estimates on the two linear blocks and the two
nonlinear remainder maps.  This is the recurrence lemma used by `nl:graph`,
not an assumption of the spectral splitting or the stable graph itself.
The mixed block is small after weighting the finite-dimensional coordinates.
-/

open Set Metric

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

noncomputable def stableGraphMap (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (hA : ∀ n, ‖A n‖ ≤ 1 / 8) (hB : ∀ n, ‖B n‖ ≤ 1 / 16)
    (R : F →L[ℝ] F) (hR : ‖R‖ ≤ 1) (w₀ : E)
    (N : ((ℕ →ᵇ E) × (ℕ →ᵇ F)) → (ℕ →ᵇ E))
    (H : ((ℕ →ᵇ E) × (ℕ →ᵇ F)) → (ℕ →ᵇ F))
    (x : (ℕ →ᵇ E) × (ℕ →ᵇ F)) : (ℕ →ᵇ E) × (ℕ →ᵇ F) :=
  (stableForward A B (1 / 8) (1 / 16) (by norm_num) (by norm_num) hA hB
    w₀ x.1 x.2 (N x), stableBackward R hR (H x))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphWeightedSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Endpoint remainders define bounded weighted sequence sources

The zero-data remainder decays geometrically along the expanding radii.
Pointwise Lipschitz bounds on a small state ball therefore give a bounded
Lipschitz map on the weighted sequence ball.  The extension outside that
ball is used only to supply a total function to the local contraction.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem stableSequenceValue_norm_le (ρ : ℝ) (x : ℕ →ᵇ V) (hx : ‖x‖ ≤ ρ) (n : ℕ) :
    ‖stableSequenceValue x n‖ ≤ ρ := by
  apply (norm_stableSequenceValue_le x n).trans
  exact (mul_le_mul_of_nonneg_right
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1))
    (norm_nonneg x)).trans (by simpa using hx)

noncomputable def stableWeightedSourceTerm (f : ℕ → V → W) (x : ℕ →ᵇ V) (n : ℕ) : W :=
  (2 : ℝ) ^ n • f n (stableSequenceValue x n)

theorem stableWeightedSourceTerm_bound (f : ℕ → V → W)
    (ρ η ε r : ℝ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hrsmall : 2 * r ≤ 1)
    (hlip : ∀ n v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ → ‖f n v - f n w‖ ≤ η * ‖v - w‖)
    (hzero : ∀ n, ‖f n 0‖ ≤ ε * r ^ n)
    (x : ℕ →ᵇ V) (hx : ‖x‖ ≤ ρ) (n : ℕ) :
    ‖stableWeightedSourceTerm f x n‖ ≤ η * ‖x‖ + ε := by
  have hv := stableSequenceValue_norm_le ρ x hx n
  have hf : ‖f n (stableSequenceValue x n)‖ ≤
      η * ‖stableSequenceValue x n‖ + ε * r ^ n := by
    calc
      _ = ‖(f n (stableSequenceValue x n) - f n 0) + f n 0‖ := by congr 1; abel
      _ ≤ ‖f n (stableSequenceValue x n) - f n 0‖ + ‖f n 0‖ := norm_add_le _ _
      _ ≤ η * ‖stableSequenceValue x n‖ + ε * r ^ n :=
        add_le_add (by simpa using hlip n _ 0 hv (by simpa using hρ)) (hzero n)
  have hcancel : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  unfold stableWeightedSourceTerm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2 : ℝ) ^ n * (η * ‖stableSequenceValue x n‖ + ε * r ^ n) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ (2 : ℝ) ^ n * (η * ((1 / 2 : ℝ) ^ n * ‖x‖) + ε * r ^ n) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (norm_stableSequenceValue_le x n) hη) le_rfl) (by positivity)
    _ = η * ‖x‖ * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) +
        (2 : ℝ) ^ n * (ε * r ^ n) := by ring
    _ = η * ‖x‖ + (2 : ℝ) ^ n * (ε * r ^ n) := by rw [hcancel, mul_one]
    _ ≤ η * ‖x‖ + ε := add_le_add le_rfl
      (stableSequence_geometric_source_bound ε r hε hr hrsmall n)

noncomputable def stableWeightedSource (f : ℕ → V → W)
    (ρ η ε r : ℝ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hrsmall : 2 * r ≤ 1)
    (hlip : ∀ n v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ → ‖f n v - f n w‖ ≤ η * ‖v - w‖)
    (hzero : ∀ n, ‖f n 0‖ ≤ ε * r ^ n) (x : ℕ →ᵇ V) : ℕ →ᵇ W :=
  if hx : ‖x‖ ≤ ρ then
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (stableWeightedSourceTerm f x)
      (η * ‖x‖ + ε) (stableWeightedSourceTerm_bound f ρ η ε r hρ hη hε hr hrsmall hlip hzero x hx)
  else 0

section Pair

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Package the stable and unstable weighted coordinates into one sequence. -/
noncomputable def stablePairSequence (x : (ℕ →ᵇ E) × (ℕ →ᵇ F)) : ℕ →ᵇ E × F :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => (x.1 n, x.2 n)) ‖x‖
    (fun n => by
      change max ‖x.1 n‖ ‖x.2 n‖ ≤ ‖x‖
      exact max_le ((x.1.norm_coe_le_norm n).trans (norm_fst_le x))
        ((x.2.norm_coe_le_norm n).trans (norm_snd_le x)))

end Pair

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffStepRemainder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual cutoff-step estimates in weighted sequence form

These adapters use exactly the remainder bounds proved for the sampled
nonlinear step.  The exponent along `L exp(nM/2)` is geometric, and the small
Lipschitz constant is obtained by first reducing the state ball and then
increasing the starting radius.  The step maps themselves are not assumed
to be spectral projections or a stable graph.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

noncomputable def cutoffRemainderExtension {V : Type*} [NormedAddCommGroup V]
    (δ : ℝ) (h : ℕ → {v : V // ‖v‖ ≤ δ} → V) (n : ℕ) (v : V) : V :=
  if hv : ‖v‖ ≤ δ then h n ⟨v, hv⟩ else 0

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalFourierTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A physical Schwartz test for every Fourier Schwartz test -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def physicalFourierTest (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  radianInverseKernel
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) φ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphReconstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Reconstructing the actual endpoint recurrence from graph coordinates

The frame and coordinate maps are explicit operators.  Their identities
ensure the projected stable recurrence stays in the correct kernel and the
two graph recurrences combine into the original nonlinear endpoint step.
No spectral estimates are assumed by this algebraic supporting lemma.
-/

open Filter Topology
open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def stableFrameState (ζ : ℕ → F →L[ℝ] E) (w : ℕ → E) (u : ℕ → F)
    (n : ℕ) : E := w n + ζ n (u n)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphFrameBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded frame normalization for the concrete torus blocks

The stable estimate in the manuscript is only on the coordinate kernel.
Precomposing with the bounded stable projection gives the whole-space
block used by the sequence contraction.  Scaling the finite-dimensional
frame makes the mixed block small without changing that projection.
-/

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def stableNormalizedFrame (K : ℝ) (ζ : F →L[ℝ] E) : F →L[ℝ] E :=
  K⁻¹ • ζ

noncomputable def stableNormalizedCoordinate (K : ℝ) (π : E →L[ℝ] F) : E →L[ℝ] F :=
  K • π

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphSourceIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact values of the weighted graph sources

The bounded extension used outside the sequence ball has no effect on its
fixed point. Removing the geometric weight recovers the actual pointwise
nonlinear source on that ball.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def stableFrameAssembly (ζ : F →L[ℝ] E) : E × F →L[ℝ] E :=
  ContinuousLinearMap.fst ℝ E F + ζ.comp (ContinuousLinearMap.snd ℝ E F)

@[simp] theorem stableFrameAssembly_apply (ζ : F →L[ℝ] E) (v : E × F) :
    stableFrameAssembly ζ v = v.1 + ζ v.2 := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphPointSources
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

noncomputable def stableWeightedPairSource (f : ℕ → E × F → W)
    (ρ η ε r : ℝ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hrsmall : 2 * r ≤ 1)
    (hlip : ∀ n v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ → ‖f n v - f n w‖ ≤ η * ‖v - w‖)
    (hzero : ∀ n, ‖f n 0‖ ≤ ε * r ^ n)
    (x : (ℕ →ᵇ E) × (ℕ →ᵇ F)) : ℕ →ᵇ W :=
  stableWeightedSource f ρ η ε r hρ hη hε hr hrsmall hlip hzero (stablePairSequence x)

noncomputable def stableFrameCoordinateSource
    (ζ : ℕ → F →L[ℝ] E) (π : ℕ → E →L[ℝ] F)
    (A : ℕ → E →L[ℝ] E) (D : F →L[ℝ] F) (h : ℕ → E → E)
    (n : ℕ) (v : E × F) : F :=
  ((π (n + 1)).comp (A n) - D.comp (π n)) (stableFrameAssembly (ζ n) v) +
    π (n + 1) (h n (stableFrameAssembly (ζ n) v))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphSlabGluing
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

def equalSlabInterval (M : ℝ) (n : ℕ) : Set ℝ :=
  Icc ((n : ℝ) * M) (((n : ℝ) + 1) * M)

theorem equalSlabInterval_floor (M : ℝ) (hM : 0 < M) (t : ℝ) (ht : 0 ≤ t) :
    t ∈ equalSlabInterval M ⌊t / M⌋₊ := by
  constructor
  · exact (le_div_iff₀ hM).mp (Nat.floor_le (div_nonneg ht hM.le))
  · exact (div_lt_iff₀ hM).mp (Nat.lt_floor_add_one (t / M)) |>.le

theorem equalSlabInterval_cover (M : ℝ) (hM : 0 < M) :
    (⋃ n : ℕ, equalSlabInterval M n) = Ici 0 := by
  ext t
  constructor
  · intro ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    exact (mul_nonneg (Nat.cast_nonneg n) hM.le).trans hn.1
  · intro ht
    exact mem_iUnion.mpr ⟨⌊t / M⌋₊, equalSlabInterval_floor M hM t ht⟩

theorem equalSlabInterval_locallyFinite (M : ℝ) (hM : 0 < M) :
    LocallyFinite (equalSlabInterval M) := by
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt ((x + 1) / M)
  refine ⟨Iio (x + 1), Iio_mem_nhds (by linarith), (finite_Iio N).subset ?_⟩
  rintro n ⟨t, ht, htx⟩
  have hn : (n : ℝ) < N :=
    ((lt_div_iff₀ hM).mpr (ht.1.trans_lt htx)).trans hN
  exact_mod_cast hn

section Topological

variable {E : Type*} [TopologicalSpace E]

noncomputable def equalSlabPiece (M : ℝ) (hM : 0 < M)
    (u : ℕ → C(Icc (0 : ℝ) M, E)) (n : ℕ) (t : ℝ) : E :=
  u n (projIcc 0 M hM.le (t - (n : ℝ) * M))

theorem continuous_equalSlabPiece (M : ℝ) (hM : 0 < M)
    (u : ℕ → C(Icc (0 : ℝ) M, E)) (n : ℕ) :
    Continuous (equalSlabPiece M hM u n) :=
  (u n).continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))

theorem equalSlabPiece_compatible (M : ℝ) (hM : 0 < M)
    (u : ℕ → C(Icc (0 : ℝ) M, E))
    (hjoin : ∀ n, u n ⟨M, hM.le, le_rfl⟩ = u (n + 1) ⟨0, le_rfl, hM.le⟩)
    (i j : ℕ) (t : ℝ) (hi : t ∈ equalSlabInterval M i)
    (hj : t ∈ equalSlabInterval M j) :
    equalSlabPiece M hM u i t = equalSlabPiece M hM u j t := by
  have ordered (i j : ℕ) (hij : i < j) (hi : t ∈ equalSlabInterval M i)
      (hj : t ∈ equalSlabInterval M j) :
      equalSlabPiece M hM u i t = equalSlabPiece M hM u j t := by
    have hle : (j : ℝ) ≤ (i : ℝ) + 1 :=
      (mul_le_mul_iff_left₀ hM).mp (hj.1.trans hi.2)
    have hji : j = i + 1 := by
      have : j ≤ i + 1 := by exact_mod_cast hle
      omega
    subst j
    have ht : t = ((i : ℝ) + 1) * M := by
      have hh := hj.1
      push_cast at hh
      exact le_antisymm hi.2 hh
    have hleft : t - (i : ℝ) * M = M := by rw [ht]; ring
    have hright : t - ((i + 1 : ℕ) : ℝ) * M = 0 := by rw [ht]; push_cast <;> ring
    unfold equalSlabPiece
    rw [hleft, hright, projIcc_of_mem _ ⟨hM.le, le_rfl⟩,
      projIcc_of_mem _ ⟨le_rfl, hM.le⟩]
    exact hjoin i
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ordered i j hij hi hj
  · rfl
  · exact (ordered j i hji hj hi).symm

noncomputable def gluedSlabPath (M : ℝ) (hM : 0 < M)
    (u : ℕ → C(Icc (0 : ℝ) M, E))
    (hjoin : ∀ n, u n ⟨M, hM.le, le_rfl⟩ = u (n + 1) ⟨0, le_rfl, hM.le⟩)
    (t : ℝ) : E :=
  if ht : 0 ≤ t then
    Set.iUnionLift (equalSlabInterval M)
      (fun n x => equalSlabPiece M hM u n x)
      (equalSlabPiece_compatible M hM u hjoin) (Ici 0)
      (equalSlabInterval_cover M hM).symm.subset ⟨t, ht⟩
  else u 0 ⟨0, le_rfl, hM.le⟩

end Topological

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialGaugeLinearization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact conjugation of the similarity linearization by its stationary profile.

These are pointwise identities for the actual differential expression.  They
supply the cancellation used in `spectrum.tex`, equation (spec:real-system).
-/

open scoped ContDiff Laplacian
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def similarityLinearization (a b : ℝ) (m : ℕ)
    (Q v : E → ℂ) (x : E) : ℂ :=
  Complex.I * Δ v x - fderiv ℝ v x ((1/2 : ℝ) • x) -
    ((a : ℂ)-Complex.I*(b : ℂ))*v x - Complex.I*oddPowerDerivative m (Q x) (v x)

/-- The complexification of the weighted scalar Laplace expression. -/
noncomputable def gaugeWeightedLaplacian (Q u : E → ℂ) (x : E) : ℂ :=
  Δ u x+2*∑ j : Fin 12,
    (((fderiv ℝ Q x (EuclideanSpace.basisFun (Fin 12) ℝ j)/Q x).re : ℝ) : ℂ)*
      fderiv ℝ u x (EuclideanSpace.basisFun (Fin 12) ℝ j)

/-- The complexification of the real transport expression in the profile gauge. -/
noncomputable def gaugeTransport (Q u : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ u x ((1/2 : ℝ) • x)+2*∑ j : Fin 12,
    (((fderiv ℝ Q x (EuclideanSpace.basisFun (Fin 12) ℝ j)/Q x).im : ℝ) : ℂ)*
      fderiv ℝ u x (EuclideanSpace.basisFun (Fin 12) ℝ j)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPointFieldParameter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pointwise parameter derivative of the normalized spectral equation. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def circularPointSlopeCLM (νp νm z : ℂ) : E₄ →L[ℂ] E₄ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        ((0, 4 * v.1.2 + (4 * (νp - 2 * z) + 20) * v.1.1),
         (0, 4 * v.2.2 + (4 * (νm - 2 * z) + 20) * v.2.1))
      map_add' := by
        intro v w
        apply Prod.ext <;> apply Prod.ext <;> simp [mul_add] <;> ring
      map_smul' := by
        intro a v
        apply Prod.ext <;> apply Prod.ext <;> simp [smul_eq_mul] <;> ring }

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialParameter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coefficientwise parameter derivatives of the finite outgoing expansions. -/

open Polynomial
namespace DefocusingNLS

noncomputable def polynomialParameterDerivative (P : ℂ → ℂ[X]) (d : ℕ) (z : ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1), monomial k (deriv (fun lam => (P lam).coeff k) z)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralParameterShear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Removing the parameter derivative of the radial power converts the
normalized source to the physical Jordan source. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def circularParameterShear (t : ℝ) (Y D : E₄) : E₄ :=
  D - (2 * (t : ℂ)) • Y - ((0, 2 * Y.1.1), (0, 2 * Y.2.1))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralParameterGrowth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Polynomial differentiation for the ten coordinates of the profile,
outgoing column and its parameter derivative. The fixed dimension is exactly
what the generalized-mode outgoing estimate needs. -/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

inductive SpectralParameterExpr where
  | constant : ℂ → SpectralParameterExpr
  | exponential : SpectralParameterExpr
  | coordinate : Fin 10 → SpectralParameterExpr
  | add : SpectralParameterExpr → SpectralParameterExpr → SpectralParameterExpr
  | mul : SpectralParameterExpr → SpectralParameterExpr → SpectralParameterExpr
  | conjugate : SpectralParameterExpr → SpectralParameterExpr

namespace SpectralParameterExpr

noncomputable def eval (F : ℝ → Fin 10 → ℂ) (t : ℝ) : SpectralParameterExpr → ℂ
  | constant c => c
  | exponential => (Real.exp (2 * t) : ℂ)
  | coordinate i => F t i
  | add a b => eval F t a + eval F t b
  | mul a b => eval F t a * eval F t b
  | conjugate a => star (eval F t a)

def pow (a : SpectralParameterExpr) : ℕ → SpectralParameterExpr
  | 0 => constant 1
  | n + 1 => mul (pow a n) a

noncomputable def differentiate (D : Fin 10 → SpectralParameterExpr) :
    SpectralParameterExpr → SpectralParameterExpr
  | constant _ => constant 0
  | exponential => mul (constant 2) exponential
  | coordinate i => D i
  | add a b => add (differentiate D a) (differentiate D b)
  | mul a b => add (mul (differentiate D a) b) (mul a (differentiate D b))
  | conjugate a => conjugate (differentiate D a)

end SpectralParameterExpr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralParameterGrowthEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coupled profile, outgoing column and differentiated column form a
polynomial ten-coordinate ODE with coarse exponential derivative bounds. -/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralParameterState (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄)
    (t : ℝ) : Fin 10 → ℂ :=
  ![(q t).1, (q t).2, (Y t).1.1, (Y t).1.2, (Y t).2.1, (Y t).2.2,
    (Z t).1.1, (Z t).1.2, (Z t).2.1, (Z t).2.2]

@[simp] theorem spectralParameterState_zero (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄) (t : ℝ) :
    spectralParameterState q Y Z t 0 = (q t).1 := rfl
@[simp] theorem spectralParameterState_one (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄) (t : ℝ) :
    spectralParameterState q Y Z t 1 = (q t).2 := rfl
@[simp] theorem spectralParameterState_two (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄) (t : ℝ) :
    spectralParameterState q Y Z t 2 = (Y t).1.1 := rfl
@[simp] theorem spectralParameterState_three (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄) (t : ℝ) :
    spectralParameterState q Y Z t 3 = (Y t).1.2 := rfl
@[simp] theorem spectralParameterState_four (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄) (t : ℝ) :
    spectralParameterState q Y Z t 4 = (Y t).2.1 := rfl
@[simp] theorem spectralParameterState_five (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄) (t : ℝ) :
    spectralParameterState q Y Z t 5 = (Y t).2.2 := rfl

@[simp] theorem spectralParameterState_six (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄) (t : ℝ) :
    spectralParameterState q Y Z t 6 = (Z t).1.1 := rfl
@[simp] theorem spectralParameterState_seven (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄) (t : ℝ) :
    spectralParameterState q Y Z t 7 = (Z t).1.2 := rfl
@[simp] theorem spectralParameterState_eight (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄) (t : ℝ) :
    spectralParameterState q Y Z t 8 = (Z t).2.1 := rfl
@[simp] theorem spectralParameterState_nine (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄) (t : ℝ) :
    spectralParameterState q Y Z t 9 = (Z t).2.2 := rfl

noncomputable def spectralParameterDifferential (ν νp νm eta : ℂ) (m : ℕ) :
    Fin 10 → SpectralParameterExpr :=
  let q := SpectralParameterExpr.coordinate 0
  let dq := SpectralParameterExpr.coordinate 1
  let p := SpectralParameterExpr.coordinate 2
  let dp := SpectralParameterExpr.coordinate 3
  let n := SpectralParameterExpr.coordinate 4
  let dn := SpectralParameterExpr.coordinate 5
  let v := SpectralParameterExpr.coordinate 6
  let dv := SpectralParameterExpr.coordinate 7
  let w := SpectralParameterExpr.coordinate 8
  let dw := SpectralParameterExpr.coordinate 9
  let c := SpectralParameterExpr.constant
  let e := SpectralParameterExpr.exponential
  let a := SpectralParameterExpr.add
  let M := SpectralParameterExpr.mul
  let star := SpectralParameterExpr.conjugate
  let pow := SpectralParameterExpr.pow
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
      (a (M (c (-(νm * (νm + 10) - eta))) n) (a (M (star D) n) (M (star C) p))),
    dv,
    a (a (a (M (c (-(2 * νp + 10))) dv) (M (M (c (-Complex.I / 2)) e) dv))
      (a (M (c (-(νp * (νp + 10) - eta))) v) (a (M D v) (M C w))))
      (a (M (c 4) dp) (M (c (4*νp+20)) p)),
    dw,
    a (a (a (M (c (-(2 * νm + 10))) dw) (M (M (c (Complex.I / 2)) e) dw))
      (a (M (c (-(νm * (νm + 10) - eta))) w) (a (M (star D) w) (M (star C) v))))
      (a (M (c 4) dn) (M (c (4*νm+20)) n))]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailPowerBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounds for every physical radial derivative from the normalized logarithmic jets. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
local notation "V" => ℂ × ℂ

noncomputable def spectralPowerValues (νp νm : ℂ) (f g : ℝ → ℂ) (r : ℝ) : V :=
  homogeneousPhysicalLogColumn νp νm f g (Real.log r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalParameterPower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual parameter derivatives of the outgoing values have the required radial powers. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def canonicalPhysicalParameterValues (ν : ℂ) (Y : ℂ → ℝ → E₄)
    (z : ℂ) (r : ℝ) : ℂ × ℂ :=
  spectralPhysicalValueMap
    (deriv (fun lam => spectralPhysicalPair (ν-2*lam) (star ν-2*lam) (Y lam) r) z)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCanonicalParameterCombination
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A fixed combination of the actual parameter columns is an admissible tail correction. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def canonicalParameterValueCombination (ν : ℂ)
    (Y Z : ℂ → ℝ → E₄) (lam : ℂ) (c : ℂ × ℂ) (r : ℝ) : ℂ × ℂ :=
  c.1 • canonicalPhysicalParameterValues ν Y lam r+
    c.2 • canonicalPhysicalParameterValues ν Z lam r

noncomputable def canonicalParameterStateCombination (ν : ℂ)
    (Y Z : ℂ → ℝ → E₄) (lam : ℂ) (c : ℂ × ℂ) (r : ℝ) : E₄ :=
  c.1 • deriv (fun la => spectralPhysicalPair (ν-2*la) (star ν-2*la) (Y la) r) lam+
    c.2 • deriv (fun la => spectralPhysicalPair (ν-2*la) (star ν-2*la) (Z la) r) lam

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalSourceCombination
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Linearity of the actual physical source under outgoing column combinations. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralPhysicalJordanSource (U : E₄) : E₄ :=
  ((0,-Complex.I*U.1.1),(0,Complex.I*U.2.1))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCanonicalJordanResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The residual of an actual radial Jordan pair is homogeneous and retains finite tail energy. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def canonicalParameterResidualState (ν : ℂ) (Y Z : ℂ → ℝ → E₄)
    (lam : ℂ) (c : ℂ × ℂ) (V : ℝ → E₄) (r : ℝ) : E₄ :=
  V r-canonicalParameterStateCombination ν Y Z lam c r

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

noncomputable def radialAffineEuler (c : ℂ) (Q : ℝ → ℂ) (r : ℝ) : ℂ :=
  c*Q r+(r : ℂ)/2*deriv Q r

theorem radialAffineEuler_hasDerivAt (c : ℂ) (Q : ℝ → ℂ)
    (hQ : ContDiff ℝ ∞ Q) (r : ℝ) :
    HasDerivAt (radialAffineEuler c Q)
      (radialAffineEuler (c+1/2) (deriv Q) r) r := by
  have h0 := (hQ.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) r).hasDerivAt
  have hQ1 : ContDiff ℝ ∞ (deriv Q) := hQ.deriv'
  have h1 := (hQ1.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) r).hasDerivAt
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)/2) (1/2 : ℂ) r := by
    simpa only [id_eq,Complex.ofReal_one] using
      ((hasDerivAt_id r).ofReal_comp).div_const (2 : ℂ)
  convert! (h0.const_mul c).add (ht.mul h1) using 1
  all_goals try with_reducible_and_instances rfl
  dsimp only [radialAffineEuler]
  ring

theorem radialAffineEuler_deriv (c : ℂ) (Q : ℝ → ℂ)
    (hQ : ContDiff ℝ ∞ Q) :
    deriv (radialAffineEuler c Q)=radialAffineEuler (c+1/2) (deriv Q) := by
  funext r
  exact (radialAffineEuler_hasDerivAt c Q hQ r).deriv

theorem radialAffineEuler_second (c : ℂ) (Q : ℝ → ℂ)
    (hQ : ContDiff ℝ ∞ Q) :
    deriv (deriv (radialAffineEuler c Q))=
      radialAffineEuler (c+1) (deriv (deriv Q)) := by
  rw [radialAffineEuler_deriv c Q hQ,radialAffineEuler_deriv _ _ hQ.deriv']
  congr 1
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialEulerJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact iterated radial derivatives of the time-symmetry generator. -/

open scoped ContDiff
namespace DefocusingNLS

theorem contDiff_iteratedDeriv_infty {Q : ℝ → ℂ} (hQ : ContDiff ℝ ∞ Q) (N : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv N Q) := by
  induction N with
  | zero => exact hQ
  | succ N ih => rw [iteratedDeriv_succ]; exact ih.deriv'

theorem radialAffineEuler_contDiff (c : ℂ) (Q : ℝ → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (radialAffineEuler c Q) := by
  unfold radialAffineEuler
  have hd : ContDiff ℝ ∞ (deriv Q) := hQ.deriv'
  have hr : ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ)/2) :=
    Complex.ofRealCLM.contDiff.div_const (2 : ℂ)
  exact (contDiff_const.mul hQ).add (hr.mul hd)

theorem radialAffineEuler_iteratedDeriv (c : ℂ) (Q : ℝ → ℂ)
    (hQ : ContDiff ℝ ∞ Q) (N : ℕ) :
    iteratedDeriv N (radialAffineEuler c Q)=
      radialAffineEuler (c+(N : ℂ)/2) (iteratedDeriv N Q) := by
  induction N with
  | zero => simp only [iteratedDeriv_zero,Nat.cast_zero,zero_div,add_zero]
  | succ N ih =>
    rw [iteratedDeriv_succ,ih,radialAffineEuler_deriv _ _ (contDiff_iteratedDeriv_infty hQ N),
      ← iteratedDeriv_succ]
    congr 1
    push_cast
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhaseSpectralMode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The phase symmetry satisfies every regularity and integrability condition
retained for an actual radial spectral mode. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem iteratedDeriv_star_real (Q : ℝ → ℂ) (N : ℕ) :
    iteratedDeriv N (fun r => star (Q r))=fun r => star (iteratedDeriv N Q r) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [iteratedDeriv_succ,ih,deriv.star',iteratedDeriv_succ]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhysicalSlopeAsymptotic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The first radial derivative has the precise physical symbol order. -/

open Filter Set
namespace DefocusingNLS

theorem radialPhysicalExteriorSlope_scaled_norm (ν : ℂ) (Z : ℝ → ℂ × ℂ)
    (r : ℝ) (hr : 0 < r) :
    r^(1-ν.re)*‖radialPhysicalExteriorSlope ν Z r‖ =
      ‖ν*(Z (Real.log r)).1+(Z (Real.log r)).2‖ := by
  rw [radialPhysicalExteriorSlope,norm_mul,norm_div,radialPhysicalFactor_norm ν r hr,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,Real.rpow_sub hr,Real.rpow_one]
  have hp : r^ν.re ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSequenceExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Extend an indexed family without changing its values on increasing powers. -/

open Filter Topology
namespace DefocusingNLS

noncomputable def radialIndexedExtension {E : Type*} (s : ℕ → ℕ)
    (v w : ℕ → E) (n : ℕ) : E := by
  classical
  exact if h : ∃ i, s i=n then v (Classical.choose h) else w n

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

theorem spectral_iteratedDeriv_star (f : ℝ → ℂ) (N : ℕ) :
    iteratedDeriv N (fun r => star (f r))=fun r => star (iteratedDeriv N f r) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [iteratedDeriv_succ,ih,deriv.star',iteratedDeriv_succ]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTimeSpectralMode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual nonzero radial time-translation spectral mode. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem iteratedDeriv_conjugate_p0 (f : ℝ → ℂ) (N : ℕ) :
    iteratedDeriv N (fun r => star (f r))=fun r => star (iteratedDeriv N f r) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [iteratedDeriv_succ,ih,deriv.star',iteratedDeriv_succ]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTranslationSpectralMode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual translation mode, including its weighted top derivative and
nonvanishing at a positive radius. -/

open Filter Topology Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem iteratedDeriv_conjugate_p1 (f : ℝ → ℂ) (N : ℕ) :
    iteratedDeriv N (fun r => star (f r))=fun r => star (iteratedDeriv N f r) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [iteratedDeriv_succ,ih,deriv.star',iteratedDeriv_succ]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarGreen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar Dirichlet/outgoing Green formula used on the high-frequency shell.
The sign of its diagonal jump is recorded explicitly. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralScalarWronskian (D U : ℂ × ℂ) : ℂ :=
  D.1 * U.2 - D.2 * U.1

noncomputable def spectralScalarField (V : ℂ) (u : ℂ × ℂ) : ℂ × ℂ :=
  (u.2, -V * u.1)

noncomputable def spectralScalarGreenState (D U : ℝ → ℂ × ℂ)
    (W : ℂ) (r t : ℝ) : ℂ × ℂ :=
  if r ≤ t then ((U t).1 / W) • D r else ((D t).1 / W) • U r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar flux is conserved by the limiting real Airy equation.
Its derivative for a complex coefficient is computed exactly. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralScalarFlux (q : ℂ × ℂ) : ℝ := (star q.1*q.2).im

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarModulus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact real identities behind the forbidden-side Airy growth argument. -/

namespace DefocusingNLS

noncomputable def spectralScalarMass (q : ℂ × ℂ) : ℝ := Complex.normSq q.1
noncomputable def spectralScalarMomentum (q : ℂ × ℂ) : ℝ := (star q.1*q.2).re

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAiryRiccati
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The logarithmic modulus slope of a nonzero-flux Airy solution satisfies
an exact scalar Riccati equation. -/

namespace DefocusingNLS

noncomputable def spectralAirySlope (q : ℝ → ℂ × ℂ) (t : ℝ) : ℝ :=
  spectralScalarMomentum (q t)/(Real.sqrt t*spectralScalarMass (q t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellNorm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scaled value/derivative norm in the fixed-shell transfer estimate.
Here `k` is the square root of the regularized frequency magnitude. -/

namespace DefocusingNLS

noncomputable def spectralShellNorm (k : ℝ) (u : ℂ × ℂ) : ℝ :=
  k * ‖u.1‖ + k⁻¹ * ‖u.2‖

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCouplingEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two-channel perturbation has small Green norm when the scalar shell
frequencies are large. The coefficient decay is exactly the exterior r⁻² decay. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralShellPairNorm (kp km : ℝ) (u : (ℂ × ℂ) × (ℂ × ℂ)) : ℝ :=
  max (spectralShellNorm kp u.1) (spectralShellNorm km u.2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarGreenIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual integral solution of the scalar inhomogeneous boundary problem. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralScalarGreenIntegral (R E : ℝ) (D U : ℝ → ℂ × ℂ)
    (W : ℂ) (f : ℝ → ℂ) (r : ℝ) : ℂ × ℂ :=
  (∫ t in R..r, (D t).1*f t/W) • U r +
    (∫ t in r..E, (U t).1*f t/W) • D r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoupledBoundarySystem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact scalar Green data, and the resulting two-channel outgoing boundary
estimate. The remote error is measured against the two endpoint values. -/

open Set
namespace DefocusingNLS

structure SpectralScalarBoundarySystem (R E A : ℝ) where
  k : ℝ → ℝ
  V : ℝ → ℂ
  beta : ℂ
  D : ℝ → ℂ × ℂ
  U : ℝ → ℂ × ℂ
  W : ℂ
  continuous_k : ContinuousOn k (Icc R E)
  positive_k : ∀ r ∈ Icc R E, 0 < k r
  continuous_D : ContinuousOn D (Icc R E)
  continuous_U : ContinuousOn U (Icc R E)
  ode_D : ∀ r ∈ Icc R E, HasDerivAt D (spectralScalarField (V r) (D r)) r
  ode_U : ∀ r ∈ Icc R E, HasDerivAt U (spectralScalarField (V r) (U r)) r
  left_D : (D R).1 = 0
  left_U : (U R).1 ≠ 0
  right_U : (U E).2 = beta*(U E).1
  wronskian_ne : W ≠ 0
  wronskian : ∀ r ∈ Icc R E, spectralScalarWronskian (D r) (U r) = W
  green : ∀ r ∈ Icc R E, ∀ t ∈ Icc R E,
    spectralShellNorm (k r) (spectralScalarGreenState D U W r t) ≤ A/k t

noncomputable def SpectralScalarBoundarySystem.extension {R E A : ℝ}
    (S : SpectralScalarBoundarySystem R E A) (z : ℂ) (r : ℝ) : ℂ × ℂ :=
  (z/(S.U R).1) • S.U r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundaryBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Enlarging a Green constant preserves the constructed boundary system. -/

open Set
namespace DefocusingNLS

noncomputable def SpectralScalarBoundarySystem.withBound {R E A : ℝ}
    (S : SpectralScalarBoundarySystem R E A) (B : ℝ) (hAB : A ≤ B) :
    SpectralScalarBoundarySystem R E B :=
  { S with
    green := fun r hr t ht => (S.green r hr t ht).trans
      (div_le_div_of_nonneg_right hAB (S.positive_k t ht).le) }

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLowerOrderDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual lower-order spectral derivative contains the volume rotation
and the derivative of the outgoing boundary operator. -/

namespace DefocusingNLS

local instance instIsBoundedSMulComplexContinuousLinearMapIdProd_solutions_rb42bf6_1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    IsBoundedSMul ℂ ((F × F) × (ℂ × ℂ) →L[ℂ] E) := by
  convert! (NormedSpace.toIsBoundedSMul (𝕜 := ℂ)
    (E := (F × F) × (ℂ × ℂ) →L[ℂ] E))
noncomputable def spectralWeakOperatorSlope {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : E →L[ℂ] F × F) (T : E →L[ℂ] ℂ × ℂ)
    (Q : F →L[ℂ] F) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) :
    (F × F) × (ℂ × ℂ) →L[ℂ] E :=
  -(((spectralPairRiesz V).comp (Q.prodMap Q)).comp
    ((spectralPairSkew F).comp (ContinuousLinearMap.fst ℂ (F × F) (ℂ × ℂ)))) +
    ((spectralPairRiesz T).comp B).comp (ContinuousLinearMap.snd ℂ (F × F) (ℂ × ℂ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralChainFluxSystem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual first chain obeys the derivative of the classical flux ODE. -/

open Set MeasureTheory
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralFluxFieldSlope (μ : ℝ) (r : ℝ) (U : E₄) : E₄ :=
  ((0,0),((r : ℂ)^11*(μ : ℂ)*U.1.2,-(r : ℂ)^11*(μ : ℂ)*U.1.1))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoreBoundaryLinear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two free core conditions form a fixed continuous complex linear map. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralFreeCoreBoundaryCLM (ell : ℕ) (r : ℝ) : E₄ →L[ℂ] (Fin 2 → ℂ) :=
  let p := ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)
  let n := ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)
  let v := ContinuousLinearMap.fst ℂ ℂ ℂ
  let d := ContinuousLinearMap.snd ℂ ℂ ℂ
  ContinuousLinearMap.pi (fun i => if i = 0 then v.comp p + v.comp n else
    d.comp p - d.comp n - ((ell : ℂ)/(r : ℂ)) • (v.comp p-v.comp n))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDilationPairing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The skew cancellation for the dilation test uses its real constant shift.
This is the pointwise algebra behind the complex virial identity. -/

namespace DefocusingNLS

noncomputable def spectralDilationCross (w s : ℝ) (f g df dg : ℂ) : ℂ :=
  star ((s : ℂ)*g+(w : ℂ)*dg)*f-star ((s : ℂ)*f+(w : ℂ)*df)*g

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFluxRobin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The boundary operator of the weak flux equation is the weighted Robin operator. -/

namespace DefocusingNLS

noncomputable def spectralFluxBoundary (R μ A : ℝ)
    (M : ℂ × ℂ →L[ℂ] ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  ((R : ℂ)^11) • ((μ : ℂ) • M-(A : ℂ) • spectralPairSkew ℂ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFluxBoundaryDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The parameter derivative of the weighted Robin boundary operator. -/

namespace DefocusingNLS

noncomputable def spectralFluxBoundarySlope (R μ : ℝ)
    (M' : ℂ × ℂ →L[ℂ] ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  ((R : ℂ)^11) • ((μ : ℂ) • M')

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteReductionStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! One exact near-identity reduction step for the four remote coordinates.
The commutator cancels the off-block coefficient before any norm estimate. -/

namespace DefocusingNLS

abbrev SpectralRemoteSpace := (ℂ × ℂ) × (ℂ × ℂ)
abbrev SpectralRemoteOperator := SpectralRemoteSpace →L[ℂ] SpectralRemoteSpace

noncomputable def spectralRemoteReducedRemainder
    (L B B₀ S dS : SpectralRemoteOperator) : SpectralRemoteOperator :=
  Ring.inverse (1+S)*((L+B)*(1+S)-dS)-(L+B₀)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteInverseJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed-order bounds for inversion of the remote changes of variables.
The same constant works for every path whose jets obey the stated bounds. -/

open Set
open scoped ContDiff
namespace DefocusingNLS

noncomputable def spectralRemoteInverseMap (S : SpectralRemoteOperator) : SpectralRemoteOperator :=
  Ring.inverse (1+S)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteFiniteReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite remote block reduction. Every iteration gains two powers, with
uniform bounds for all fixed logarithmic derivatives. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

abbrev SpectralRemoteSuperOperator := SpectralRemoteOperator →L[ℝ] SpectralRemoteOperator

noncomputable def spectralRemoteReductionData
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator)
    (P : SpectralRemoteSuperOperator) (K : ℕ → ℝ → SpectralRemoteSuperOperator) :
    ℕ → (ℕ → ℝ → SpectralRemoteOperator) × (ℕ → ℝ → SpectralRemoteOperator)
  | 0 => (fun _ _ => 0, B)
  | m+1 =>
    let d := spectralRemoteReductionData Lambda B P K m
    let A := d.1
    let R := d.2
    let S := fun n t => K n t (R n t)
    let A' := fun n t => A n t+P (R n t)
    (A', fun n t => spectralRemoteReducedRemainder
      (Lambda n t) (A n t+R n t) (A' n t) (S n t) (deriv (S n) t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteReductionFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The finite product of the remote near-identity changes. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

noncomputable def spectralRemoteReductionChange
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator)
    (P : SpectralRemoteSuperOperator) (K : ℕ → ℝ → SpectralRemoteSuperOperator)
    (m n : ℕ) (t : ℝ) : SpectralRemoteOperator :=
  K n t ((spectralRemoteReductionData Lambda B P K m).2 n t)

noncomputable def spectralRemoteReductionFrame
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator)
    (P : SpectralRemoteSuperOperator) (K : ℕ → ℝ → SpectralRemoteSuperOperator) :
    ℕ → ℕ → ℝ → SpectralRemoteOperator
  | 0 => fun _ _ => 1
  | m+1 => fun n t => spectralRemoteReductionFrame Lambda B P K m n t *
    (1+spectralRemoteReductionChange Lambda B P K m n t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The four-coordinate off-block Sylvester equation. The outgoing two-plane
is kept intact, so no separation is required between its two eigenvalues. -/

namespace DefocusingNLS

abbrev SpectralRemoteIndex := Fin 2 × Fin 2

def spectralRemoteBlock (j : SpectralRemoteIndex) : Fin 3 :=
  if j.2 = 0 then 0 else if j.1 = 0 then 1 else 2

noncomputable def spectralRemoteBlockPart
    (B : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) :
    Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ :=
  fun i j => if spectralRemoteBlock i = spectralRemoteBlock j then B i j else 0

noncomputable def spectralRemoteOffChange (r : ℝ) (lambda : SpectralRemoteIndex → ℂ)
    (B : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) :
    Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ :=
  fun i j => if spectralRemoteBlock i = spectralRemoteBlock j then 0 else
    -(B i j)/((r : ℂ)^2*(lambda i-lambda j))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteRootBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform gaps between the outgoing two-plane and each incoming line.
No gap is imposed within the outgoing block. -/

namespace DefocusingNLS

noncomputable def spectralRemoteDiagonalRoot (c : Fin 2 → ℝ) (i : SpectralRemoteIndex) : ℂ :=
  homogeneousSpectralLocalizationRemoteRoot (if i.1 = 0 then 1 else -1)
    (if i.2 = 0 then 1 else -1) (c i.1)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteGapSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The separated root denominators have uniform logarithmic jets. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

noncomputable def spectralRemoteRootDomain : Set (Fin 2 → ℝ) :=
  {c | ∀ i, c i < 1/16}

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteMatrixOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact matrix realization of the four remote coordinates. -/

namespace DefocusingNLS

noncomputable def spectralRemoteIndexEquiv : (Fin 2 ⊕ Fin 2) ≃ SpectralRemoteIndex where
  toFun := Sum.elim (fun j => (0,j)) (fun j => (1,j))
  invFun := fun j => if j.1 = 0 then Sum.inl j.2 else Sum.inr j.2
  left_inv := by intro j; cases j <;> simp
  right_inv := by intro j; rcases j with ⟨i,j⟩; fin_cases i <;> simp

noncomputable def spectralRemoteBasis : Module.Basis SpectralRemoteIndex ℂ SpectralRemoteSpace :=
  ((Module.Basis.finTwoProd ℂ).prod (Module.Basis.finTwoProd ℂ)).reindex spectralRemoteIndexEquiv

noncomputable def spectralRemoteMatrixEquiv :
    (Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) ≃ₐ[ℂ] SpectralRemoteOperator :=
  (Matrix.toLinAlgEquiv spectralRemoteBasis).trans
    (Module.End.toContinuousLinearMap (𝕜 := ℂ) SpectralRemoteSpace)

noncomputable def spectralRemoteMatrixOperator
    (M : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) : SpectralRemoteOperator :=
  spectralRemoteMatrixEquiv M

theorem spectralRemoteMatrixOperator_add (M N : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) :
    spectralRemoteMatrixOperator (M+N) = spectralRemoteMatrixOperator M+spectralRemoteMatrixOperator N :=
  map_add spectralRemoteMatrixEquiv M N

noncomputable def spectralRemoteMatrixOperatorL :
    (Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) →L[ℝ] SpectralRemoteOperator :=
  (LinearMap.toContinuousLinearMap spectralRemoteMatrixEquiv.toLinearMap).restrictScalars ℝ

noncomputable def spectralRemoteOperatorMatrix (A : SpectralRemoteOperator) :
    Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ := spectralRemoteMatrixEquiv.symm A

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteBlockOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The matrix block projection and Sylvester inverse as operators on the
actual four-dimensional remote state space. -/

namespace DefocusingNLS

noncomputable def spectralRemoteOperatorMatrixL :
    SpectralRemoteOperator →L[ℝ] Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ :=
  (LinearMap.toContinuousLinearMap spectralRemoteMatrixEquiv.symm.toLinearMap).restrictScalars ℝ

noncomputable def spectralRemoteBlockMatrixL :
    (Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) →L[ℝ]
      Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ :=
  (LinearMap.toContinuousLinearMap ({
      toFun := spectralRemoteBlockPart
      map_add' := by
        intro A B
        ext i j
        by_cases h : spectralRemoteBlock i = spectralRemoteBlock j <;>
          simp [spectralRemoteBlockPart,h]
      map_smul' := by
        intro c A
        ext i j
        by_cases h : spectralRemoteBlock i = spectralRemoteBlock j <;>
          simp [spectralRemoteBlockPart,h] } :
        (Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) →ₗ[ℂ]
          Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ)).restrictScalars ℝ

noncomputable def spectralRemoteBlockOperator : SpectralRemoteSuperOperator :=
  spectralRemoteMatrixOperatorL.comp (spectralRemoteBlockMatrixL.comp spectralRemoteOperatorMatrixL)

noncomputable def spectralRemoteSylvesterMatrixL (r : ℝ) (lambda : SpectralRemoteIndex → ℂ) :
    (Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) →L[ℝ]
      Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ :=
  (LinearMap.toContinuousLinearMap ({
      toFun := spectralRemoteOffChange r lambda
      map_add' := by
        intro A B
        ext i j
        by_cases h : spectralRemoteBlock i = spectralRemoteBlock j <;>
          simp [spectralRemoteOffChange,h,add_div,add_comm]
      map_smul' := by
        intro c A
        ext i j
        by_cases h : spectralRemoteBlock i = spectralRemoteBlock j
        · simp [spectralRemoteOffChange,h]
        · simp only [spectralRemoteOffChange,h,ite_false, if_false,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]
          ring } :
        (Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) →ₗ[ℂ]
          Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ)).restrictScalars ℝ

noncomputable def spectralRemoteSylvesterOperator (r : ℝ) (lambda : SpectralRemoteIndex → ℂ) :
    SpectralRemoteSuperOperator :=
  spectralRemoteMatrixOperatorL.comp
    ((spectralRemoteSylvesterMatrixL r lambda).comp spectralRemoteOperatorMatrixL)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteHadamardOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A fixed linear map lifts entrywise multipliers to Sylvester operators. -/

namespace DefocusingNLS

noncomputable def spectralRemoteHadamardMatrix
    (M : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) :
    (Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) →L[ℂ]
      Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun N => M.hadamard N
    map_add' := by intro N P; exact Matrix.hadamard_add M N P
    map_smul' := by intro c N; exact Matrix.hadamard_smul M N c }

noncomputable def spectralRemoteHadamardOperator
    (M : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) : SpectralRemoteSuperOperator :=
  spectralRemoteMatrixOperatorL.comp
    (((spectralRemoteHadamardMatrix M).restrictScalars ℝ).comp spectralRemoteOperatorMatrixL)

theorem spectralRemoteHadamardOperator_apply
    (M : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) (A : SpectralRemoteOperator) :
    spectralRemoteHadamardOperator M A =
      spectralRemoteMatrixOperator (M.hadamard (spectralRemoteOperatorMatrix A)) := rfl

noncomputable def spectralRemoteHadamardOperatorL :
    (Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) →L[ℝ] SpectralRemoteSuperOperator :=
  LinearMap.toContinuousLinearMap {
    toFun := spectralRemoteHadamardOperator
    map_add' := by
      intro M N
      apply ContinuousLinearMap.ext
      intro A
      simp only [spectralRemoteHadamardOperator_apply,add_apply,
        Matrix.add_hadamard,spectralRemoteMatrixOperator_add]
    map_smul' := by
      intro c M
      apply ContinuousLinearMap.ext
      intro A
      simp only [spectralRemoteHadamardOperator_apply,smul_apply]
      change spectralRemoteMatrixOperator ((c • M).hadamard (spectralRemoteOperatorMatrix A)) =
        c • spectralRemoteMatrixOperator (M.hadamard (spectralRemoteOperatorMatrix A))
      rw [Matrix.smul_hadamard]
      exact map_smul spectralRemoteMatrixOperatorL c _ }

noncomputable def spectralRemoteGapMatrix (lambda : SpectralRemoteIndex → ℂ) :
    Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ :=
  fun i j => if spectralRemoteBlock i = spectralRemoteBlock j then 0 else -(lambda i-lambda j)⁻¹

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteRootReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite block reduction for the actual remote leading roots. The
Sylvester equations and all uniform derivative bounds are discharged here. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def spectralRemoteLeadingOperator (c : Fin 2 → ℝ) (t : ℝ) :
    SpectralRemoteOperator :=
  spectralRemoteMatrixOperator (Matrix.diagonal
    (fun i => (Real.exp t : ℂ)^2*spectralRemoteDiagonalRoot c i))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteEulerState
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact logarithmic coordinates used by the remote block reduction. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def spectralRemoteEulerState (f g : ℝ → ℂ) (t : ℝ) : ℂ × ℂ :=
  (f (Real.exp t),g (Real.exp t)/(Real.exp t : ℂ))

noncomputable def spectralRemoteEulerChannelField
    (h b a sigma omega eta : ℝ) (D C v : ℂ) (t : ℝ) (u : ℂ × ℂ) : ℂ × ℂ :=
  let c := h*omega*Real.exp (-2*t)+eta*Real.exp (-4*t)
  ((Real.exp t : ℂ)^2*u.2,
    (Real.exp t : ℂ)^2*((c : ℂ)*u.1-(h : ℂ)*Complex.I/2*u.2)+
      (-12*u.2+(-(b : ℂ)-(h : ℂ)*Complex.I*((a : ℂ)+(sigma : ℂ))+D)*u.1+C*v))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteEigenpair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual harmonic radial eigenpair satisfies the remote Euler system. -/

namespace DefocusingNLS

noncomputable def spectralRemoteEigenpairState (f g : ℝ → ℂ) (t : ℝ) : SpectralRemoteSpace :=
  (spectralRemoteEulerState f (deriv f) t,spectralRemoteEulerState g (deriv g) t)

noncomputable def spectralRemoteEulerField (a b sigma omega eta : ℝ)
    (D C : ℂ) (t : ℝ) (u : SpectralRemoteSpace) : SpectralRemoteSpace :=
  (spectralRemoteEulerChannelField 1 b a sigma omega eta D C u.2.1 t u.1,
   spectralRemoteEulerChannelField (-1) b a sigma omega eta (star D) (star C) u.1.1 t u.2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteInitialFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact diagonalization of each physical remote leading block. -/

namespace DefocusingNLS

noncomputable def spectralRemoteInitialFramePart (h c : ℝ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  spectralTwoColumns (1,homogeneousSpectralLocalizationRemoteRoot h 1 c)
    (1,homogeneousSpectralLocalizationRemoteRoot h (-1) c)

noncomputable def spectralRemoteLeadingPart (h c : ℝ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  spectralTwoColumns (0,(c : ℂ)) (1,-(h : ℂ)*Complex.I/2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePhysicalFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical four-coordinate eigenvector frame and its exact diagonalization. -/

namespace DefocusingNLS

noncomputable def spectralRemoteInitialFrame (c : Fin 2 → ℝ) : SpectralRemoteOperator :=
  (spectralRemoteInitialFramePart 1 (c 0)).prodMap
    (spectralRemoteInitialFramePart (-1) (c 1))

noncomputable def spectralRemotePhysicalLeading (c : Fin 2 → ℝ) : SpectralRemoteOperator :=
  (spectralRemoteLeadingPart 1 (c 0)).prodMap
    (spectralRemoteLeadingPart (-1) (c 1))

noncomputable def spectralRemoteInitialFrameInverse (c : Fin 2 → ℝ) : SpectralRemoteOperator :=
  (spectralValueInverse (1,homogeneousSpectralLocalizationRemoteRoot 1 1 (c 0))
    (1,homogeneousSpectralLocalizationRemoteRoot 1 (-1) (c 0))).prodMap
  (spectralValueInverse (1,homogeneousSpectralLocalizationRemoteRoot (-1) 1 (c 1))
    (1,homogeneousSpectralLocalizationRemoteRoot (-1) (-1) (c 1)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePairRobin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two-channel Liouville Robin estimate follows from the small incoming coordinates. -/

namespace DefocusingNLS

noncomputable def spectralRemoteLiouvilleState (E : ℝ) (z : SpectralRemoteSpace) : SpectralRemoteSpace :=
  ((homogeneousSpectralLocalizationFactor 1 E*z.1.1,
    homogeneousSpectralLocalizationFactor 1 E*((E : ℂ)*z.1.2+homogeneousSpectralLocalizationSlope 1 E*z.1.1)),
   (homogeneousSpectralLocalizationFactor (-1) E*z.2.1,
    homogeneousSpectralLocalizationFactor (-1) E*((E : ℂ)*z.2.2+homogeneousSpectralLocalizationSlope (-1) E*z.2.1)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalLiouvillePair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual radial eigenpair in the physical coordinates used by the
two scalar Green operators. -/

open Set
namespace DefocusingNLS

noncomputable def spectralPhysicalLiouvillePair (f g : ℝ → ℂ) (r : ℝ) :
    (ℂ × ℂ) × (ℂ × ℂ) :=
  (homogeneousSpectralLocalizationState 1 (fun t => (f t, deriv f t)) r,
   homogeneousSpectralLocalizationState (-1) (fun t => (g t, deriv g t)) r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralForcedMomentum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The real momentum identity for the actual forced scalar pair. -/

namespace DefocusingNLS

noncomputable def spectralPairMomentum (q : (ℂ × ℂ) × (ℂ × ℂ)) : ℝ :=
  spectralScalarMomentum q.1+spectralScalarMomentum q.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarTransferKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The initial-value transfer kernel of an approximate scalar frame.
Its exponential factor involves only the difference of the same channel's action. -/

namespace DefocusingNLS

noncomputable def spectralScalarTransferKernel (D U : ℝ → ℂ × ℂ)
    (W : ℂ) (r t : ℝ) : ℂ × ℂ :=
  ((D t).1/W) • U r-((U t).1/W) • D r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFrameBranch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Isolate one approximate branch from the two-column transfer by subtracting
the matching first-coordinate multiple at the terminal point. -/

namespace DefocusingNLS

noncomputable def spectralFrameTransfer (D U : ℝ → ℂ × ℂ) (W : ℂ)
    (r t : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (spectralScalarWronskian q (U t)/W) • D r +
    (spectralScalarWronskian (D t) q/W) • U r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeODEUniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Backward propagation of the free physical equation from its outer trace. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralFreePhysicalPairField (b ζ η : ℂ) (r : ℝ) (Z : E₄) : E₄ :=
  (spectralFreePhysicalField 1 b ζ η r Z.1,spectralFreePhysicalField (-1) b ζ η r Z.2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeChainDifference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Subtracting an outgoing parameter derivative removes the physical chain source. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralFreeChainSource (U : E₄) : E₄ :=
  ((0,-Complex.I*U.1.1),(0,Complex.I*U.2.1))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeClassicalFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Divergence identities for the finite-pressure radial eigenvalue system. -/

namespace DefocusingNLS

noncomputable def spectralGaugeFirstFlux (μ A : ℝ → ℝ) (f g : ℝ → ℂ) (r : ℝ) : ℂ :=
  (r : ℂ)^11*((μ r : ℂ)*deriv f r-(A r : ℂ)*g r)

noncomputable def spectralGaugeSecondFlux (μ A : ℝ → ℝ) (f g : ℝ → ℂ) (r : ℝ) : ℂ :=
  (r : ℂ)^11*((μ r : ℂ)*deriv g r+(A r : ℂ)*f r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeCoordinateEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact value energy and two-sided derivative estimates for the actual
physical/gauge coordinate map. -/

namespace DefocusingNLS

noncomputable def spectralCoordinateEnergy (x : ℂ × ℂ) : ℝ := ‖x.1‖^2+‖x.2‖^2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeRobinDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Parameter differentiation commutes with the fixed profile gauge. -/

namespace DefocusingNLS

noncomputable def spectralGaugeRobinSlope (q : ℂ) (M' : ℂ × ℂ →L[ℂ] ℂ × ℂ) :
    ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (spectralGaugeInverse q).comp (M'.comp (spectralGaugeColumns q))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGrowingProjection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A relative growing-coefficient margin follows from a slope near the
positive real branch. The bound is independent of the observation point. -/

namespace DefocusingNLS

noncomputable def spectralGrowingCoefficient (k delta : ℝ) (u : ℂ × ℂ) : ℂ :=
  (u.2+((k^2+delta : ℝ) : ℂ)*u.1)/(2*(k : ℂ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSquareRootJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact first two momentum derivatives used in the WKB residual. -/

namespace DefocusingNLS

noncomputable def spectralWKBSquaredMomentum (sign F gamma : ℝ) : ℂ :=
  (sign : ℂ)*((F : ℂ)+Complex.I*(gamma : ℂ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleFrequencyJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Momentum jets for the actual scalar Liouville frequency on either side of its turn. -/

namespace DefocusingNLS

noncomputable def spectralLiouvilleSlope (eta r : ℝ) : ℝ :=
  r/8+2*(eta+99/4)/r^3

noncomputable def spectralLiouvilleSecond (eta r : ℝ) : ℝ :=
  1/8-6*(eta+99/4)/r^4

noncomputable def spectralLiouvilleMomentum (sign h b eta omega gamma r : ℝ) : ℂ :=
  Complex.sqrt (spectralWKBSquaredMomentum sign
    (homogeneousSpectralLocalizationFrequency h b eta omega r) gamma)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact residual of the complex Liouville momentum is controlled by the
real frequency derivatives, on either side of a turning point. -/

namespace DefocusingNLS

noncomputable def spectralLiouvilleResidual
    (sign h b eta omega gamma r : ℝ) : ℂ :=
  let p := spectralLiouvilleMomentum sign h b eta omega gamma r
  homogeneousSpectralWKBResidual p
    ((sign : ℂ)*(spectralLiouvilleSlope eta r : ℂ)/(2*p))
    ((sign : ℂ)*(spectralLiouvilleSecond eta r : ℂ)/(2*p)-
      ((sign : ℂ)*(spectralLiouvilleSlope eta r : ℂ))^2/(4*p^3))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleUniformError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Endpoint bounds control the reflected WKB error uniformly when the
left endpoint moves through a fixed shell. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralLiouvilleConeError (h b eta omega gamma R E : ℝ) : ℝ :=
  let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
  let J := ∫ t in R..E, (25/4 : ℝ)*‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/‖p t‖
  let H := (∫ t in R..E, p t).re
  (25/4 : ℝ)*Real.exp J*J+(25/8)*Real.exp (-2*H)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalShellEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Transfer the normalized physical H¹ shell bound to the Liouville
Cauchy energy used for selecting a good point. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralPhysicalShellDensity (f g : ℝ → ℂ) (r : ℝ) : ℝ :=
  r^11*(‖f r‖^2+‖deriv f r‖^2+‖g r‖^2+‖deriv g r‖^2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleWeightedEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The vanishing scaled Liouville Cauchy data control the frequency-weighted
physical boundary energy, with constants depending only on the fixed radius. -/

open Filter Topology
namespace DefocusingNLS

noncomputable def spectralWeightedCauchyEnergy (omega : ℝ) (f g : ℝ → ℂ) (r : ℝ) : ℝ :=
  omega*(‖f r‖^2+‖g r‖^2)+‖deriv f r‖^2+‖deriv g r‖^2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRootConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Explicit construction of the unique positive turning radius and its
Airy scale for the actual radial frequency. -/

namespace DefocusingNLS

noncomputable def spectralTurningRoot (h b eta omega : ℝ) : ℝ :=
  Real.sqrt (8*(Real.sqrt ((b-h*omega)^2+(eta+99/4)/4)-(b-h*omega)))

noncomputable def spectralTurningRootScale (eta r : ℝ) : ℝ :=
  (spectralLiouvilleSlope eta r ^ (1/3 : ℝ))⁻¹

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNaturalRadius
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Construct the natural remote radius; its escape follows from the
angular-dominated hypothesis rather than an additional radius assumption. -/

open Filter
namespace DefocusingNLS

noncomputable def spectralNaturalRadius (ell : ℕ) (omega : ℝ) : ℝ :=
  16*Real.sqrt (max ((ell : ℝ)+1) omega)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarFiniteExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Existence of the scalar comparison solutions on every compact interval,
using the weighted Picard construction. -/

open Set
namespace DefocusingNLS

noncomputable def spectralScalarFiniteField (a T : ℝ) (V : ℝ → ℂ) (hV : Continuous V) :
    C((Icc (0 : ℝ) T) × (ℂ × ℂ),ℂ × ℂ) where
  toFun x := spectralScalarField (V (a+(x.1 : ℝ))) x.2
  continuous_toFun := by
    exact continuous_snd.snd.prodMk
      (((hV.comp (continuous_const.add (continuous_subtype_val.comp continuous_fst))).neg).mul
        continuous_snd.fst)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An explicit WKB frame with constant Wronskian, for the scalar transfer
on either side of the turning interval. -/

namespace DefocusingNLS

noncomputable def spectralWKBValue (a S : ℂ) : ℂ := a*Complex.exp S

noncomputable def spectralWKBState (chi p v a S : ℂ) : ℂ × ℂ :=
  (spectralWKBValue a S,homogeneousSpectralWKBLog chi p v*spectralWKBValue a S)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBAmplitude
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Construct the WKB amplitude by an actual scalar integral. Its normalization
is propagated by differentiation; no choice of a logarithm branch is needed. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralWKBAmplitude (R : ℝ) (a₀ : ℂ) (p v : ℝ → ℂ) (r : ℝ) : ℂ :=
  a₀*Complex.exp (∫ t in R..r, -(v t/(2*p t)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar WKB frame is constructed from integrals, including its
normalization. Its constant Wronskian and differential equation are derived. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralWKBInitialAmplitude (z : ℂ) : ℂ := (Complex.sqrt z)⁻¹

noncomputable def spectralWKBPhase (R : ℝ) (chi : ℂ) (p : ℝ → ℂ) (r : ℝ) : ℂ :=
  chi*(∫ t in R..r, p t)

noncomputable def spectralWKBFrame (R : ℝ) (chi : ℂ) (p v : ℝ → ℂ) (r : ℝ) : ℂ × ℂ :=
  spectralWKBState chi (p r) (v r)
    (spectralWKBAmplitude R (spectralWKBInitialAmplitude (p R)) p v r)
    (spectralWKBPhase R chi p r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarDuhamel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Initial-value variation of constants on a closed shell. The frame and the
solution need differential equations only in the interior. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralScalarDuhamelIntegral (R : ℝ) (D U : ℝ → ℂ × ℂ)
    (W : ℂ) (f : ℝ → ℂ) (r : ℝ) : ℂ × ℂ :=
  (∫ t in R..r, (D t).1*f t/W) • U r -
    (∫ t in R..r, (U t).1*f t/W) • D r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOscillatoryData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact normalized outgoing Cauchy data and their nonzero flux. -/

namespace DefocusingNLS

noncomputable def spectralOscillatoryData (h k : ℝ) : ℂ × ℂ :=
  ((k : ℂ)⁻¹,(h : ℂ)*Complex.I*(k : ℂ))

theorem spectralOscillatoryData_robin (h k : ℝ) (hk : k≠0) :
    (spectralOscillatoryData h k).2=
      ((h : ℂ)*Complex.I*(k : ℂ)^2)*(spectralOscillatoryData h k).1 := by
  dsimp only [spectralOscillatoryData]
  have hkC : (k : ℂ)≠0 := by exact_mod_cast hk
  field_simp [hkC]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnErrorLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The explicit no-turn branch error vanishes with the escaping imaginary
spectral parameter. -/

open Filter Topology
namespace DefocusingNLS

noncomputable def spectralNoTurnResidualBound (C R omega : ℝ) : ℝ :=
  2*((5/16)*(2/R+4*C/R^3)+3/(4*R))/Real.sqrt (omega/2)

noncomputable def spectralNoTurnBranchError (C R omega E : ℝ) : ℝ :=
  let B := (5/2 : ℝ)*Real.exp 256
  let J := spectralNoTurnResidualBound C R omega
  6*(B^2)^2*Real.exp (B^2*J)*J+B^2*264/E^2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarReflection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Reflection of scalar Cauchy states and construction from terminal data. -/

open Set
namespace DefocusingNLS

noncomputable def spectralScalarReflect (a b : ℝ) (q : ℝ → ℂ × ℂ) (r : ℝ) : ℂ × ℂ :=
  ((q (a+b-r)).1,-(q (a+b-r)).2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNormalizedBoundarySystem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Convert normalized scalar comparison solutions into the exact boundary
systems used in the coupled absorption theorem. -/

open Set
namespace DefocusingNLS

theorem spectralOscillatoryData_frequency_robin (h F : ℝ) :
    (spectralOscillatoryData h (Real.sqrt (Real.sqrt F))).2 =
      ((h : ℂ)*Complex.I*(Real.sqrt F : ℂ))*
        (spectralOscillatoryData h (Real.sqrt (Real.sqrt F))).1 := by
  by_cases hk : Real.sqrt (Real.sqrt F) = 0
  · simp [spectralOscillatoryData,hk]
  · have hs : (Real.sqrt (Real.sqrt F) : ℂ)^2 = (Real.sqrt F : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Real.sqrt_nonneg F)
    simpa only [hs] using spectralOscillatoryData_robin h (Real.sqrt (Real.sqrt F)) hk

noncomputable def spectralNormalizedBoundarySystem
    (R E A h F : ℝ) (hRE : R ≤ E) (k : ℝ → ℝ) (V : ℝ → ℂ)
    (D U : ℝ → ℂ × ℂ) (W : ℂ)
    (hk : ContinuousOn k (Icc R E)) (hkp : ∀ r ∈ Icc R E, 0 < k r)
    (hD : ContinuousOn D (Icc R E)) (hU : ContinuousOn U (Icc R E))
    (hDD : ∀ r ∈ Icc R E, HasDerivAt D (spectralScalarField (V r) (D r)) r)
    (hUD : ∀ r ∈ Icc R E, HasDerivAt U (spectralScalarField (V r) (U r)) r)
    (hDR : D R = (0,(k R : ℂ)))
    (hUE : U E = spectralOscillatoryData h (Real.sqrt (Real.sqrt F)))
    (hW : W ≠ 0) (hdet : ∀ r ∈ Icc R E, spectralScalarWronskian (D r) (U r) = W)
    (hgreen : ∀ r ∈ Icc R E, ∀ t ∈ Icc R E,
      spectralShellNorm (k r) (spectralScalarGreenState D U W r t) ≤ A/k t) :
    SpectralScalarBoundarySystem R E A where
  k := k
  V := V
  beta := (h : ℂ)*Complex.I*(Real.sqrt F : ℂ)
  D := D
  U := U
  W := W
  continuous_k := hk
  positive_k := hkp
  continuous_D := hD
  continuous_U := hU
  ode_D := hDD
  ode_U := hUD
  left_D := by rw [hDR]
  left_U := by
    intro he
    have hd := hdet R ⟨le_rfl,hRE⟩
    simp only [hDR,spectralScalarWronskian,he,mul_zero,zero_mul,sub_self] at hd
    exact hW hd.symm
  right_U := by rw [hUE]; exact spectralOscillatoryData_frequency_robin h F
  wronskian_ne := hW
  wronskian := hdet
  green := hgreen

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningCoefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual complex Liouville coefficient converges to the Airy coefficient
on each fixed rescaled interval, with an explicit uniform error. -/

namespace DefocusingNLS

noncomputable def spectralTurningCoefficient
    (h b eta omega gamma r₀ d xi : ℝ) : ℂ :=
  (d^2 : ℝ)*(homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)+
    Complex.I*(gamma : ℂ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningState
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact Cauchy-state rescaling at a turning point. The value and derivative
factors preserve the complex flux. -/

namespace DefocusingNLS

noncomputable def spectralTurningState (r₀ d s : ℝ) (q : ℝ → ℂ × ℂ) (xi : ℝ) : ℂ × ℂ :=
  ((q (r₀+d*xi)).1/(s : ℂ),(s : ℂ)*(q (r₀+d*xi)).2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningAiryState
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Reflected turning-point coordinates put the forbidden side on the
positive Airy half-line. Reflection reverses the conserved flux. -/

namespace DefocusingNLS

noncomputable def spectralTurningAiryState (r₀ d s : ℝ)
    (q : ℝ → ℂ × ℂ) : ℝ → ℂ × ℂ :=
  spectralScalarReflect 0 0 (spectralTurningState r₀ d s q)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRegularizedWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A continuous positive frequency weight agrees with the WKB weight away
from the turn and remains nondegenerate on the scaled central interval. -/

open Set
namespace DefocusingNLS

noncomputable def spectralTurningRegularizedWeight (h b eta omega gamma d r : ℝ) : ℝ :=
  max (Real.sqrt d)⁻¹ (Real.sqrt (Real.sqrt
    ‖(homogeneousSpectralLocalizationFrequency h b eta omega r : ℂ)+Complex.I*(gamma : ℂ)‖))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnSlopeLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The no-turn channel has the precise outgoing slope in the paper's real
frequency normalization, for every normalized terminal solution. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def spectralNoTurnRealError (C R omega E : ℝ) : ℝ :=
  2*(5*spectralNoTurnBranchError C R omega E/Real.exp (-256)+
    (2/R+4*C/R^3)/(4*Real.sqrt (omega/2)))+16/omega

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual no-turn Green system and its outgoing slope are selected
together. The normalized slope error tends to zero. -/

open Set Filter Topology
namespace DefocusingNLS

def SpectralNoTurnComparison {R E K : ℝ} (S : SpectralScalarBoundarySystem R E K)
    (J eps b eta omega gamma : ℝ) : Prop :=
  S.k = (fun r => Real.sqrt ‖spectralLiouvilleMomentum 1 (-1) b eta omega gamma r‖) ∧
  S.V = (fun r => (homogeneousSpectralLocalizationFrequency (-1) b eta omega r : ℂ)+
    Complex.I*(gamma : ℂ)) ∧
  S.beta = -Complex.I*(Real.sqrt
    (homogeneousSpectralLocalizationFrequency (-1) b eta omega E) : ℂ) ∧
  (∀ z : ℂ, ∀ r ∈ Icc R E, spectralShellNorm (S.k r) (S.extension z r) ≤ J*S.k R*‖z‖) ∧
  ‖((S.U R).2/(S.U R).1)/(Real.sqrt
    (homogeneousSpectralLocalizationFrequency (-1) b eta omega R) : ℂ)+Complex.I‖ ≤ eps

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOscillatoryEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact oscillator energy for the forced no-turn channel. -/

namespace DefocusingNLS

noncomputable def spectralOscillatoryEnergy (F : ℝ) (q : ℂ × ℂ) : ℝ :=
  Complex.normSq q.2+F*Complex.normSq q.1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalFluxIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact flux identity extends across the regular origin. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

noncomputable def spectralPhysicalFlux (f g : ℝ → ℂ) (r : ℝ) : ℝ :=
  r^11*((star (f r)*deriv f r).im+(star (g r)*deriv g r).im)+
    r^12/4*(‖f r‖^2-‖g r‖^2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialGaugeEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-ball physical normalization controls the full weighted gauge energy,
including the angular term and the regular origin. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralRadialEnergyDensity (eta : ℝ) (f g : ℝ → ℂ) (r : ℝ) : ℝ :=
  r^11*(spectralCoordinateEnergy (f r,g r)+spectralCoordinateEnergy (deriv f r,deriv g r))+
    eta*r^9*spectralCoordinateEnergy (f r,g r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteLeadingSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized angular and imaginary spectral parameters give the
actual two small leading coefficients on the remote half-line. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def spectralRemoteLeadingCoefficient (omega eta : ℕ → ℝ) (n : ℕ) (t : ℝ)
    (i : Fin 2) : ℝ :=
  (if i = 0 then 1 else -1)*omega n*Real.exp (-2*t)+eta n*Real.exp (-4*t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePhysicalOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Separation of the actual Euler eigenpair system into its leading and bounded parts. -/

namespace DefocusingNLS

noncomputable def spectralRemotePositionPlus : SpectralRemoteSpace →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ))
noncomputable def spectralRemotePositionMinus : SpectralRemoteSpace →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ))
noncomputable def spectralRemoteVelocityPlus : SpectralRemoteSpace →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ))
noncomputable def spectralRemoteVelocityMinus : SpectralRemoteSpace →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ))

noncomputable def spectralRemoteBoundedOperator (dp dm cp cm : ℂ) : SpectralRemoteOperator :=
  ((0 : SpectralRemoteSpace →L[ℂ] ℂ).prod
    ((-12 : ℂ) • spectralRemoteVelocityPlus + dp • spectralRemotePositionPlus +
      cp • spectralRemotePositionMinus)).prod
  ((0 : SpectralRemoteSpace →L[ℂ] ℂ).prod
    ((-12 : ℂ) • spectralRemoteVelocityMinus + dm • spectralRemotePositionMinus +
      cm • spectralRemotePositionPlus))

noncomputable def spectralRemotePhysicalBounded (a b sigma : ℝ) (D C : ℂ) : SpectralRemoteOperator :=
  spectralRemoteBoundedOperator (-(b : ℂ)-Complex.I*((a : ℂ)+(sigma : ℂ))+D)
    (-(b : ℂ)+Complex.I*((a : ℂ)+(sigma : ℂ))+star D) C (star C)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteBoundedSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform symbols for the physical bounded part and the transformed remainder. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def spectralRemoteInitialRemainder
    (c : ℕ → ℝ → Fin 2 → ℝ) (B : ℕ → ℝ → SpectralRemoteOperator)
    (n : ℕ) (t : ℝ) : SpectralRemoteOperator :=
  Ring.inverse (spectralRemoteInitialFrame (c n t)) *
    (B n t*spectralRemoteInitialFrame (c n t) -
      deriv (fun s => spectralRemoteInitialFrame (c n s)) t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteEndpoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Small incoming coordinates give the paper's physical remote endpoint condition. -/

namespace DefocusingNLS

noncomputable def spectralRemoteEndpointCoefficient (omega eta E : ℝ) : Fin 2 → ℝ :=
  ![omega/E^2+eta/E^4,-omega/E^2+eta/E^4]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Four-coordinate energy estimates for the remote evolution; the imaginary leading part cancels. -/

namespace DefocusingNLS

noncomputable def spectralRemoteEnergy (z : SpectralRemoteSpace) : ℝ :=
  homogeneousPairEnergy z.1+homogeneousPairEnergy z.2
noncomputable def spectralRemoteReal (z e : SpectralRemoteSpace) : ℝ :=
  homogeneousPairReal z.1 e.1+homogeneousPairReal z.2 e.2

noncomputable def spectralRemoteSkew (omega : SpectralRemoteIndex → ℝ)
    (z : SpectralRemoteSpace) : SpectralRemoteSpace :=
  ((Complex.I*(omega (0,0) : ℂ)*z.1.1,Complex.I*(omega (0,1) : ℂ)*z.1.2),
   (Complex.I*(omega (1,0) : ℂ)*z.2.1,Complex.I*(omega (1,1) : ℂ)*z.2.2))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteExteriorField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform fixed-order derivatives of the true exterior ODE field on a
subunit position ball with bounded velocity. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

noncomputable def spectralRemoteExteriorSkew : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (0 : (ℂ × ℂ) →L[ℝ] ℂ).prod
    ((-Complex.I/2) • ContinuousLinearMap.snd ℝ ℂ ℂ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteIncomingRow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Each incoming coordinate of the reduced block system is a scalar equation. -/

namespace DefocusingNLS

noncomputable def spectralRemoteCoordinate (i : SpectralRemoteIndex) : SpectralRemoteSpace →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp spectralRemoteBasis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteLeadingSkew
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual remote leading root matrix is skew in all four coordinates. -/

namespace DefocusingNLS

noncomputable def spectralRemoteLeadingFrequency (c : Fin 2 → ℝ) (t : ℝ)
    (i : SpectralRemoteIndex) : ℝ :=
  (Real.exp t)^2*(if i.1 = 0 then 1 else -1)*
    (-1/4+(if i.2 = 0 then 1 else -1)*Real.sqrt (1/16-c i.1))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteIntegratingFactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar integrating factor for an incoming coordinate. Only the real
part of the coefficient enters its norm, so the large imaginary root costs
no power in this estimate. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralRemoteIntegratingFactor (T : ℝ) (b : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(∫ u in T..t, b u))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteIncomingEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The terminal integral applied to the actual four-coordinate root system. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def spectralRemoteScalarCoefficient (c : ℝ → Fin 2 → ℝ)
    (A : ℝ → SpectralRemoteOperator) (i : SpectralRemoteIndex) (t : ℝ) : ℂ :=
  (Real.exp t : ℂ)^2*spectralRemoteDiagonalRoot (c t) i+spectralRemoteOperatorMatrix (A t) i i

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteNonlinearSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform symbols for both circular components of the odd-power derivative
on a strictly subunit profile family. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

noncomputable def spectralRemoteDiagonalPart : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (1/2 : ℂ) • ((ContinuousLinearMap.apply ℝ ℂ 1) -
    Complex.I • (ContinuousLinearMap.apply ℝ ℂ Complex.I))

noncomputable def spectralRemoteCrossPart : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (1/2 : ℂ) • ((ContinuousLinearMap.apply ℝ ℂ 1) +
    Complex.I • (ContinuousLinearMap.apply ℝ ℂ Complex.I))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePhysicalReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite reduction applied to solutions of the physical four-coordinate system. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def spectralRemotePhysicalReducedSolution
    (c : ℕ → ℝ → Fin 2 → ℝ) (B : ℕ → ℝ → SpectralRemoteOperator)
    (Y : ℕ → ℝ → SpectralRemoteSpace) (m n : ℕ) (t : ℝ) : SpectralRemoteSpace :=
  let Lambda := fun n t => spectralRemoteLeadingOperator (c n t) t
  let K := fun n t => spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c n t))
  let B' := spectralRemoteInitialRemainder c B
  let T := spectralRemoteReductionFrame Lambda B' spectralRemoteBlockOperator K m
  Ring.inverse (T n t) (Ring.inverse (spectralRemoteInitialFrame (c n t)) (Y n t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralThreeRegionBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Join estimates from the forbidden, central, and oscillatory regions
without comparing the actions of distinct scalar channels. -/

open Set
namespace DefocusingNLS

noncomputable def spectralTruncatedAction (a : ℝ) (H : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ a then H r else 0

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningErrorLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outer residual vanishes in the order of choices used at the turn:
first the fixed cutoff grows, then the physical turning radius escapes. -/

open Filter Topology
namespace DefocusingNLS

noncomputable def spectralTurningCutoffError (M : ℝ) : ℝ :=
  5/(3*(Real.sqrt (M/8))^3)

noncomputable def spectralTurningOuterError (M r₀ d : ℝ) : ℝ :=
  spectralTurningCutoffError M + 3*d/(r₀*Real.sqrt (M/8)) + 8/r₀^2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningNegativeErrorLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Limit of the explicit forbidden-side residual bound, with the inner
radius fixed and the Airy cutoff chosen before the escaping sequence. -/

open Filter Topology
namespace DefocusingNLS

noncomputable def spectralTurningNegativeError (M R r₀ d : ℝ) : ℝ :=
  spectralTurningCutoffError M+3*d/(r₀*Real.sqrt (M/8))+64/(r₀*R)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningFluxCoarse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform constants for the outgoing flux estimate when the spectral
imaginary part stays in the prescribed strip. -/

namespace DefocusingNLS

noncomputable def spectralTurningFluxBase : ℝ := (Real.exp (-(8*288 : ℝ)))^2/6
noncomputable def spectralTurningFluxErrorConstant : ℝ :=
  let C : ℝ := (5/2)*Real.exp (8*288)
  6*(C^2)^2*Real.exp (C^2)
noncomputable def spectralTurningFluxRemoteConstant : ℝ :=
  ((5/2 : ℝ)*Real.exp (8*288))^2*264
noncomputable def spectralTurningFluxNormConstant : ℝ := 10*Real.exp (8*288)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The comparison data needed by the actual two-channel argument. -/

open Set Filter Topology
namespace DefocusingNLS

def SpectralTurningComparison {R E K : ℝ} (S : SpectralScalarBoundarySystem R E K)
    (J h b eta omega gamma d : ℝ) : Prop :=
  S.k = spectralTurningRegularizedWeight h b eta omega gamma d ∧
  S.V = (fun r => (homogeneousSpectralLocalizationFrequency h b eta omega r : ℂ)+
    Complex.I*(gamma : ℂ)) ∧
  S.beta = (h : ℂ)*Complex.I*(Real.sqrt
    (homogeneousSpectralLocalizationFrequency h b eta omega E) : ℂ) ∧
  (∀ z : ℂ, ∀ r ∈ Icc R E, spectralShellNorm (S.k r) (S.extension z r) ≤ J*S.k R*‖z‖) ∧
  ((S.U R).2/(S.U R).1).re ≤ -(1/24 : ℝ)*(S.k R)^2 ∧
  S.U E = spectralOscillatoryData h (Real.sqrt (Real.sqrt
    (homogeneousSpectralLocalizationFrequency h b eta omega E)))

def SpectralTurningFamilyData (ell : ℕ → ℕ) (h : ℝ)
    (b omega gamma r₀ d E : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
    |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
    (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
    homogeneousSpectralLocalizationFrequency h (b n)
      ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
    spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1

end DefocusingNLS

end OAI
end


