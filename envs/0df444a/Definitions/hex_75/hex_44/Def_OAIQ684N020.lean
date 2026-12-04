-- Prove2me | Definitions.hex_75.hex_44.Def_OAIQ684N020
-- name    : OAIQ684N020
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:32:29.077018+00:00
-- url     : https://prove2.me/theorems/754444e3-190e-58ec-b3c6-69771d847a4d
-- title:
--   Definitions bundle OAIQ684N020 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 423 declarations of OpenAI's Lean: 199 definitions, 8 inductive types or structures and 216 theorems. The definitions and types are `OAI.Computability.NearSquareRoot.DigitPacking.boxed`, `OAI.Computability.NearSquareRoot.DigitPacking.boxedArray`, `OAI.Computability.NearSquareRoot.DigitPacking.encodedBoxed`, `OAI.Computability.NearSquareRoot.DigitPacking.inputBox`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTDispatch.IDQuery`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTDispatch.activeIDs`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTDispatch.batchN`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTDispatch.bits`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTDispatch.directory`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTDispatch.issue`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTDispatch.low`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTDispatch.row`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTDispatch.selected`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTDispatch.widths`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.action`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.view`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.array`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.data`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.file`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.result`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Half.batch`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Half.tables`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Joint.Job`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Joint.N`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Joint.site`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Site.modelList`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Site.rankPack`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Site.scattered`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.destination`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.outcome`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.pack`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.packFilm`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.packedSlot`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.packing`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.seed`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.unpackFilm`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.Input`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.addressCut`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.inputCut`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.operandWidth` and 167 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `NearSquareRoot_FixedCandidateArenaRelease`, `NearSquareRoot_FixedCandidateArrays`, `NearSquareRoot_FixedCandidateCRTBatchEffective`, `NearSquareRoot_FixedCandidateCRTBatchKernel`, `NearSquareRoot_FixedCandidateCRTCloth`, `NearSquareRoot_FixedCandidateCRTDirectory`, `NearSquareRoot_FixedCandidateCRTDispatch`, `NearSquareRoot_FixedCandidateCRTDispatchCases`, `NearSquareRoot_FixedCandidateCRTHalfStageModel`, `NearSquareRoot_FixedCandidateCRTJoint`, `NearSquareRoot_FixedCandidateCRTKernelCases`, `NearSquareRoot_FixedCandidateCRTRouting`, `NearSquareRoot_FixedCandidateCRTStages`, `NearSquareRoot_FixedCandidateCRTSweep`, `NearSquareRoot_FixedCandidateFrame`, `NearSquareRoot_FixedCandidateInterface`, `NearSquareRoot_FixedCandidateJointParameters`, `NearSquareRoot_FixedCandidateProduct`, `NearSquareRoot_FixedLayerDispatch`, `NearSquareRoot_FixedLayerEffectiveWalsh`, `NearSquareRoot_FixedLayerPermutationRunData`, `NearSquareRoot_FixedLayerPermutationRunDataEffective`, `NearSquareRoot_FixedLayerPermutationRunPoint`, `NearSquareRoot_FixedLayerPlan`, `NearSquareRoot_FixedLayerSweep`, `NearSquareRoot_FixedLayerWalshCompiler`, `NearSquareRoot_FixedLayerWalshPackedProfile`, `NearSquareRoot_InterchangeAtlasVerifier`, `NearSquareRoot_InterchangeCompiledAtlas`, `NearSquareRoot_InterchangeConfiguredBatch`, `NearSquareRoot_InterchangeContractedFrame`, `NearSquareRoot_InterchangeFlatAtlas`, `NearSquareRoot_InterchangeFlatAtlasCodec`, `NearSquareRoot_InterchangeFlatAtlasPacking`, `NearSquareRoot_InterchangeFlatAtlasTransfer`, `NearSquareRoot_InterchangeOpcode`, `NearSquareRoot_InterchangeROMBinaryHaloAuto`, `NearSquareRoot_InterchangeROMBinaryParts`, `NearSquareRoot_InterchangeROMBinaryRequest`, `NearSquareRoot_InterchangeROMFamily`, `NearSquareRoot_InterchangeRationalVerifier`, `NearSquareRoot_InterchangeRomEquality`, `NearSquareRoot_InterchangeStageConjugate`, `NearSquareRoot_InterchangeStageLift`, `NearSquareRoot_InterchangeStageLocalWord`, `NearSquareRoot_InterchangeStagePhysical`, `NearSquareRoot_InterchangeStagePhysicalCost`, `NearSquareRoot_InterchangeStagePrepare`, `NearSquareRoot_InterchangeStageReserveWord`, `NearSquareRoot_InterchangeStageWords`, `NearSquareRoot_InterchangeSupport`, `NearSquareRoot_InterchangeSupportCompile`, `NearSquareRoot_InterchangeSupportedToken`, `NearSquareRoot_InterchangeTemplateCost`, `NearSquareRoot_InterchangeTemplateExists`, `NearSquareRoot_InterchangeTemplateGeometry`, `NearSquareRoot_InterchangeTemplateMasks`, `NearSquareRoot_InterchangeTemplateSelect`, `NearSquareRoot_KernelBinaryTemplate`, `NearSquareRoot_KernelComputableTemplateSearch`, `NearSquareRoot_KernelFrequencyStage`, `NearSquareRoot_KernelPassGeometry`, `NearSquareRoot_KernelUniformBinaryTemplate`, `NearSquareRoot_PhysicalWalshCompileDispatchPlans`, `NearSquareRoot_PhysicalWalshCompileSelected`, `NearSquareRoot_PhysicalWalshCompileXorPacket`, `NearSquareRoot_PhysicalWalshElementaryStages`, `NearSquareRoot_PhysicalWalshGatherAccuracy`, `NearSquareRoot_PhysicalWalshGatherMask`, `NearSquareRoot_PhysicalWalshGatherProgram`, `NearSquareRoot_PhysicalWalshGrouped`, `NearSquareRoot_PhysicalWalshNodeMachine`, `NearSquareRoot_PhysicalWalshNodeRouteIO`, `NearSquareRoot_PhysicalWalshOdd`, `NearSquareRoot_PhysicalWalshOddCoordinates`, `NearSquareRoot_PhysicalWalshPositionCloth`, `NearSquareRoot_PhysicalWalshPositionPass`, `NearSquareRoot_PhysicalWalshSelectedPass`, `NearSquareRoot_PrecisionCarry`, `NearSquareRoot_PrecisionDigitBox`, `NearSquareRoot_PrecisionDigitEncoding`, `NearSquareRoot_PrecisionDigitInput`, `NearSquareRoot_PrecisionGridCarry`, `NearSquareRoot_PrecisionGridPass`, `NearSquareRoot_PrecisionGroupedAccuracy`, `NearSquareRoot_PrecisionMaskedCarry`, `NearSquareRoot_ProductMatrixLayers`, `NearSquareRoot_ProductPhysicalStream`, `NearSquareRoot_SelectedKernelProfiles`, `NearSquareRoot_SynchronizedAxisSemantics`, `NearSquareRoot_SynchronizedBoxDecode`, `NearSquareRoot_SynchronizedBoxRow`, `NearSquareRoot_SynchronizedControlledWalsh`, `NearSquareRoot_SynchronizedFixedScheduleSemantics`, `NearSquareRoot_SynchronizedFixedSemantics`, `NearSquareRoot_SynchronizedLowerSemantics`, `NearSquareRoot_SynchronizedPermutationSweepBeads`, `NearSquareRoot_SynchronizedPermutationSweepBranch`, `NearSquareRoot_SynchronizedPermutationSweepDispatch`, `NearSquareRoot_SynchronizedPermutationSweepEmit`, `NearSquareRoot_SynchronizedRadixAddress`, `NearSquareRoot_SynchronizedRadixLayers`, `NearSquareRoot_SynchronizedSlotTable`.
--
--   **Imports.** It imports the published bundles `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N011`, `OAIQ684N012`, `OAIQ684N013`, `OAIQ684N014` and `OAIQ684N016` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N023`, `OAIQ684N024`, `OAIQ684N030`, `OAIQ684N031`, `OAIQ684N033` and `OAIQ684N036`; the statements `OAI_Computability_NearSquareRoot_FixedCandidate_spectral_admissible`, `OAI.Computability.NearSquareRoot.FixedCandidate.spectral_admissible_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_selectedFactor`, `OAI.Computability.NearSquareRoot.FixedLayer.selectedFactor_q684`, `OAI_Computability_NearSquareRoot_InterchangeROMFamily_exists_native_family`, `OAI.Computability.NearSquareRoot.InterchangeROMFamily.exists_native_family_q684`, `OAI_Computability_NearSquareRoot_PhysicalWalshEffectiveRoutes_profilesFromRectangle` and `OAI.Computability.NearSquareRoot.PhysicalWalshEffectiveRoutes.profilesFromRectangle_q684`; the proofs of `OAI_Computability_NearSquareRoot_FixedLayer_selectedFactor` and `OAI.Computability.NearSquareRoot.FixedLayer.selectedFactor_q684`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory at commit 3344da5

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_80.hex_b5.Def_OAIQ684N011
import Definitions.hex_42.hex_36.Def_OAIQ684N012
import Definitions.hex_80.hex_25.Def_OAIQ684N013
import Definitions.hex_ed.hex_c2.Def_OAIQ684N014
import Definitions.hex_20.hex_8c.Def_OAIQ684N016

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitInput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parsing the binary operands

One fixed stack program measures a most-significant-first operand, computes the
radix and slot count from its length, reverses it, pads its top digit with
zeros, and cuts it into the `h` little-endian digits. The shape header is
manufactured inside the time bound. The ordered digit stream is the input of
the subsequent placement into valid box addresses.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open IntegerMultiplication.Carry IntegerMultiplication.Brief

/-- Convert a polynomial-time binary integer derived from the measured
header into tally form, in the linear budget whenever its value fits it. -/
theorem unary_of_figure {I : Type} {n f : I → ℕ} (hf : Figure (city n) f)
    (B : ℕ) (hf' : ∀ i, f i ≤ B*(n i+1)) :
    Carries (measure n) ((journals n).header) (fun i => send (tally (f i))) := by
  obtain ⟨words,hwords,hval⟩ := hf
  have wordTask := IntegerMultiplication.Strip.Regime.Small.cooked (wealthy n) hwords
  have binary := wordTask.times (here n) 8 (fun i => by
    have u := Param.load_below (n i)
    have v := Param.amount_l (n i)
    change ((Param.load (n i) : ℕ) : ℝ) ≤ (8 : ℝ)*((n i : ℝ)+1)
    exact_mod_cast (by omega : Param.load (n i) ≤ 8*(n i+1)))
  obtain ⟨K,hK⟩ := binary.out
  have convert := rice.on words
  simp only [hval] at convert
  apply binary.sequence
  refine ⟨here n,_,convert,K+B+1,fun i => ?_⟩
  have hw := hK i
  change (size (words i) : ℝ) ≤ (K : ℝ) * measure n i at hw
  have hv : (f i : ℝ) ≤ (B : ℝ) * measure n i := by exact_mod_cast hf' i
  push_cast
  nlinarith only [hw,hv,here n i]

/-- The address width is calculated from the input length by the same
polynomial-time header arithmetic used to calculate the number of digits. -/
theorem header_addressBits {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i) :
    Carries (measure n) ((journals n).header) (fun i => send (tally (addressBits (n i)))) := by
  have hb : Figure (city n) (width ∘ n) := Figure.of_spoken (guide_city n).amount_.short_log
  have hh : Figure (city n) (count ∘ n) :=
    ((((guide_city n).amount_.added hb).subtracted (.natural 1)).quotients hb)
  have hk : Figure (city n) (addressBits ∘ n) :=
    Figure.of_spoken (((Figure.natural 4).multiplied hh).short_log)
  apply unary_of_figure hk 2
  intro i
  have := addressBits_le (hn i)
  have := width_le (n i)
  change addressBits (n i) ≤ _
  omega

end DigitPacking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitBox
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Placement of two MSF operands into the padded coprime box -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open IntegerMultiplication.Brief

/-- Filled positions are in increasing mixed-radix rank. Empty bit strings
represent digit zero at invalid positions. -/
noncomputable def boxed (x : Word) : List Word :=
  let mask := BoxMaskProgram.mask (addressBits x.length)
  BoxMaskedRecords.expand [] (mask, List.ofFn (Lea.crop (width x.length) (mask.count true) x.reverse))

end DigitPacking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitEncoding
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interpretation of the input records after the balanced CRT permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

open IntegerMultiplication IntegerMultiplication.Bits IntegerMultiplication.Code
open BoxFin SynchronizedPadding FixedPoint

noncomputable section

noncomputable abbrev inputBox (x : Word) := CoprimeBox.box (addressBits x.length)

/-- The actual initialized real/imaginary record packet at every tape slot. -/
noncomputable def encodedBoxed (x : Word) : List Dusk.Pair :=
  let k := addressBits x.length
  (boxed x).map fun w => encodeDigit (w, tally (fractionBits k), tally (componentBits k+1))

variable (x : Word) (hb : ValidShape x.length)
variable [∀ i, NeZero (modulus (inputBox x) i)]

/-- The array passed to the record router, in digit order. -/
noncomputable def boxedArray : Fin (2^addressBits x.length) → Record (addressBits x.length) :=
  digitRecord (addressBits x.length) ∘ BoxFin.scatter hb 0
    (Bits.value ∘ Lea.crop (width x.length) (∏ i, modulus (inputBox x) i) x.reverse)

end
end DigitPacking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Data packets and resource accounting for a fixed multiplication candidate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Bits DigitPacking FixedPoint Space

noncomputable def records {n : ℕ} (r : Array n) : List Dusk.Pair := List.ofFn (Dusk.mark ∘ r)

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCarry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From recovered coefficients to the fixed-width binary product

In radix `2^b`, the carry pass needs just three layers of the P192
`harvest` algorithm when each recovered coefficient fits into `3*b`
bits. The same three-layer program handles every operand and radix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication Code Bits Finset

/-- The digits obtained by chopping a most-significant-first operand after reversal and padding. -/
noncomputable def unpackDigits (b m : ℕ) (x : Word) : Fin m → ℕ :=
  value ∘ Lea.crop b m x.reverse

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridCarry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing a recovered coefficient stream to the carry program

The shared natural input length, radix and fractional precision are given as
unary rulers. The scan recovers and resizes each coefficient to three radix
blocks before the carry pass. Its two carried parameters are preserved.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- The words passed to the carry program, each in exactly three radix blocks. -/
noncomputable def coefficientWords {m w : ℕ} (b p : ℕ) (x : Fin m → Dusk.Grain w) (j : Fin m) : Word :=
  readCoefficientWord (Dusk.mark (x j), tally p, tally (3*b))

@[simp] theorem coefficientWords_length {m w : ℕ} (b p : ℕ) (x : Fin m → Dusk.Grain w)
    (j : Fin m) : (coefficientWords b p x j).length = 3*b := sized_length _ _

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMaskedCarry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-tape output from the padded inverse-CRT grid

For each valid generated box, a common program rebuilds the mask, discards the
padding cells, rounds the valid coefficients, propagates carries, and emits the
complete plain bit string. The incoming grid is in the order returned by the
inverse CRT permutation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
noncomputable section

/-- Payload order on the array after the inverse CRT address permutation.
The argument is given in the original residue order. -/
noncomputable def afterInverseCRT {k : ℕ} {A : Type} (hv : ValidDirectory k) (v : Fin (2^k) → A) :
    Fin (2^k) → A :=
  letI := BoxFin.modulus_neZero hv
  letI : NeZero (directoryVolume k) :=
    ⟨Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne (BoxFin.modulus _ i)⟩
  v ∘ BoxFin.crtSlotPerm hv

open DigitPacking

end
end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductMatrixLayers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological execution of a fixed-point transform

A factorization lists its leftmost factor first. Matrix-vector execution applies
its factors from right to left. For the adjoint transform the order reverses and
each individual matrix is replaced by its conjugate transpose.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open IntegerMultiplication FixedPoint
noncomputable section
variable {ι : Type} [Fintype ι]

namespace Layers

open ProductMatrixLayers SynchronizedPadding Matrix WithLp

variable {k : ℕ} [DecidableEq ι]

/-- The fixed-point instruction at each tick implements the corresponding matrix in
the factorization, in the physical application order (rightmost first). -/
noncomputable def fromMatrices (ms : List (Square ι)) (h : UnitaryFactors ms)
    (apply : ℕ → (ι → Record k) → (ι → Record k)) : Layers ι k :=
  ⟨ms.length, ProductMatrixLayers.ideal ms h, apply⟩

end Layers
end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRadixLayers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Fourier.off_zero _root_.OAI.Computability.IntegerMultiplication.Fourier.win_bound _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.twiceR _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.length_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.localV_rankBits _root_.OAI.Computability.NearSquareRoot.ShortFourier.swapHalf_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The normalized power-of-two Fourier axis as a word of synchronized primitive layers. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open IntegerMultiplication IntegerMultiplication.Axon Matrix SynchronizedPair

noncomputable section

/-- Bit-reversal permutation in the integer address order. -/
noncomputable def radixReverseMatrix (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  (reversalPerm k).toPEquiv.toMatrix

/-- Bit reversal followed in matrix product order by the explicit radix gates
gives the normalized transform. -/
theorem radix_program_eq (k : ℕ) :
    radixReverseMatrix k * ((Radix.word (layers k)).map (radixGateMatrix k)).prod =
      normalizedFourier (2 ^ k) := by
  let w := Radix.word (layers k)
  let e := reindexRingEquiv ℂ (localE k)
  have hmap : w.map (radixGateMatrix k) = (w.map (Radix.eval 1)).map e := by
    simp [List.map_map, Function.comp_def, radixGateMatrix, e]
  change radixReverseMatrix k * (w.map (radixGateMatrix k)).prod = _
  rw [hmap, ← map_list_prod]
  ext i j
  rw [radixReverseMatrix, PEquiv.toMatrix_mul_apply]
  change (w.map (Radix.eval 1)).prod ((localE k).symm (reversalPerm k i)) ((localE k).symm j) = _
  rw [show (localE k).symm (reversalPerm k i) = refl_ ((localE k).symm i) by
    simp [reversalPerm, bitReversal]; rfl]
  rw [Radix.matrix_entry, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductPhysicalStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical record arrays before and after the rounded transforms -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open IntegerMultiplication DigitPacking FixedPoint ResidueFourier

noncomputable section
variable {n L : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid (addressBits n) L box)
  [∀ i, NeZero (BoxFin.modulus box i)] [NeZero (∏ i, BoxFin.modulus box i)]

/-- The dense input packet immediately before the forward CRT permutation. -/
noncomputable def physicalInput (x : Bits.Word) : Fin (2^addressBits n) → Record (addressBits n) :=
  digitRecord (addressBits n) ∘ BoxFin.scatter hb 0
    (unpackDigits (width n) (∏ i, BoxFin.modulus box i) x)

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArrays
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered stream semantics of a fixed-exponent multiplication command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Bits DigitPacking FixedPoint ResidueFourier
open ProductRecovery

noncomputable section
set_option maxHeartbeats 1400000

variable {n : ℕ} (h : Directory n)

noncomputable def input (x : Word) : Array n :=
  letI := BoxFin.modulus_neZero h
  ProductRecovery.physicalInput h x

noncomputable def route (v : Array n) : Array n :=
  letI := BoxFin.modulus_neZero h
  letI : NeZero (directoryVolume (addressBits n)) :=
    ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
  v ∘ (BoxFin.crtSlotPerm h).symm

noncomputable def pointwise (x y : Array n) : Array n := fun j => FixedPoint.multiply (addressBits n) (x j) (y j)

noncomputable def rescale (n : ℕ) (u : Array n) : Array n :=
  let k := addressBits n
  fun j => FixedPoint.multiply k (sqrtRecord (fractionBits k) (componentBits k) (directoryVolume k)) (u j)

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateProduct
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical pointwise product between the two transform calls -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code FixedPoint DigitPacking Space

noncomputable def productClock (n : ℕ) := (capacity n+1)*GridTask.recordCost (addressBits n)

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateInterface
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stream and resource interfaces of the fixed-exponent transforms -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code DigitPacking FixedPoint Space

noncomputable def Clocks.total (c : Clocks) (n : ℕ) :=
  n + productClock n + c.route n + c.forward n + c.inverse n

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArenaRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective protected-search candidates, including slow parameter guesses -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Space CommonRegisters GeneratorSyntax EffectiveBoundedTask Filter

variable {P : Type} [Primcodable P]

noncomputable def clockAt (c : Clocks) (A : ℕ → ℕ) (n : ℕ) := n + (c.total n + A n)

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAxisSemantics
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.reverseLeft_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.routeAt_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Semantics of the encoded short-axis instructions

Decoding each record emitted by `AxisWord.restored` gives the calibrated chirp
dilation, reflections, and phase diagonals on the actual doubled address space.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Axon
open Matrix SynchronizedRestoration
open scoped Matrix
noncomputable section

variable {a k : ℕ} [NeZero a]

/-- Exact matrix for the forward orientation of each encoded operation. -/
noncomputable def decode (har : a ≤ 2^k) (tag arg : ℕ) : Matrix (Ambient k) (Ambient k) ℂ :=
  let E := activeFiber har
  match tag with
  | 0 => firstHalf (radixReverseMatrix k)
  | 1 => if h : arg < k then firstHalf (radixGateMatrix k (.twiddle ⟨arg,h⟩)) else 1
  | 2 => if h : arg < k then firstHalf (radixGateMatrix k (.butterfly ⟨arg,h⟩)) else 1
  | 3 => dilation (calibratedMultiplier a (2^k))
  | 4 => extend E (bluesteinDiagonal a)
  | 5 => (2 : ℝ) • (E * Eᴴ) - 1
  | 6 => 1 - (2 : ℝ) • (E * Eᴴ)
  | 7 => extend E (diagonal fun i : Fin a => chirp a i.val)
  | 8 => extend E (diagonal (chirpSpectrum a))
  | 9 => extend E (diagonal fun i : Fin a => chirp a (-(i.val : ℤ)))
  | _ => 1

noncomputable def evalInst (har : a ≤ 2^k) (op : Inst) : Matrix (Ambient k) (Ambient k) ℂ :=
  let u := decode har op.1.length op.2.1.length
  if op.2.2 then uᴴ else u

noncomputable def evalWord (har : a ≤ 2^k) (w : List Inst) := (w.map (evalInst har)).prod

theorem eval_inst (har : a ≤ 2^k) (tag : ℕ) (arg : Tally) :
    evalInst har (inst tag arg) = decode har tag arg.length := by simp [inst, evalInst]

theorem eval_flip (har : a ≤ 2^k) (x : Inst) : evalInst har (flip x) = (evalInst har x)ᴴ := by
  rcases x with ⟨t,s,b⟩
  cases b <;> simp [flip, evalInst]

theorem eval_append (har : a ≤ 2^k) (w v : List Inst) :
    evalWord har (w ++ v) = evalWord har w * evalWord har v := by simp [evalWord]

theorem eval_single (har : a ≤ 2^k) (x : Inst) : evalWord har [x] = evalInst har x := by simp [evalWord]

theorem eval_adj (har : a ≤ 2^k) (w : List Inst) : evalWord har (adj w) = (evalWord har w)ᴴ := by
  induction w with
  | nil => simp [evalWord, adj]
  | cons x w ih =>
    rw [show adj (x::w) = adj w ++ [flip x] by simp [adj], eval_append, ih, eval_single, eval_flip]
    simp [evalWord]

theorem eval_repeat (har : a ≤ 2^k) (w : List Inst) (n : ℕ) :
    evalWord har (List.replicate n w).flatten = (evalWord har w)^n := by
  induction n with
  | zero => simp [evalWord]
  | succ n ih => simp only [List.replicate_succ, List.flatten_cons, eval_append, ih, pow_succ']

theorem eval_radix_suffix (har : a ≤ 2^k) (is : List (Fin k)) :
    ((is.reverse.flatMap (fun i => [inst 1 (tally i.val), inst 2 (tally i.val)])).map (evalInst har)) =
      ((Radix.word is).map (fun g => firstHalf (radixGateMatrix k g))) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp [Radix.word, List.flatMap_append, ih, eval_inst, decode, i.isLt]

theorem eval_radix (har : a ≤ 2^k) :
    evalWord har (radix (tally k)) = firstHalf (normalizedFourier (2^k)) := by
  have hline : Iter.lineup (tally k) = (layers k).map (fun i => tally i.val) := by
    simp [layers, List.map_ofFn]
  rw [evalWord, radix, hline, List.map_cons, List.prod_cons]
  simp only [eval_inst, decode, ← List.map_reverse, List.flatMap_map]
  rw [eval_radix_suffix]
  have hm := List.map_map (l := Radix.word (layers k)) (f := radixGateMatrix k) (g := firstHalf)
  simp only [Function.comp_def] at hm
  rw [← hm, firstHalf_prod, ← firstHalf_mul, radix_program_eq]

theorem eval_dilation (har : a ≤ 2^k) :
    evalWord har (dilate (tally k)) = shortDilation har := by
  simp only [dilate, eval_append, eval_single, eval_adj, eval_radix, eval_inst, decode]
  simp only [shortDilation, chirpDilation, dilatedConvolution, activeFiber, Matrix.mul_assoc]

theorem eval_reflections (har : a ≤ 2^k) :
    let E := activeFiber har
    let V := shortDilation har
    evalWord har (reflections (tally k)) =
      ((2 : ℝ) • (V * (E * Eᴴ) * Vᴴ) - 1) * (1 - (2 : ℝ) • (E * Eᴴ)) := by
  have hV := mul_eq_one_comm.mp (shortDilation_isometry (NeZero.pos a) har)
  dsimp only
  simp only [reflections, eval_append, eval_single, eval_adj, eval_dilation, eval_inst, decode,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hV]

theorem eval_amplify (har : a ≤ 2^k) :
    evalWord har (amplify (tally k)) = amplifiedCircuit (activeFiber har) (shortDilation har) 64 := by
  rw [amplify, eval_append, eval_repeat, eval_reflections, eval_dilation]
  rfl

/-- Exact action of the emitted instruction list, including the contents of
every inactive and borrowed position. -/
theorem eval_restored (hr : 2*a-1 ≤ 2^k) (har : a ≤ 2^k) :
    evalWord har (restored (tally k)) = extend (activeFiber har) (normalizedFourier a) := by
  rw [← restoredShortTransform_eq hr har]
  simp only [restored, eval_append, eval_single, eval_adj, eval_amplify, eval_inst, decode,
    restoredShortTransform]

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRadixAddress
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Fourier.off_zero _root_.OAI.Computability.IntegerMultiplication.Fourier.win_bound _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.twiceR _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.length_faceWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical binary addresses of the normalized radix program

The stage index counts address bits from the most significant end.
The twiddle numerator is either zero or the low suffix of the rank.
The two inputs to an aligned butterfly have ranks differing by one XOR mask.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open IntegerMultiplication Axon Net.Walsh SynchronizedPair

variable {k : ℕ}

theorem frequency_rank (i : Fin k) (r : Fin (2 ^ k)) :
    frequency 1 i ((localE k).symm r) =
      Fourier.phase (2 ^ (k - i.val)) (twiddleNumerator i r : ℤ) := by
  rw [← rankBits_eq]
  have he : bold (rankBits r) = r.val := congrArg Fin.val (localV_rankBits r)
  have hi : k - (i.val + 1) = i.rev.val := by simp [Fin.rev]
  simp only [frequency, R, beyond, he, hi, twiddleNumerator, rankBits]
  split <;> simp only [show pin (1 : B) = 1 from rfl, show pin (0 : B) = 0 from rfl,
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul]

/-- The two ranks in a butterfly fiber are the current rank and its XOR partner. -/
theorem sameSpectators_iff (i : Fin k) (r t : Fin (2 ^ k)) :
    (∀ j, j ≠ i → rankBits r j = rankBits t j) ↔ r = t ∨ partnerRank i r = t := by
  constructor
  · intro h
    have he : withBit i r (rankBits t i) = t := by
      apply ((Function.LeftInverse.injective (fun u ↦ localV_rankBits (k := k) u)) :
        Function.Injective (rankBits (k := k)))
      funext j
      rw [rankBits_withBit]
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, h j hj]
    by_cases hbit : rankBits r i = rankBits t i
    · exact Or.inl (by simpa [withBit, hbit] using he)
    · exact Or.inr (by simpa [withBit, hbit] using he)
  · rintro (rfl | rfl) j hj
    · rfl
    · simp [rankBits_partner, hj]

/-- On the physical tape array a butterfly picks its second operand by a
single-bit XOR. Its signs are exactly the two-by-two normalized Walsh signs. -/
theorem radixGateMatrix_butterfly_apply (i : Fin k) (r t : Fin (2 ^ k)) :
    radixGateMatrix k (.butterfly i) r t =
      if r = t ∨ partnerRank i r = t then walsh (rankBits r i) (rankBits t i) else 0 := by
  change (((w : ℂ) • headH i) ((localE k).symm r) ((localE k).symm t)) = _
  rw [Radix.normalized_butterfly, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
    ← rankBits_eq, ← rankBits_eq]
  change (if (Radix.splitBit i (rankBits r)).2 = (Radix.splitBit i (rankBits t)).2 then
    walsh (rankBits r i) (rankBits t i) else 0) = _
  congr 1
  apply propext
  rw [← sameSpectators_iff]
  exact ⟨fun h j hj ↦ congrFun h ⟨j, hj⟩, fun h ↦ funext (fun j ↦ h j j.property)⟩

/-- Actual twiddle gate as a phase table queried by the physical rank. -/
theorem radixGateMatrix_twiddle (i : Fin k) :
    radixGateMatrix k (.twiddle i) = Matrix.diagonal (fun r ↦
      Fourier.phase (2 ^ (k - i.val)) (twiddleNumerator i r : ℤ)) := by
  ext x y
  change Matrix.diagonal (frequency 1 i) ((localE k).symm x) ((localE k).symm y) = _
  simp [Matrix.diagonal_apply, frequency_rank]

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedControlledWalsh
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Fourier.off_zero _root_.OAI.Computability.IntegerMultiplication.Fourier.win_bound _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.twiceR _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.length_faceWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lowering an internal radix butterfly controlled by the half bit

Each of the three Walsh rounds acts on the designated radix bit, simultaneously
in both halves. All the control is in the three diagonal tables. On the active
half these tables contain just ones and on the idle half they use fixed eighth
roots of unity selected by the value of the radix bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open IntegerMultiplication IntegerMultiplication.Axon SynchronizedPair Matrix

noncomputable section

variable {k : ℕ}

noncomputable def bitAddress (i : Fin k) :=
  (Radix.splitBit i).symm.trans (localE k)

noncomputable def bitMatrix (i : Fin k) (M : PairMatrix) : Matrix (Fin (2^k)) (Fin (2^k)) ℂ :=
  reindexRingEquiv ℂ (bitAddress i) (blockDiagonal fun _ => M)

theorem bitMatrix_mul (i : Fin k) (M N : PairMatrix) :
    bitMatrix i (M*N) = bitMatrix i M * bitMatrix i N := by
  unfold bitMatrix
  rw [← map_mul, ← blockDiagonal_mul]

theorem bitMatrix_one (i : Fin k) : bitMatrix i 1 = 1 := by
  unfold bitMatrix
  rw [show blockDiagonal (fun _ : {j : Fin k // j ≠ i} → Fin 2 => (1 : PairMatrix)) = 1
    from Matrix.blockDiagonal_one, map_one]

theorem bitMatrix_walsh (i : Fin k) : bitMatrix i walsh = radixGateMatrix k (.butterfly i) := by
  change _ = (((w : ℂ) • headH i).submatrix (localE k).symm (localE k).symm)
  rw [Radix.normalized_butterfly]
  rfl

theorem bitMatrix_diag (i : Fin k) (u v : ℂ) : bitMatrix i (SynchronizedPair.diag u v) =
    diagonal (fun r => if rankBits r i = 0 then u else v) := by
  have hd : SynchronizedPair.diag u v = diagonal (fun b : Fin 2 => if b = 0 then u else v) := by
    ext b c
    fin_cases b <;> fin_cases c <;> simp [SynchronizedPair.diag]
  unfold bitMatrix
  rw [hd, blockDiagonal_diagonal]
  change (diagonal (fun x : Fin 2 × ({j : Fin k // j ≠ i} → Fin 2) => if x.1 = 0 then u else v)).submatrix
    (bitAddress i).symm (bitAddress i).symm = _
  rw [Matrix.submatrix_diagonal_equiv]
  congr 1
  funext r
  rw [rankBits_eq]
  rfl

/-- The three common Walsh rounds with their actual scalar tables implement the
controlled butterfly, restoring every entry of the idle half exactly. -/
theorem firstHalf_butterfly_threeWalsh (i : Fin k) :
    firstHalf (radixGateMatrix k (.butterfly i)) =
      bothHalvesWalsh i * diagonal (controlledPhase i 0 1) * bothHalvesWalsh i *
      diagonal (controlledPhase i 2 3) * bothHalvesWalsh i * diagonal (controlledPhase i 4 5) := by
  let B := radixGateMatrix k (.butterfly i)
  have hB : bitMatrix i walsh = B := bitMatrix_walsh i
  have hsq : B * B = 1 := by rw [← hB, ← bitMatrix_mul, walsh_sq, bitMatrix_one]
  let t (a b : Fin 6) := Matrix.diagonal (fun r => if rankBits r i = 0 then identityTable a else identityTable b)
  have hid := congrArg (bitMatrix i) identityTable_word
  simp only [bitMatrix_one, bitMatrix_mul, hB, bitMatrix_diag] at hid
  have hd (a b : Fin 6) : diagonal (controlledPhase i a b) = fromBlocks 1 0 0 (t a b) := by
    rw [show (1 : Matrix (Fin (2^k)) (Fin (2^k)) ℂ) = diagonal (fun _ => 1) from Matrix.diagonal_one.symm,
      Matrix.fromBlocks_diagonal]
    rfl
  change fromBlocks B 0 0 1 = _
  simp only [hd, bothHalvesWalsh, fromBlocks_multiply, mul_zero, zero_mul, zero_add, add_zero,
    mul_one]
  change fromBlocks B 0 0 1 = fromBlocks (B * B * B) 0 0 _
  rw [hsq, one_mul]
  exact congrArg (fromBlocks B 0 0) hid

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedLowerSemantics
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.reverseLeft_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.routeAt_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact action of the expanded, physically encoded slot list -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication.Code Matrix
open scoped Matrix
noncomputable section

variable {a k : ℕ} [NeZero a]

/-- Actual full-array matrices, including the fixed identity phases in idle halves. -/
noncomputable def lowerDecode (har : a ≤ 2^k) (tag arg : ℕ) : Matrix (Ambient k) (Ambient k) ℂ :=
  if tag < 10 then decode har tag arg else
  let z := calibratedMultiplier a (2^k)
  match tag-10 with
  | 0 => physicalHalfWalsh
  | 1 => diagonal (physicalDilationPhase z 0 1)
  | 2 => diagonal (physicalDilationPhase z 2 3)
  | 3 => diagonal (physicalDilationPhase z 4 5)
  | 4 => bitLookup arg bothHalvesWalsh
  | 5 => bitLookup arg fun i => diagonal (controlledPhase i 0 1)
  | 6 => bitLookup arg fun i => diagonal (controlledPhase i 2 3)
  | 7 => bitLookup arg fun i => diagonal (controlledPhase i 4 5)
  | _ => 1

noncomputable def evalSlot (har : a ≤ 2^k) (op : Inst) : Matrix (Ambient k) (Ambient k) ℂ :=
  let u := lowerDecode har op.1.length op.2.1.length
  if op.2.2 then uᴴ else u

noncomputable def slotProd (har : a ≤ 2^k) (w : List Inst) := (w.map (evalSlot har)).prod

theorem evalSlot_inst (har : a ≤ 2^k) (tag : ℕ) (arg : Tally) :
    evalSlot har (inst tag arg) = lowerDecode har tag arg.length := by simp [inst, evalSlot]

theorem evalSlot_flip (har : a ≤ 2^k) (x : Inst) :
    evalSlot har (flip x) = (evalSlot har x)ᴴ := by
  rcases x with ⟨t,s,b⟩
  cases b <;> simp [flip, evalSlot]

theorem slot_append (har : a ≤ 2^k) (w v : List Inst) :
    slotProd har (w ++ v) = slotProd har w * slotProd har v := by simp [slotProd]

theorem slot_adj (har : a ≤ 2^k) (w : List Inst) :
    slotProd har (adj w) = (slotProd har w)ᴴ := by
  induction w with
  | nil => simp [slotProd, adj]
  | cons x w ih =>
    rw [show adj (x::w) = adj w ++ [flip x] by simp [adj], slot_append, ih]
    simp [slotProd, evalSlot_flip]

theorem three_controlled (har : a ≤ 2^k) (arg : Tally) :
    slotProd har (threeRounds 14 15 arg) = decode har 2 arg.length := by
  simp only [slotProd, threeRounds, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, evalSlot_inst]
  by_cases hi : arg.length < k
  · simpa [lowerDecode, bitLookup, hi, decode, Matrix.mul_assoc] using
      (firstHalf_butterfly_threeWalsh (k := k) ⟨arg.length,hi⟩).symm
  · simp [lowerDecode, bitLookup, hi, decode]

theorem three_dilation (har : a ≤ 2^k) (arg : Tally) :
    slotProd har (threeRounds 10 11 arg) = decode har 3 arg.length := by
  simp only [slotProd, threeRounds, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, evalSlot_inst]
  simpa [lowerDecode, decode, Matrix.mul_assoc] using
    (physical_dilation (calibratedMultiplier a (2^k)) (fun i => (calibratedMultiplier_lt_half (NeZero.pos a) i).le)).symm

theorem lowerInst_sound (har : a ≤ 2^k) (x : Inst) (h : x.1.length < 10) :
    slotProd har (lowerInst x) = evalInst har x := by
  rcases x with ⟨t,s,b⟩
  change t.length < 10 at h
  by_cases h₂ : t.length = 2
  · cases b <;> simp [lowerInst, evalInst, h₂, slot_adj, three_controlled]
  by_cases h₃ : t.length = 3
  · cases b <;> simp [lowerInst, evalInst, h₃, slot_adj, three_dilation]
  · cases b <;> simp [lowerInst, evalInst, h₂, h₃, evalSlot, lowerDecode, slotProd, h]

theorem lower_sound (har : a ≤ 2^k) (w : List Inst) (h : ∀ x ∈ w, x.1.length < 10) :
    slotProd har (lower w) = evalWord har w := by
  induction w with
  | nil => simp [slotProd, lower, evalWord]
  | cons x w ih =>
    rw [show lower (x :: w) = lowerInst x ++ lower w by simp [lower], slot_append,
      lowerInst_sound _ _ (h x (by simp)), ih (fun y hy => h y (by simp [hy]))]
    simp [evalWord]

/-- The code produced by expanding the charged setup word now consists of phase,
permutation, and unconditional Walsh stages, and acts correctly on the full fiber. -/
theorem loweredRestored_correct (hr : 2*a-1 ≤ 2^k) (har : a ≤ 2^k) :
    slotProd har (loweredRestored (tally k)) = extend (activeFiber har) (normalizedFourier a) := by
  rw [loweredRestored, lower_sound har _ (fun x hx => Nat.lt_succ_of_le (restored_fieldsBounded _ _ hx).1)]
  exact eval_restored hr har

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedSlotTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.reverseLeft_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.routeAt_inv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficients actually addressed by the expanded short-axis word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication Matrix ChirpTable
open scoped Matrix
noncomputable section
variable {a k : ℕ} [NeZero a]

/-- The stored forward coefficient computes precisely the phase assigned to
that address in the decoded matrix. -/
theorem slotPhase_matrix (har : a ≤ 2^k) {tag : ℕ} (ht : tag ∈ phaseTags) (arg : ℕ) :
    lowerDecode har tag arg = diagonal (slotPhase a k tag arg) := by
  simp [phaseTags] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hi : arg < k
    · simp [lowerDecode, decode, slotPhase, bitPhase, hi, radixGateMatrix_twiddle, firstHalf_phase]
    · have he : slotPhase a k 1 arg = fun _ => 1 := by funext x; simp [slotPhase, bitPhase, hi]
      simp [lowerDecode, decode, hi, he, Matrix.diagonal_one]
  · change extend (activeFiber har) (bluesteinDiagonal a) =
      diagonal (fiberEntries (OuterChirp.bluestein.entry (a := a)) 1)
    have he : bluesteinDiagonal a = diagonal (OuterChirp.bluestein.entry (a := a)) := by
      simp [OuterChirp.entry, bluesteinDiagonal]
    rw [he, extend_active_diagonal]
  · exact positive_reflection_table har
  · exact negative_reflection_table har
  · exact extend_active_diagonal har _
  · exact extend_active_diagonal har _
  · exact extend_active_diagonal har _
  · rfl
  · rfl
  · rfl
  · exact bitLookup_diag arg (fun i : Fin k => controlledPhase i 0 1)
  · exact bitLookup_diag arg (fun i : Fin k => controlledPhase i 2 3)
  · exact bitLookup_diag arg (fun i : Fin k => controlledPhase i 4 5)

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedFixedSemantics
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.reverseLeft_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.routeAt_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_kinds _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.routingCode_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execution of routed opcodes on the physical half selector -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open Matrix SynchronizedLayers SynchronizedPair IntegerMultiplication.Code
open scoped Matrix
noncomputable section

variable {k a : ℕ} [NeZero a]

theorem reverseLeft_matrix (k : ℕ) :
    ((reverseLeft k).toPEquiv.toMatrix : Matrix (Ambient k) (Ambient k) ℂ) =
        firstHalf (radixReverseMatrix k) := by
  ext i j
  cases i <;> cases j <;>
    simp [reverseLeft, firstHalf, radixReverseMatrix, PEquiv.toMatrix_apply, one_apply]

theorem base_sound (har : a ≤ 2^k) (t arg : ℕ)
    (ht : t ∈ phaseTags ∨ t = 0 ∨ t = 10) :
    (fixedBase a k t arg).matrix dilationAddress = lowerDecode har t arg := by
  rcases ht with h | rfl | rfl
  · have ne (n : ℕ) (hn : n ∉ phaseTags) : t ≠ n := fun he => hn (he ▸ h)
    simp [fixedBase, ne 0 (by decide), ne 10 (by decide), ne 18 (by decide),
      Slot.matrix, slotPhase_matrix har h]
  · exact reverseLeft_matrix k
  · rfl

noncomputable def fixedProd (a k : ℕ) [NeZero a] (w : List Inst) :=
  (w.map (fun x => (fixedSlot a k x).matrix dilationAddress)).prod

theorem fixedProd_flip (a k : ℕ) [NeZero a] (x : Inst) :
    (fixedSlot a k (flip x)).matrix dilationAddress = ((fixedSlot a k x).matrix dilationAddress)ᴴ := by
  rcases x with ⟨t,i,b⟩
  cases b <;> simp [flip, fixedSlot, orient_matrix]

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedFixedScheduleSemantics
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier action of the synchronized physical instruction stream

The polynomial-time schedule generator operates on the unary radix exponents
alone. Interpreting its rows with the calibrated tables for the requested
moduli gives the full tensor of restored local Fourier transforms.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedLayers.ScheduleProgram

open IntegerMultiplication.Code ShortFourier ShortFourier.AxisWord SynchronizedPadding

/-- The two interpretations of an emitted opcode agree on its physical slot. -/
theorem fixedSlot_kind_of_mem {a k : ℕ} [NeZero a] {x : Inst} (hx : x ∈ fixedWord (tally k)) :
    (fixedSlot a k x).kind = instructionKind x := by
  have hn := fixedWord_tag_ne_fourteen _ hx
  rw [fixedSlot_kind, instructionKind]
  split_ifs <;> first | rfl | omega

end SynchronizedLayers.ScheduleProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageLift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_apply _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_symm _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_trans _root_.OAI.Computability.NearSquareRoot.Interchange.hear_duplexCoords _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Address maps acting on selected physical fields

P192 represents a complete two-wing address by a pair of functions.  An
invertible change on any selected fields extends uniquely to an address
permutation fixing all other fields, including occupied reserve fields.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeStageLift

open IntegerMultiplication.Port NearSquareRoot.InterchangeSlots

variable {I J R : Type}

theorem hear_add [Add R] (x y : Duplex J R) (u : Spot J) :
    hear (x+y) u = hear x u + hear y u := by
  rcases u with ⟨_ | _, j⟩ <;> rfl

theorem hear_smul {K : Type} [SMul K R] (k : K) (x : Duplex J R) (u : Spot J) :
    hear (k • x) u = k • hear x u := by
  rcases u with ⟨_ | _, j⟩ <;> rfl

variable {K : Type} [Semiring K] [AddCommMonoid R] [Module K R]

/-- Extending selected coordinates preserves linearity over the address ring. -/
noncomputable def linearEquiv (s : I ↪ Spot J) (F : (I → R) ≃ₗ[K] (I → R)) :
    Duplex J R ≃ₗ[K] Duplex J R where
  __ := perm s F.toEquiv
  map_add' x y := by
    apply Eq.symm
    apply eq_update
    · intro i
      have hv : view s (x+y) = view s x + view s y := funext fun k => hear_add x y (s k)
      simp [hear_add, hv]
    · intro u hu
      simp [hear_add, update_outside _ _ _ _ hu]
  map_smul' k x := by
    apply Eq.symm
    apply eq_update
    · intro i
      have hv : view s (k • x) = k • view s x := funext fun l => hear_smul k x (s l)
      simp [hear_smul, hv]
    · intro u hu
      simp [hear_smul, update_outside _ _ _ _ hu]


/-- Swap the two main values and keep the whole early reserve. -/
noncomputable def querySwap (a : ℕ) (A : Type) : Equiv.Perm (Fin (a+2) → A) :=
  (Equiv.swap (firstMain a) (secondMain a)).arrowCongr (Equiv.refl A)

@[simp] theorem querySwap_apply {A : Type} (a : ℕ) (x : Fin (a+2) → A) (i : Fin (a+2)) :
    querySwap a A x i = x (Equiv.swap (firstMain a) (secondMain a) i) := rfl

/-- A transposition among selected fields acts as the same transposition on
complete physical addresses. -/
theorem hear_update_swap {A : Type} [DecidableEq I] [DecidableEq J] (s : I ↪ Spot J) (i j : I)
    (x : Duplex J A) (u : Spot J) :
    hear (update s (fun v => v ∘ Equiv.swap i j) x) u =
      hear x (Equiv.swap (s i) (s j) u) := by
  by_cases hu : ∃ k, u = s k
  · obtain ⟨k,rfl⟩ := hu
    rw [update_selected]
    change hear x (s (Equiv.swap i j k)) = hear x (Equiv.swap (s i) (s j) (s k))
    by_cases hi : k = i
    · subst k
      simp
    by_cases hj : k = j
    · subst k
      simp
    rw [Equiv.swap_apply_of_ne_of_ne hi hj,
      Equiv.swap_apply_of_ne_of_ne (s.injective.ne hi) (s.injective.ne hj)]
  · have h : ∀ k, u ≠ s k := fun k h => hu ⟨k,h⟩
    rw [update_outside _ _ _ _ h,Equiv.swap_apply_of_ne_of_ne (h i) (h j)]

theorem physical_main_swap {A : Type} {m : ℕ} (a : ℕ) (j : Fin m)
    (x : Duplex (Fin (a+m+a)) A) (u : Spot (Fin (a+m+a))) :
    hear (update (querySlots a j) (querySwap a A) x) u =
      hear x ((Equiv.swap (false,mainRank a j) (true,mainRank a j)) u) := by
  have heq : (querySwap a A : (Fin (a+2) → A) → _) =
      (fun v => v ∘ Equiv.swap (firstMain a) (secondMain a)) := by funext v i; rfl
  rw [heq]
  simpa only [querySlots_first,querySlots_second] using
    hear_update_swap (querySlots a j) (firstMain a) (secondMain a) x u

/-- The lifted diagonal label transfer is exactly the P192 physical pivot,
including all values in the other reserve and main fields. -/
theorem update_querySwap {p m : ℕ} (f a : ℕ) (j : Fin m)
    (x : Duplex (Fin (a+m+a)) (Tower p f)) :
    update (querySlots a j) (querySwap a (Tower p f)) x =
      Lag.fire f x (.pivot (mainRank a j) (mainRank a j)) := by
  symm
  apply eq_update
  · intro i
    by_cases h₁ : i = firstMain a
    · subst i
      simp [Lag.fire,view]
    by_cases h₂ : i = secondMain a
    · subst i
      simp [Lag.fire,view]
    have h₁' : querySlots a j i ≠ (false, mainRank a j) := (querySlots_first a j) ▸ (querySlots a j).injective.ne h₁
    have h₂' : querySlots a j i ≠ (true, mainRank a j) := (querySlots_second a j) ▸ (querySlots a j).injective.ne h₂
    simp [Lag.fire,view,h₁',h₂',Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · intro u hu
    have h₁ : u ≠ (false, mainRank a j) := (querySlots_first a j) ▸ hu _
    have h₂ : u ≠ (true, mainRank a j) := (querySlots_second a j) ▸ hu _
    simp [Lag.fire,h₁,h₂]

end InterchangeStageLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageConjugate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_apply _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_symm _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_trans _root_.OAI.Computability.NearSquareRoot.Interchange.hear_duplexCoords
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moving occupied reserve coordinates in a complete tape address

The physical reserve pivots exchange the early difference fields with a
matched set of late reserve fields.  Reading the active query after this
exchange is a reshuffle of the original active coordinates. Undoing the
pivots restores the original contents of every displaced late field.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeStageLift

open IntegerMultiplication.Port NearSquareRoot.InterchangeSlots

variable {a c e m p : ℕ} {R : Type}

/-- Permute physical slots; this map also specifies where each displaced
late spare is temporarily kept. -/
noncomputable def switchSpot (hce : c+e=a) (s : Spot (Fin (a+m+a))) : Spot (Fin (a+m+a)) :=
  match s with
  | (false,k) => if lo : c ≤ k.val then if hi : k.val < a then
      (true, lateReserve hce ⟨k.val-c, by omega⟩) else (false,k) else (false,k)
  | (true,k) => if lo : a+m ≤ k.val then if hi : k.val < a+m+e then
      (false, earlyReserve hce ⟨k.val-(a+m), by omega⟩) else (true,k) else (true,k)

theorem switch_early (hce : c+e=a) (i : Fin e) :
    switchSpot (m:=m) hce (false,earlyReserve hce i) = (true,lateReserve hce i) := by
  simp [switchSpot,earlyReserve,lateReserve,show c + i.val < a by omega]

theorem switch_late (hce : c+e=a) (i : Fin e) :
    switchSpot (m:=m) hce (true,lateReserve hce i) = (false,earlyReserve hce i) := by
  simp [switchSpot,earlyReserve,lateReserve]

theorem switch_other (hce : c+e=a) (s : Spot (Fin (a+m+a)))
    (h : ∀ i : Fin e, s ≠ (false,earlyReserve hce i) ∧ s ≠ (true,lateReserve hce i)) :
    switchSpot hce s = s := by
  rcases s with ⟨_ | _,k⟩ <;> dsimp only [switchSpot]
  · split_ifs with lo hi
    · exact False.elim ((h ⟨k.val-c,by omega⟩).1 (by congr 1; apply Fin.ext; dsimp [earlyReserve]; omega))
    all_goals rfl
  · split_ifs with lo hi
    · exact False.elim ((h ⟨k.val-(a+m),by omega⟩).2 (by congr 1; apply Fin.ext; dsimp [lateReserve]; omega))
    all_goals rfl

theorem switch_involutive (hce : c+e=a) : Function.Involutive (switchSpot (m:=m) hce) := by
  intro s
  by_cases h : ∃ i : Fin e, s = (false, earlyReserve hce i)
  · obtain ⟨i,rfl⟩ := h
    rw [switch_early,switch_late]
  by_cases h' : ∃ i : Fin e, s = (true, lateReserve hce i)
  · obtain ⟨i,rfl⟩ := h'
    rw [switch_late,switch_early]
  have hs := switch_other hce s (fun i => ⟨fun hi => h ⟨i,hi⟩,fun hi => h' ⟨i,hi⟩⟩)
  rw [hs,hs]

noncomputable def moveSlots (hce : c+e=a) (x : Duplex (Fin (a+m+a)) R) : Duplex (Fin (a+m+a)) R :=
  (fun k => hear x (switchSpot hce (false,k)), fun k => hear x (switchSpot hce (true,k)))

theorem hear_moveSlots (hce : c+e=a) (x : Duplex (Fin (a+m+a)) R) (s) :
    hear (moveSlots hce x) s = hear x (switchSpot hce s) := by
  rcases s with ⟨_ | _,k⟩ <;> rfl

/-- Action of the occupied-reserve exchange on full addresses over arbitrary
alphabets. -/
noncomputable def reserveShift (hce : c+e=a) : Equiv.Perm (Duplex (Fin (a+m+a)) R) :=
  Function.Involutive.toPerm (moveSlots hce) (fun x => by
    apply hear_all
    intro s
    rw [hear_moveSlots,hear_moveSlots,switch_involutive hce s])

/-- The exchange reads both members of each pair and preserves every other slot. -/
theorem reserveShift_effect (hce : c+e=a) (x : Duplex (Fin (a+m+a)) R) :
    let y := reserveShift hce x
    (∀ i : Fin e, hear y (false,earlyReserve hce i) = hear x (true,lateReserve hce i) ∧
      hear y (true,lateReserve hce i) = hear x (false,earlyReserve hce i)) ∧
    ∀ u, (∀ i : Fin e, u ≠ (false,earlyReserve hce i) ∧ u ≠ (true,lateReserve hce i)) →
      hear y u = hear x u := by
  change (∀ i, hear (moveSlots hce x) _ = _ ∧ hear (moveSlots hce x) _ = _) ∧
    ∀ u, _ → hear (moveSlots hce x) u = _
  constructor
  · intro i
    rw [hear_moveSlots,hear_moveSlots,switch_early,switch_late]
    exact ⟨rfl,rfl⟩
  · intro u hu
    rw [hear_moveSlots,switch_other hce u hu]

/-- Every active physical slot of the rectangle has its specified
original predecessor.  This identity also covers both main fields. -/
theorem switch_active (hce : c+e=a) (j : Fin m) (i : Fin (c+(2+e))) :
    switchSpot hce (active hce j i) = querySlots a j (shuffle hce i) := by
  by_cases hc : i.val < c
  · have ha : i.val < a := by omega
    simp [shuffle,active,querySlots,switchSpot,hc,ha]
  by_cases h₁ : i.val = c
  · rw [show i = ⟨c, (by omega : c < c+(2+e))⟩ from Fin.ext h₁]
    rw [active_first]
    simp [shuffle, querySlots,active,switchSpot,mainRank]
  by_cases h₂ : i.val = c+1
  · rw [show i = ⟨c+1, (by omega : c+1 < c+(2+e))⟩ from Fin.ext h₂]
    rw [active_second]
    simp [shuffle, querySlots,active,switchSpot,mainRank,
      show ¬a+m ≤ a+j.val by omega]
  let k : Fin e := ⟨i.val-(c+2), by omega⟩
  have hk : i = ⟨c+2+k.val, by dsimp [k]; omega⟩ := Fin.ext (by dsimp [k]; omega)
  rw [hk, active_difference, switch_late]
  have hsh : shuffle hce ⟨c+2+k.val, by omega⟩ = ⟨c+k.val,by omega⟩ := by
    apply Fin.ext
    simp [shuffle,show ¬ c+2+k.val < c by omega,show ¬ c+2+k.val < c+2 by omega]
    omega
  rw [hsh]
  simp [querySlots,active,earlyReserve,show c+k.val < a by omega]

noncomputable def rectSlots (hce : c+e=a) (j : Fin m) : Fin (c+(2+e)) ↪ Spot (Fin (a+m+a)) :=
  ⟨active hce j, active_injective _ _⟩

theorem view_reserveShift (hce : c+e=a) (j : Fin m) (x : Duplex (Fin (a+m+a)) R) :
    view (rectSlots hce j) (reserveShift hce x) = view (querySlots a j) x ∘ shuffle hce := by
  funext i
  exact (hear_moveSlots hce x (active hce j i)).trans (congrArg (hear x) (switch_active hce j i))


theorem switch_query (hce : c+e=a) (j : Fin m) (k : Fin (a+2)) :
    switchSpot hce (querySlots a j k) = active hce j ((shuffle hce).symm k) := by
  have h := switch_active hce j ((shuffle hce).symm k)
  rw [Equiv.apply_symm_apply] at h
  rw [← h, switch_involutive hce]

/-- Conjugate an arbitrary rectangle-active update by the actual reserve exchange.
The original query receives the conjugated transformation, and all remaining
coordinates, including occupied late spares, are restored. -/
theorem conjugate_reserveShift (hce : c+e=a) (j : Fin m)
    (F : (Fin (c+(2+e)) → R) → Fin (c+(2+e)) → R) (x : Duplex (Fin (a+m+a)) R) :
    reserveShift hce (update (rectSlots hce j) F (reserveShift hce x)) =
      update (querySlots a j) (fun z => F (z ∘ shuffle hce) ∘ (shuffle hce).symm) x := by
  apply eq_update
  · intro k
    change hear (moveSlots hce _) _ = _
    rw [hear_moveSlots,switch_query]
    change hear (update (rectSlots hce j) F _) (rectSlots hce j _) = _
    rw [update_selected,view_reserveShift]
    rfl
  · intro u hu
    change hear (moveSlots hce _) u = _
    rw [hear_moveSlots]
    have hn : ∀ i, switchSpot hce u ≠ rectSlots hce j i := by
      intro i hi
      have hi' := congrArg (switchSpot hce) hi
      exact hu (shuffle hce i) (((switch_involutive hce u).symm.trans hi').trans (switch_active hce j i))
    rw [update_outside _ _ _ _ hn]
    change hear (moveSlots hce x) _ = _
    rw [hear_moveSlots,switch_involutive hce]

/-- All early reserve fields, independent of which main pair is queried. -/
noncomputable def earlySlots (a m : ℕ) : Fin a ↪ Spot (Fin (a+m+a)) where
  toFun i := (false,⟨i.val,by omega⟩)
  inj' _ _ h := Fin.ext (congrArg (fun s => s.2.val) h)

@[simp] theorem querySlots_early (a : ℕ) (j : Fin m) (i : Fin a) :
    querySlots a j (Fin.castAdd 2 i) = earlySlots a m i := by
  exact active_complement (c:=a) (e:=0) (Nat.add_zero a) j i

theorem update_reserveBlock (P : (Fin a → R) → Fin a → R) (j : Fin m)
    (x : Duplex (Fin (a+m+a)) R) :
    update (earlySlots a m) P x = update (querySlots a j) (reserveBlock P) x := by
  apply eq_update
  · refine Fin.addCases (fun i => ?_) (fun k => ?_)
    · rw [querySlots_early, update_selected]
      simp only [reserveBlock, Fin.append_left]
      congr 2
      funext l
      exact congrArg (hear x) (querySlots_early a j l).symm
    · have hn : ∀ i, querySlots a j (Fin.natAdd a k) ≠ earlySlots a m i := by
        intro i heq
        rw [← querySlots_early a j i] at heq
        have h := congrArg Fin.val ((querySlots a j).injective heq)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at h
        omega
      rw [update_outside _ _ _ _ hn]
      simp [reserveBlock, view]
  · intro u hu
    apply update_outside
    intro i
    exact (querySlots_early a j i) ▸ hu (Fin.castAdd 2 i)

/-- The full diagram at arbitrary occupied addresses. The first two operations
prepare the endpoint once. Only `F` changes with the query while inside the
rectangle layout; `C` sends that layout to the same common address for all
endpoints. -/
theorem physical_diagram (hce : c+e=a) (j : Fin m)
    (P : (Fin a → R) → Fin a → R) (F : (Fin (c+(2+e)) → R) → Fin (c+(2+e)) → R)
    (C : (Fin (c+(2+e)) → R) → Fin (a+2) → R) (S : (Fin (a+2) → R) → Fin (a+2) → R)
    (h : ∀ z, C (F (reserveBlock P z ∘ shuffle hce)) = S z) (x : Duplex (Fin (a+m+a)) R) :
    reserveShift hce
      (update (rectSlots hce j) (fun v => C v ∘ shuffle hce)
        (update (rectSlots hce j) F (reserveShift hce (update (earlySlots a m) P x)))) =
      update (querySlots a j) S x := by
  rw [update_comp,conjugate_reserveShift,update_reserveBlock P j,update_comp]
  congr 1
  funext z k
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun (h z) k

end InterchangeStageLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStagePrepare
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Original and rectangle basis changes in the physical field order

Changing basis in the original reserve is independent of the queried main
pair. The subsequent physical pivot list places precisely the `preparedQuery`
coordinates in the selected slots.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeStageLift

open NearSquareRoot.Interchange IntegerMultiplication.Port

variable {a c e m : ℕ} {K R : Type} [Semiring K] [AddCommMonoid R] [Module K R]

/-- The small commuting diagram of linear equivalences induces its claimed
map on the complete physical address, for every choice of spectator values. -/
theorem lift_prepared_diagram (hce : c+e=a) (j : Fin m)
    (P : (Fin a → ℚ) ≃ₗ[ℚ] (Fin (c+e) → ℚ))
    (F : (Fin (c+(2+e)) → ℚ) ≃ₗ[ℚ] (Fin (c+(2+e)) → ℚ))
    (C : (Fin (c+(2+e)) → ℚ) ≃ₗ[ℚ] (Fin (a+2) → ℚ))
    (S : (Fin (a+2) → ℚ) ≃ₗ[ℚ] (Fin (a+2) → ℚ))
    (h : (preparedQuery P).trans (F.trans C) = S) (x : Duplex (Fin (a+m+a)) ℚ) :
    reserveShift hce
      (update (rectSlots hce j) (fun v => C v ∘ shuffle hce)
        (update (rectSlots hce j) F (reserveShift hce (update (earlySlots a m) (reserveMap hce P) x)))) =
      update (querySlots a j) S x := by
  apply physical_diagram
  intro z
  rw [← preparedQuery_eq_shuffle hce P]
  exact congrArg (fun A : (Fin (a+2) → ℚ) ≃ₗ[ℚ] (Fin (a+2) → ℚ) => A z) h

end InterchangeStageLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSupport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_apply _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_symm _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_trans _root_.OAI.Computability.NearSquareRoot.Interchange.hear_duplexCoords _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational address changes with a physical support

A dense change costs at most eighteen recursive pivots per active coordinate.
A unit lower triangular change on physically ordered slots costs zero pivots.
A finite family of these changes can share one radix at every word length.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Support

open IntegerMultiplication.Port Matrix

variable {J : Type} [DecidableEq J]

structure Piece (J : Type) (rank : J → ℕ) where
  dim : ℕ
  slot : Fin dim ↪ Spot J
  change : (Fin dim → ℚ) ≃ₗ[ℚ] (Fin dim → ℚ)
  free : Bool
  ordered : free = true → ∀ i j, i < j → Lag.early rank (slot i) (slot j)
  lower : free = true → (addressMatrix change).IsLowerTriangular
  diagonal : free = true → ∀ i, addressMatrix change i i = 1

namespace Piece

variable {rank : J → ℕ}

noncomputable def dense {d : ℕ} (s : Fin d ↪ Spot J) (F : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ)) :
    Piece J rank := ⟨d,s,F,false,by simp,by simp,by simp⟩

noncomputable def price (u : Piece J rank) : ℕ := if u.free then 0 else 18*u.dim

noncomputable def address (u : Piece J rank) : Duplex J ℚ ≃ₗ[ℚ] Duplex J ℚ :=
  NearSquareRoot.InterchangeStageLift.linearEquiv u.slot u.change

end Piece

/-- Address-map composition is in physical execution order. -/
inductive Word (J : Type) (rank : J → ℕ) where
  | idle
  | atom (a : Piece J rank)
  | seq (before after : Word J rank)
  | symm (forward : Word J rank)

namespace Word

variable {rank : J → ℕ}

noncomputable def price : Word J rank → ℕ
  | .idle => 0
  | .atom a => a.price
  | .seq v w => price v + price w
  | .symm w => price w

noncomputable def address : Word J rank → Duplex J ℚ ≃ₗ[ℚ] Duplex J ℚ
  | .idle => .refl _ _
  | .atom a => a.address
  | .seq v w => (address v).trans (address w)
  | .symm w => (address w).symm

end Word

/-- Compile a physically ordered unit lower triangular change at a previously
chosen radix. -/
theorem compile_unitLower {b d : ℕ} (rank : J → ℕ) (slot : Fin d ↪ Spot J)
    (order : ∀ i j, i < j → Lag.early rank (slot i) (slot j))
    (code : ℚ → Pinpoint b) (A : Matrix (Fin d) (Fin d) ℚ)
    (hl : A.IsLowerTriangular) (hd : ∀ i, A i i = 1)
    (M : (f : ℕ) → Matrix (Fin d) (Fin d) (Tower b f))
    (hM : ∀ f, MatrixToken A (M f)) (hc : ∀ i j f, Token (A i j) ((code (A i j)).stamp f)) :
    CompilesOn slot rank 0 M := by
  obtain ⟨ops, legal, effect⟩ := InterchangeTriangular.compile slot (fun _ => Span.one)
    (fun i j => code (A i j)) rank slot.injective order
  have hprice : (ops.map Lag.prices).sum = 0 := List.sum_eq_zero fun y hy => by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (legal _ hz).2
  refine ⟨ops,fun v hv => (legal _ hv).1,hprice.le,fun f x => ?_⟩
  have low : (M f).IsLowerTriangular := fun {i j} hij =>
    ((hl hij) ▸ hM f i j).unique Token.zero
  have diag (i : Fin d) : M f i i = 1 := ((hd i) ▸ hM f i i).unique Token.unit
  refine ⟨fun i => ?_, (effect f x).2⟩
  rw [(effect f x).1 i, mulVec_unitLower _ low diag]
  simp only [InterchangeTriangular.rowValue, Span.land_one, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => congrArg (· * hear x (slot j))
    ((hc i j f).unique (hM f i j))

end Interchange.Support

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSupportedToken
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Specializing address changes supported on selected physical fields

On a selected output field, a selected input basis vector gives the small
matrix entry. A basis vector outside the selection has zero projection onto
the selected fields. On the unselected outputs the extended map is the identity.
This accounts for both directions of the physical change of coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange
open IntegerMultiplication.Port InterchangeStageLift

theorem coordinateAddress_injective {J R : Type} [CommRing R] :
    Function.Injective (coordinateAddress (J := J) (R := R)) := by
  intro F G h
  apply LinearEquiv.ext
  intro x
  have := congrArg (fun e : (Spot J → R) ≃ₗ[R] (Spot J → R) =>
    duplexCoords J R (e ((duplexCoords J R).symm x))) h
  simpa [coordinateAddress] using this

theorem supported_symm {I J R : Type} [CommRing R] (slot : I ↪ Spot J)
    (F : (I → R) ≃ₗ[R] (I → R)) : (linearEquiv slot F).symm = linearEquiv slot F.symm := by
  ext x <;> rfl

variable {I J : Type} [DecidableEq I] [DecidableEq J] (slot : I ↪ Spot J)

theorem view_single {R : Type} [CommRing R] (b : I) :
    view slot (duplexCoords J R (Pi.single (slot b) 1)) = Pi.single b 1 := by
  funext i
  simp [view, Pi.single_apply]

omit [DecidableEq I] in
theorem view_outside_single {R : Type} [CommRing R] (j : Spot J) (hj : ∀ b, j ≠ slot b) :
    view slot (duplexCoords J R (Pi.single j 1)) = 0 := by
  funext i
  simp [view, (hj i).symm]

variable [Fintype I] [Fintype J] {R : Type} [CommRing R]

theorem supported_forward {F : (I → ℚ) ≃ₗ[ℚ] (I → ℚ)} {G : (I → R) ≃ₗ[R] (I → R)}
    (h : MatrixToken (addressMatrix F) (addressMatrix G)) :
    MatrixToken (addressMatrix (coordinateAddress (linearEquiv slot F)))
      (addressMatrix (coordinateAddress (linearEquiv slot G))) := by
  intro i j
  change Token (hear (update slot F (duplexCoords J ℚ (Pi.single j 1))) i)
    (hear (update slot G (duplexCoords J R (Pi.single j 1))) i)
  by_cases hi : ∃ a, slot a = i
  · obtain ⟨a, rfl⟩ := hi
    rw [update_selected, update_selected]
    by_cases hj : ∃ b, slot b = j
    · obtain ⟨b, rfl⟩ := hj
      rw [view_single, view_single]
      exact h a b
    · have hx : ∀ b, j ≠ slot b := fun b e => hj ⟨b,e.symm⟩
      simpa only [view_outside_single slot j hx, map_zero, Pi.zero_apply] using
        (Token.zero : Token 0 (0 : R))
  · have hx : ∀ a, i ≠ slot a := fun a e => hi ⟨a,e.symm⟩
    rw [update_outside _ _ _ _ hx, update_outside _ _ _ _ hx, hear_duplexCoords, hear_duplexCoords]
    by_cases e : i = j
    · subst j; simpa using (Token.unit : Token 1 (1 : R))
    · simpa [e] using (Token.zero : Token 0 (0 : R))

/-- A specialized coordinate change can be extended along any injection into
the physical fields, keeping every spectator field fixed in both directions. -/
theorem AddressToken.supported {F : (I → ℚ) ≃ₗ[ℚ] (I → ℚ)} {G : (I → R) ≃ₗ[R] (I → R)}
    (h : AddressToken F G) :
    AddressToken (coordinateAddress (linearEquiv slot F)) (coordinateAddress (linearEquiv slot G)) :=
  ⟨supported_forward slot h.forward, by
    simpa only [coordinateAddress_symm, supported_symm] using supported_forward slot h.backward⟩

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageLocalWord
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A zero-price endpoint change in the original P192 slot order

The two main fields lie between the early complement and the late
differences. Thus the local endpoint matrix already has its unit lower
triangular order in the complete physical address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeStageLift

open IntegerMultiplication.Port NearSquareRoot.Interchange NearSquareRoot.InterchangeSlots

variable {a c e m : ℕ}

/-- The free local arrow of a single queried rectangle. -/
noncomputable def endpointPiece (hce : c+e=a) (j : Fin m)
    (G : Matrix (Fin 2) (Fin c) ℚ) (D : Matrix (Fin e) (Fin 2) ℚ) :
    Support.Piece (Fin (a+m+a)) Fin.val where
  dim := c+(2+e)
  slot := rectSlots hce j
  change := endpointAddress G D
  free := true
  ordered := fun _ => active_order hce j
  lower := fun _ => addressMatrix_endpointAddress G D ▸ endpointMatrix_lower G D
  diagonal := fun _ => addressMatrix_endpointAddress G D ▸ endpointMatrix_diagonal G D

/-- As a supported word, its address has the desired effect at zero cost. -/
noncomputable def endpointWord (hce : c+e=a) (j : Fin m)
    (G : Matrix (Fin 2) (Fin c) ℚ) (D : Matrix (Fin e) (Fin 2) ℚ) :
    Support.Word (Fin (a+m+a)) Fin.val :=
  .atom (endpointPiece hce j G D)

@[simp] theorem endpointWord_price (hce : c+e=a) (j : Fin m)
    (G : Matrix (Fin 2) (Fin c) ℚ) (D : Matrix (Fin e) (Fin 2) ℚ) :
    (endpointWord hce j G D).price = 0 := rfl

/-- Physical linear maps implementing the main pivot have a coordinate matrix
equal to the transposition matrix, at every radix. -/
theorem coordinateAddress_mainSwap {R : Type} [CommRing R] (a : ℕ) (j : Fin m)
    (F : Duplex (Fin (a+m+a)) R ≃ₗ[R] Duplex (Fin (a+m+a)) R)
    (h : F.toEquiv = perm (querySlots a j) (querySwap a R)) :
    coordinateAddress F = LinearEquiv.funCongrLeft R R
      (Equiv.swap (false,mainRank a j) (true,mainRank a j)) := by
  apply LinearEquiv.ext
  intro x
  funext u
  have hx := DFunLike.congr_fun h (duplexCoords _ R x)
  change F (duplexCoords _ R x) = update (querySlots a j) (querySwap a R) _ at hx
  rw [coordinateAddress_apply,hx,physical_main_swap]
  exact hear_duplexCoords x _

/-- The main physical pivot after specialization of a rational layout.
The hypotheses use only the rational address identity and the matrix token. -/
theorem specialize_mainSwap {R : Type} [CommRing R] (a : ℕ) (j : Fin m)
    (F : Duplex (Fin (a+m+a)) ℚ ≃ₗ[ℚ] Duplex (Fin (a+m+a)) ℚ)
    (G : Duplex (Fin (a+m+a)) R ≃ₗ[R] Duplex (Fin (a+m+a)) R)
    (h : F.toEquiv = perm (querySlots a j) (querySwap a ℚ))
    (hG : AddressToken (coordinateAddress F) (coordinateAddress G)) :
    G.toEquiv = perm (querySlots a j) (querySwap a R) := by
  rw [coordinateAddress_mainSwap a j F h] at hG
  have hplain := hG.unique (AddressToken.coordinate
    (Equiv.swap (false,mainRank a j) (true,mainRank a j)))
  apply Equiv.ext
  intro x
  apply hear_all
  intro u
  change hear (G x) u = hear (update (querySlots a j) (querySwap a R) x) u
  rw [physical_main_swap]
  exact congrArg (fun L : (Spot (Fin (a+m+a)) → R) ≃ₗ[R] (Spot (Fin (a+m+a)) → R) => L (hear x) u) hplain

end InterchangeStageLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStagePhysical
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The rectangle address layout on the entire tape

Original label addresses use the early reserve and the selected main pair. An
endpoint prepares its reserve once before the batch of queries. The rectangle
address uses a common basis for all its endpoints. The two diagram identities
hold on the entire physical address, including occupied spare coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.RectangleAtlas

open InterchangeStageLift IntegerMultiplication.Port StageLedger

variable {L B : Type} {r : B → Rectangle L} {a m : ℕ}

noncomputable def labelPerm (A : RectangleAtlas r a) (s : Bool) (j : Fin m) (v : L) :
    Equiv.Perm (Duplex (Fin (a+m+a)) ℚ) :=
  perm (querySlots a j) (A.label s v).toEquiv

/-- The original reserve basis change and the occupied reserve exchanges do
not depend on the query. -/
noncomputable def preparePerm (A : RectangleAtlas r a) (m : ℕ) {s : Bool}
    (u : Endpoint r s) : Equiv.Perm (Duplex (Fin (a+m+a)) ℚ) :=
  (perm (earlySlots a m) (reserveMap (A.size _) (A.prepare _ (point u))).toEquiv).trans
    (reserveShift (A.size u.2))

noncomputable def localPerm (A : RectangleAtlas r a) {s : Bool} (j : Fin m)
    (u : Endpoint r s) : Equiv.Perm (Duplex (Fin (a+m+a)) ℚ) :=
  perm (rectSlots (A.size _) j)
    (endpointAddress (A.early _ (point u)) (A.late _ (point u))).toEquiv

noncomputable def commonPerm (A : RectangleAtlas r a) (j : Fin m) (t : B) :
    Equiv.Perm (Duplex (Fin (a+m+a)) ℚ) :=
  (perm (rectSlots (A.size t) j) ((A.common t).trans (shuffleLinear ℚ ℚ (A.size t))).toEquiv).trans
    (reserveShift (A.size t))

theorem physical_triangle (A : RectangleAtlas r a) {s : Bool} (j : Fin m)
    (u : Endpoint r s) :
    (A.preparePerm m u).trans ((A.localPerm j u).trans (A.commonPerm j u.2)) = A.labelPerm s j u.1 := by
  apply Equiv.ext
  exact lift_prepared_diagram (A.size u.2) j (A.prepare _ (point u)) _ (A.common _) _
    (A.triangle _ (point u))

/-- Rectangle diagrams satisfying the routed stage semantics at every physical
address and every query in a group of `m`. -/
noncomputable def physicalLayout (A : RectangleAtlas r a) (m : ℕ) :
    StageRoute.Layout r (Fin m) (Duplex (Fin (a+m+a)) ℚ) where
  S := A.labelPerm false
  T := A.labelPerm true
  C := A.commonPerm
  prepareSrc := A.preparePerm m
  prepareDst := A.preparePerm m
  localSrc := A.localPerm
  localDst := A.localPerm
  source_triangle := A.physical_triangle
  target_triangle := A.physical_triangle

/-- The original source and target for a label differ by the selected physical
pivot. Every other main pair and every reserve field retain their values. -/
theorem physical_diagonal (A : RectangleAtlas r a) (j : Fin m) (v : L) :
    ((A.physicalLayout m).S j v).trans ((A.physicalLayout m).T j v).symm =
      perm (querySlots a j) (querySwap a ℚ) := by
  change (perm _ _).trans (perm _ _).symm = _
  rw [perm_symm,perm_trans]
  congr 1
  apply Equiv.ext
  intro x
  exact A.diagonal v x

end Interchange.RectangleAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageReserveWord
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.got
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A supported word for the occupied-reserve exchange

Only the `e` exchanged fields on each wing participate. The dense piece
therefore costs at most `36 * e` pivots, independent of the intervening main
fields. The address identity includes all the fields outside the exchange.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeStageLift

open IntegerMultiplication.Port NearSquareRoot.InterchangeSlots NearSquareRoot.Interchange.Support

variable {c e a m : ℕ}

/-- All occupied pairs in two consecutive blocks in the active address vector. -/
noncomputable def reservePairSlots (hce : c+e=a) : Fin (e+e) ↪ Spot (Fin (a+m+a)) where
  toFun := Fin.append (fun i => (false,earlyReserve hce i)) (fun i => (true,lateReserve hce i))
  inj' := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro h
      apply congrArg (Fin.castAdd e)
      exact earlyReserve_injective (m:=m) hce (by simpa only [Fin.append_left, Fin.append_right] using congrArg Prod.snd h)
    · simp only [Fin.append_left, Fin.append_right, Prod.mk.injEq, Bool.false_eq_true, false_and, false_implies]
    · simp only [Fin.append_left, Fin.append_right, Prod.mk.injEq, Bool.true_eq_false, false_and, false_implies]
    · intro h
      apply congrArg (Fin.natAdd e)
      exact lateReserve_injective (m:=m) hce (by simpa only [Fin.append_left, Fin.append_right] using congrArg Prod.snd h)

@[simp] theorem reservePairSlots_left (hce : c+e=a) (i : Fin e) :
    reservePairSlots (m:=m) hce (Fin.castAdd e i) = (false,earlyReserve hce i) := by
  change Fin.append (fun j => (false,earlyReserve (m:=m) hce j)) (fun j => (true,lateReserve hce j)) (Fin.castAdd e i) = _
  rw [Fin.append_left]

@[simp] theorem reservePairSlots_right (hce : c+e=a) (i : Fin e) :
    reservePairSlots (m:=m) hce (Fin.natAdd e i) = (true,lateReserve hce i) := by
  change Fin.append (fun j => (false,earlyReserve (m:=m) hce j)) (fun j => (true,lateReserve hce j)) (Fin.natAdd e i) = _
  rw [Fin.append_right]

/-- The rational instruction whose active map is just a coordinate permutation. -/
noncomputable def reserveWord (rank : Fin (a+m+a) → ℕ) (hce : c+e=a) : Word (Fin (a+m+a)) rank :=
  .atom (.dense (reservePairSlots hce) (LinearEquiv.funCongrLeft ℚ ℚ (exchangeReservePairs e)))

theorem reserveWord_price (rank : Fin (a+m+a) → ℕ) (hce : c+e=a) :
    (reserveWord rank hce).price = 36 * e := by
  change 18 * (e+e) = 36 * e
  omega

/-- The linear address map on a full pair of wings over any residue ring. -/
noncomputable def reserveLinear (R : Type) [CommRing R] (hce : c+e=a) :
    Duplex (Fin (a+m+a)) R ≃ₗ[R] Duplex (Fin (a+m+a)) R :=
  linearEquiv (reservePairSlots hce) (LinearEquiv.funCongrLeft R R (exchangeReservePairs e))

theorem reserveLinear_eq_shift (R : Type) [CommRing R] (hce : c+e=a) :
    (reserveLinear (m:=m) R hce).toEquiv = reserveShift hce := by
  apply Equiv.ext
  intro x
  symm
  obtain ⟨pair, outside⟩ := reserveShift_effect hce x
  apply eq_update
  · intro i
    change hear (reserveShift hce x) (reservePairSlots hce i) =
      hear x (reservePairSlots hce (exchangeReservePairs e i))
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [reservePairSlots_left, exchangeReservePairs_left, reservePairSlots_right]
      exact (pair k).1
    · rw [reservePairSlots_right, exchangeReservePairs_right, reservePairSlots_left]
      exact (pair k).2
  · intro u hu
    apply outside u
    intro i
    exact ⟨by simpa only [reservePairSlots_left] using hu (Fin.castAdd e i),
      by simpa only [reservePairSlots_right] using hu (Fin.natAdd e i)⟩

theorem reserveWord_address (rank : Fin (a+m+a) → ℕ) (hce : c+e=a) :
    (reserveWord rank hce).address.toEquiv = reserveShift hce :=
  reserveLinear_eq_shift ℚ hce

end InterchangeStageLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageWords
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Supported matrix instructions of the shared interchange stage

Every paid conversion touches at most the two reserves and a single main
pair. The endpoint preparations occur once per incidence. The triangular
conversions for individual queries have zero recursive price.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.RectangleAtlas

open InterchangeStageLift IntegerMultiplication.Port StageLedger StageRoute

variable {L B H : Type} {r : B → Rectangle L} {a m : ℕ}

/-- Convert an original label's selected pair to its common address order. -/
noncomputable def labelWord (A : RectangleAtlas r a) (s : Bool) (j : Fin m) (v : L) :
    Support.Word (Fin (a+m+a)) Fin.val :=
  .atom (.dense (querySlots a j) (A.label s v))

/-- Place the endpoint reserve for the entire batch of main queries. -/
noncomputable def prepareWord (A : RectangleAtlas r a) (m : ℕ) {s : Bool} (u : Endpoint r s) :
    Support.Word (Fin (a+m+a)) Fin.val :=
  .seq (.atom (.dense (earlySlots a m) (reserveMap (A.size _) (A.prepare _ (point u)))))
    (reserveWord Fin.val (A.size u.2))

noncomputable def localWord (A : RectangleAtlas r a) {s : Bool} (j : Fin m) (u : Endpoint r s) :
    Support.Word (Fin (a+m+a)) Fin.val :=
  endpointWord (A.size _) j (A.early _ (point u)) (A.late _ (point u))

/-- Apply the common frame, then return its occupied coordinates to the
original order used by every label. -/
noncomputable def commonWord (A : RectangleAtlas r a) (j : Fin m) (t : B) :
    Support.Word (Fin (a+m+a)) Fin.val :=
  .seq (.atom (.dense (rectSlots (A.size t) j) ((A.common t).trans (shuffleLinear ℚ ℚ (A.size t)))))
    (reserveWord Fin.val (A.size t))

@[simp] theorem labelWord_address (A : RectangleAtlas r a) (s : Bool) (j : Fin m) (v : L) :
    (A.labelWord s j v).address.toEquiv = A.labelPerm s j v := rfl

@[simp] theorem prepareWord_address (A : RectangleAtlas r a) (m : ℕ) {s : Bool} (u : Endpoint r s) :
    (A.prepareWord m u).address.toEquiv = A.preparePerm m u := by
  change Equiv.trans _ (reserveWord Fin.val _).address.toEquiv = Equiv.trans _ _
  rw [reserveWord_address]
  rfl

@[simp] theorem localWord_address (A : RectangleAtlas r a) {s : Bool} (j : Fin m) (u : Endpoint r s) :
    (A.localWord j u).address.toEquiv = A.localPerm j u := rfl

@[simp] theorem commonWord_address (A : RectangleAtlas r a) (j : Fin m) (t : B) :
    (A.commonWord j t).address.toEquiv = A.commonPerm j t := by
  change Equiv.trans _ (reserveWord Fin.val _).address.toEquiv = Equiv.trans _ _
  rw [reserveWord_address]
  rfl

@[simp] theorem labelWord_price (A : RectangleAtlas r a) (s : Bool) (j : Fin m) (v : L) :
    (A.labelWord s j v).price = 18 * (a+2) := rfl

@[simp] theorem prepareWord_price (A : RectangleAtlas r a) (m : ℕ) {s : Bool} (u : Endpoint r s) :
    (A.prepareWord m u).price = 18*a + 36*A.e u.2 := by
  change 18*a + (reserveWord (m:=m) Fin.val _).price = _
  rw [reserveWord_price]

@[simp] theorem localWord_price (A : RectangleAtlas r a) {s : Bool} (j : Fin m) (u : Endpoint r s) :
    (A.localWord j u).price = 0 := rfl

@[simp] theorem commonWord_price (A : RectangleAtlas r a) (j : Fin m) (t : B) :
    (A.commonWord j t).price = 18*(a+2) + 36*A.e t := by
  change 18*(A.c t + (2+A.e t)) + (reserveWord (m:=m) Fin.val _).price = _
  rw [reserveWord_price]
  have := A.size t
  omega

/-- The script uses each address word in its forward or inverse direction. -/
noncomputable def routeWord (A : RectangleAtlas r a) {I J : H → L} :
    Move r (Fin m) I J → Support.Word (Fin (a+m+a)) Fin.val
  | .idle => .idle
  | .prepare u => A.prepareWord m u
  | .restore u => .symm (A.prepareWord m u)
  | .align j u => A.localWord j u
  | .unalign j u => .symm (A.localWord j u)
  | .gather j ⟨i,none⟩ => A.labelWord false j (I i)
  | .gather j ⟨_,some t⟩ => A.commonWord j t
  | .distribute j ⟨i,none⟩ => .symm (A.labelWord true j (J i))
  | .distribute j ⟨_,some t⟩ => .symm (A.commonWord j t)

@[simp] theorem routeWord_address (A : RectangleAtlas r a) {I J : H → L}
    (u : Move r (Fin m) I J) :
    (A.routeWord u).address.toEquiv = (A.physicalLayout m).perm u := by
  cases u with
  | idle => rfl
  | prepare u => exact A.prepareWord_address m u
  | restore u => exact congrArg Equiv.symm (A.prepareWord_address m u)
  | align j u => rfl
  | unalign j u => rfl
  | gather j t => rcases t with ⟨i,_ | b⟩ <;> first | rfl | exact A.commonWord_address j b
  | distribute j t => rcases t with ⟨i,_ | b⟩ <;> first | rfl | exact congrArg Equiv.symm (A.commonWord_address j b)

/-- Only the four conversion families counted by the ledger have positive
price. The bound is uniform in the number of main queries. -/
theorem routeWord_price_le (A : RectangleAtlas r a) {I J : H → L}
    (u : Move r (Fin m) I J) : (A.routeWord u).price ≤ 54*(a+2) := by
  have prep {s : Bool} (x : Endpoint r s) : (A.prepareWord m x).price ≤ 54*(a+2) := by
    rw [prepareWord_price]
    have := A.size x.2
    omega
  have comm (j : Fin m) (t : B) : (A.commonWord j t).price ≤ 54*(a+2) := by
    rw [commonWord_price]
    have := A.size t
    omega
  cases u with
  | idle => exact Nat.zero_le _
  | prepare x => exact prep x
  | restore x => exact prep x
  | align j x => exact Nat.zero_le _
  | unalign j x => exact Nat.zero_le _
  | gather j t =>
    rcases t with ⟨i,_ | b⟩
    · change 18*(a+2) ≤ 54*(a+2)
      omega
    · exact comm j b
  | distribute j t =>
    rcases t with ⟨i,_ | b⟩
    · change 18*(a+2) ≤ 54*(a+2)
      omega
    · exact comm j b

@[simp] theorem routeWord_price_idle (A : RectangleAtlas r a) (I J : H → L) :
    (A.routeWord (.idle (Q:=Fin m) (I:=I) (J:=J))).price = 0 := rfl

@[simp] theorem routeWord_price_align (A : RectangleAtlas r a) (I J : H → L) (j : Fin m)
    (u : Endpoint r false) : (A.routeWord (.align (I:=I) (J:=J) j u)).price = 0 := rfl

@[simp] theorem routeWord_price_unalign (A : RectangleAtlas r a) (I J : H → L) (j : Fin m)
    (u : Endpoint r true) : (A.routeWord (.unalign (I:=I) (J:=J) j u)).price = 0 := rfl

end Interchange.RectangleAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSupportCompile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Port.Lag.active_iff _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.commonWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.commonWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.labelWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.labelWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.localWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.localWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.prepareWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.prepareWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_price_align _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_price_idle _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_price_unalign _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.endpointWord_price _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_early _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.reservePairSlots_left _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.reservePairSlots_right _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One instruction radix for dense and triangular physical supports

The legal program stored for each change acts at every field width. Its
permutation on the entire pair of address tapes specializes the full rational
change. In particular rational identities among different support choices
remain valid after choosing the radix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Support

open IntegerMultiplication.Port Matrix NearSquareRoot.InterchangeStageLift

variable {J : Type} [DecidableEq J] [Fintype J] {rank : J → ℕ}

noncomputable def Runs {b : ℕ} (rank : J → ℕ) (cost : ℕ)
    (P : (f : ℕ) → Duplex J (Tower b f) ≃ₗ[Tower b f] Duplex J (Tower b f)) : Prop :=
  ∃ ops : List (Lag J b), (∀ op ∈ ops, op.legal rank) ∧
    (ops.map Lag.prices).sum ≤ cost ∧ ∀ f x, ops.foldl (Lag.fire f) x = P f x

/-- Select all the rational instructions, including both directions of every
support chart, before choosing the radix. -/
theorem compile_pieces {T : Type*} [Fintype T] (P : T → Piece J rank)
    (hrank : Function.Injective rank) (W : ℕ) (extra : Finset ℚ) :
    ∃ b, b.Prime ∧ W < b ∧ ∃ code : ℚ → Pinpoint b,
      (∀ q ∈ extra, (code q = none ↔ q = 0) ∧ ∀ f, Token q ((code q).stamp f)) ∧
      ∀ t, ∃ E : (f : ℕ) → Duplex J (Tower b f) ≃ₗ[Tower b f] Duplex J (Tower b f),
        (∀ f, AddressToken (coordinateAddress (P t).address) (coordinateAddress (E f))) ∧
        Runs rank (P t).price E := by
  classical
  let coeff := Finset.univ.biUnion fun t => addressCoefficients (P t).change
  obtain ⟨b,hb,hW,code,hcode,hprog⟩ :=
    compile_dependent_matrix_family W (extra ∪ coeff) (fun t => addressMatrix (P t).change)
      (fun t => address_isUnit _)
  refine ⟨b,hb,hW,code,fun q hq => hcode q (Finset.mem_union_left _ hq),fun t => ?_⟩
  let a := P t
  have hC (q) (hq : q ∈ addressCoefficients a.change) :=
    hcode q (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hq⟩))
  let C (f : ℕ) := addressCoefficients_tokens a.change (fun q => (code q).stamp f)
    fun q hq => (hC q hq).2 f
  let F (f : ℕ) := specializeAddress a.change (C f).1 (C f).2
  have ht (f : ℕ) : AddressToken a.change (F f) := specializeAddress_token _ _ _
  refine ⟨fun f => linearEquiv a.slot (F f),fun f => (ht f).supported a.slot,?_⟩
  suffices hc : CompilesOn a.slot rank a.price (fun f => addressMatrix (F f)) by
    obtain ⟨ops,legal,price,effect⟩ := hc
    refine ⟨ops,legal,price,fun f x => ?_⟩
    apply eq_update
    · intro i
      change hear (ops.foldl (Lag.fire f) x) (a.slot i) = (F f) (fun j => hear x (a.slot j)) i
      simpa only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe] using (effect f x).1 i
    · exact (effect f x).2
  by_cases hfree : a.free = true
  · rw [Piece.price,ite_eq_left hfree]
    exact compile_unitLower rank a.slot (a.ordered hfree) code (addressMatrix a.change)
      (a.lower hfree) (a.diagonal hfree) _ (fun f => (ht f).forward) fun i j f =>
        (hC _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))).2 f
  · obtain ⟨M,hM,hc⟩ := hprog t
    have H : M = fun f => addressMatrix (F f) := funext fun f => (hM f).unique (ht f).forward
    simpa only [H,Piece.price,ite_eq_right hfree,Fintype.card_fin] using
      hc a.slot a.slot.injective rank hrank

namespace Runs

variable {b : ℕ} {k l : ℕ} {P Q : (f : ℕ) → Duplex J (Tower b f) ≃ₗ[Tower b f] Duplex J (Tower b f)}

omit [Fintype J] in
theorem refl : Runs (b := b) rank 0 (fun _ => .refl _ _) := ⟨[],by simp,by simp,by simp⟩

omit [Fintype J] in
theorem trans (hp : Runs rank k P) (hq : Runs rank l Q) :
    Runs rank (k+l) (fun f => (P f).trans (Q f)) := by
  obtain ⟨p,hp,cp,ep⟩ := hp
  obtain ⟨q,hq,cq,eq⟩ := hq
  exact ⟨p++q,fun u hu => (List.mem_append.mp hu).elim (hp u) (hq u),
    by simpa using Nat.add_le_add cp cq,by simp [ep,eq]⟩

omit [Fintype J] in
theorem symm (hP : Runs rank k P) : Runs rank k (fun f => (P f).symm) := by
  obtain ⟨p,hp,cp,ep⟩ := hP
  refine ⟨p.reverse.map Lag.rewind,fun op hop => ?_,?_,fun f x => ?_⟩
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hop
    exact Lag.rewind_legal _ u (hp u (List.mem_reverse.mp hu))
  · have H : Lag.prices ∘ (Lag.rewind (J := J) (p := b)) = Lag.prices := by
      funext op; cases op <;> rfl
    simpa only [List.map_map,H,List.map_reverse,List.sum_reverse] using cp
  · have H := Lag.backlist f ((P f).symm x) p rank hp
    simpa [ep] using H

end Runs

namespace Word

noncomputable def atoms (w : Word J rank) : Finset (Piece J rank) := by
  classical
  exact match w with
  | .idle => ∅
  | .atom p => {p}
  | .seq u v => u.atoms ∪ v.atoms
  | .symm u => u.atoms

theorem by_atoms {b : ℕ} (w : Word J rank)
    (h : ∀ a ∈ w.atoms, ∃ E : (f : ℕ) → Duplex J (Tower b f) ≃ₗ[Tower b f] Duplex J (Tower b f),
      (∀ f, AddressToken (coordinateAddress a.address) (coordinateAddress (E f))) ∧ Runs rank a.price E) :
    ∃ E : (f : ℕ) → Duplex J (Tower b f) ≃ₗ[Tower b f] Duplex J (Tower b f),
      (∀ f, AddressToken (coordinateAddress w.address) (coordinateAddress (E f))) ∧ Runs rank w.price E := by
  classical
  induction w with
  | idle =>
    refine ⟨_,fun f => ?_,Runs.refl⟩
    have h₀ {R : Type} [CommRing R] :
        coordinateAddress (.refl R (Duplex J R)) = .refl R _ := by
      apply LinearEquiv.ext
      intro x
      simp [coordinateAddress]
    simpa only [address,h₀] using (AddressToken.refl (I := Spot J) (R := Tower b f))
  | atom a => exact h a (by simp [atoms])
  | seq u v ih jh =>
    obtain ⟨F,hF,pF⟩ := ih (fun a ha => h a (Finset.mem_union_left _ ha))
    obtain ⟨G,hG,pG⟩ := jh (fun a ha => h a (Finset.mem_union_right _ ha))
    exact ⟨_,fun f => by simpa only [address,coordinateAddress_trans] using (hF f).trans (hG f),pF.trans pG⟩
  | symm u ih =>
    obtain ⟨F,hF,pF⟩ := ih h
    exact ⟨_,fun f => by simpa only [address,coordinateAddress_symm] using (hF f).symm,pF.symm⟩

end Word

/-- All words in a fixed routing stage have one common prime and issue one
width-independent instruction list each. Their specialized address maps
respect all equalities of the original rational changes. -/
theorem compile_words {T : Type*} [Fintype T] (w : T → Word J rank)
    (hrank : Function.Injective rank) (W : ℕ) (extra : Finset ℚ) :
    ∃ b, b.Prime ∧ W < b ∧ ∃ code : ℚ → Pinpoint b,
      (∀ q ∈ extra, (code q = none ↔ q = 0) ∧ ∀ f, Token q ((code q).stamp f)) ∧
      ∀ t, ∃ E : (f : ℕ) → Duplex J (Tower b f) ≃ₗ[Tower b f] Duplex J (Tower b f),
        (∀ f, AddressToken (coordinateAddress (w t).address) (coordinateAddress (E f))) ∧
        Runs rank (w t).price E := by
  classical
  let catalog := Finset.univ.biUnion fun t => (w t).atoms
  obtain ⟨b,hb,hW,code,hcode,hp⟩ := compile_pieces (fun x : catalog => x.val) hrank W extra
  refine ⟨b,hb,hW,code,hcode,fun t => (w t).by_atoms fun a ha =>
    hp ⟨a,Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,ha⟩⟩⟩

end Interchange.Support

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeCompiledAtlas
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous physical specialization of a rectangle atlas

The catalog includes both labels at every query, including labels absent from
the chosen rank minor. Commutativity of the rational endpoint diagrams thus
survives a single common specialization. Forward and backward directions use
the same stored finite instruction lists.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.RectangleAtlas

open IntegerMultiplication.Port StageLedger StageRoute InterchangeStageLift Support

variable {L B H : Type} {r : B → Rectangle L} {a m b : ℕ}

noncomputable abbrev Chart (r : B → Rectangle L) (m : ℕ) :=
  (Bool × Fin m × L) ⊕ (Fin m × B) ⊕ ((s : Bool) × Endpoint r s) ⊕
    (Fin m × ((s : Bool) × Endpoint r s))

namespace Chart

noncomputable def label (s : Bool) (j : Fin m) (v : L) : Chart r m := .inl (s,j,v)
noncomputable def common (j : Fin m) (t : B) : Chart r m := .inr (.inl (j,t))
noncomputable def prepare {s : Bool} (u : Endpoint r s) : Chart r m := .inr (.inr (.inl ⟨s,u⟩))
noncomputable def localMap {s : Bool} (j : Fin m) (u : Endpoint r s) : Chart r m := .inr (.inr (.inr (j,⟨s,u⟩)))

noncomputable def word (A : RectangleAtlas r a) : Chart r m → Support.Word (Fin (a+m+a)) Fin.val
  | .inl (s,j,v) => A.labelWord s j v
  | .inr (.inl (j,t)) => A.commonWord j t
  | .inr (.inr (.inl ⟨_,u⟩)) => A.prepareWord m u
  | .inr (.inr (.inr (j,⟨_,u⟩))) => A.localWord j u

end Chart

structure Frame (A : RectangleAtlas r a) (m b : ℕ) where
  chart : (c : Chart r m) → (f : ℕ) →
    Duplex (Fin (a+m+a)) (Tower b f) ≃ₗ[Tower b f] Duplex (Fin (a+m+a)) (Tower b f)
  token : ∀ c f, AddressToken (coordinateAddress (Chart.word A c).address) (coordinateAddress (chart c f))
  runs : ∀ c, Runs Fin.val (Chart.word A c).price (chart c)

/-- One prime and instruction catalog for the entire atlas, independently of
the recursive width or a subsequent selection of rank rows and columns. -/
theorem compile_frame [DecidableEq L] [Fintype L] [Fintype B] (A : RectangleAtlas r a)
    (m W : ℕ) (extra : Finset ℚ) :
    ∃ b, b.Prime ∧ W < b ∧ ∃ code : ℚ → Pinpoint b,
      (∀ q ∈ extra, (code q = none ↔ q = 0) ∧ ∀ f, Token q ((code q).stamp f)) ∧
      Nonempty (Frame A m b) := by
  classical
  obtain ⟨b,hb,hW,code,hcode,h⟩ := compile_words (Chart.word A (m := m)) Fin.val_injective W extra
  choose E ht hr using h
  exact ⟨b,hb,hW,code,hcode,⟨⟨E,ht,hr⟩⟩⟩

namespace Frame

variable {A : RectangleAtlas r a} (g : Frame A m b)

theorem triangle (s : Bool) (j : Fin m) (u : Endpoint r s) (f : ℕ) :
    (g.chart (Chart.prepare u) f).trans ((g.chart (Chart.localMap j u) f).trans
      (g.chart (Chart.common j u.2) f)) = g.chart (Chart.label s j u.1) f := by
  apply coordinateAddress_injective
  have eqR : (Chart.word A (Chart.prepare (m:=m) u)).address.trans
      ((Chart.word A (Chart.localMap j u)).address.trans (Chart.word A (Chart.common j u.2)).address) =
      (Chart.word A (Chart.label s j u.1)).address := by
    apply LinearEquiv.toEquiv_injective
    change ((A.prepareWord m u).address.toEquiv).trans
      (((A.localWord j u).address.toEquiv).trans (A.commonWord j u.2).address.toEquiv) =
        (A.labelWord s j u.1).address.toEquiv
    simpa only [prepareWord_address,localWord_address,commonWord_address] using
      (A.physical_triangle j u).trans (A.labelWord_address s j u.1).symm
  have h := (g.token (Chart.prepare u) f).trans ((g.token (Chart.localMap j u) f).trans (g.token (Chart.common j u.2) f))
  simp only [coordinateAddress_trans,eqR] at h
  exact h.unique (g.token _ f)

/-- The atlas as actual permutations of the full prime-power field arrays. -/
noncomputable def layout (f : ℕ) : Layout r (Fin m) (Duplex (Fin (a+m+a)) (Tower b f)) where
  S j v := (g.chart (Chart.label false j v) f).toEquiv
  T j v := (g.chart (Chart.label true j v) f).toEquiv
  C j t := (g.chart (Chart.common j t) f).toEquiv
  prepareSrc u := (g.chart (Chart.prepare u) f).toEquiv
  prepareDst u := (g.chart (Chart.prepare u) f).toEquiv
  localSrc j u := (g.chart (Chart.localMap j u) f).toEquiv
  localDst j u := (g.chart (Chart.localMap j u) f).toEquiv
  source_triangle j u := congrArg LinearEquiv.toEquiv (g.triangle false j u f)
  target_triangle j u := congrArg LinearEquiv.toEquiv (g.triangle true j u f)

/-- Specializing the atlas preserves the exact one-pair pivot at every
diagonal label, including all unselected reserve and main fields. -/
theorem layout_diagonal (j : Fin m) (v : L) (f : ℕ) :
    ((g.layout f).S j v).trans ((g.layout f).T j v).symm =
      perm (querySlots a j) (querySwap a (Tower b f)) := by
  let F := (A.labelWord false j v).address.trans (A.labelWord true j v).address.symm
  let G := (g.chart (Chart.label false j v) f).trans (g.chart (Chart.label true j v) f).symm
  apply specialize_mainSwap a j F G
  · exact A.physical_diagonal j v
  · simpa only [coordinateAddress_trans,coordinateAddress_symm,F,G,Chart.word,Chart.label] using
      (g.token (Chart.label false j v) f).trans (g.token (Chart.label true j v) f).symm

open IntegerMultiplication.Loom IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic NearSquareRoot.InterchangeSlots

end Frame

end Interchange.RectangleAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStagePhysicalCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recursive price of the concrete Hamming address instructions

The price is evaluated on the literal stage script. Preparations are charged
once per incident copy and each triangular query instruction costs zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open StageRoute StageLedger Filter

/-- Exact support sizes of the four paid conversions give the factored finite
stage bound, for any layout atlas and any choices of selected rows and columns. -/
theorem RectangleAtlas.stage_cost_le {a m inc : ℕ} {L B H : Type} [DecidableEq L]
    [Fintype L] [Fintype B] [Fintype H] {r : B → Rectangle L} (atlas : RectangleAtlas r a)
    (I J : H → L) (Row : Type) [Fintype Row] {K E : Type} [Field K] [AddCommGroup E]
    [Module K E] (M : Matrix H H K) (A₀ : E →+ E) (A : Fin m → E →+ E)
    (hinc : ∀ side v, Fintype.card (Incident r side v) ≤ inc) :
    Fintype.card Row * StageScript.cost (fun u => (atlas.routeWord u).price)
      (stage r I J M A₀ A) ≤ 2*(54*(a+2))*Fintype.card Row*(1+inc)*(Fintype.card L+m*Fintype.card H) := by
  simpa only [Fintype.card_fin] using scalar_stage_cost_le Row M A₀ A
    (fun u => (atlas.routeWord u).price) (atlas.routeWord_price_idle I J)
    (atlas.routeWord_price_align I J) (atlas.routeWord_price_unalign I J)
    (fun _ => atlas.routeWord_price_le _) (fun _ => atlas.routeWord_price_le _)
    (fun _ _ => atlas.routeWord_price_le _) (fun _ _ => atlas.routeWord_price_le _) hinc

/-- The finite stage bound uses the same integer `batchCalls` as the reserve
contraction theorem. It holds for every dyadic alphabet, so the alphabet can
be chosen jointly for the recursive price and the physical address length. -/
theorem hamming_cost_le_batchCalls (p k m : ℕ) [Fact p.Prime] {E : Type}
    [AddCommGroup E] [Module (ZMod p) E] :
    let q := 2^k
    let N := Fintype.card (Label p q)
    let rank := (hammingLabelMatrix p q).rank
    let a := (2*p-1)*Fintype.card (Word p q)
    let r := hammingRectangle (p := p) (k := k) (hp := (Fact.out : p.Prime).pos)
    let stages := 4*SwapRepair.order m
    let R := independentRows m
    ∀ (atlas : RectangleAtlas r a) (I J : Fin rank → Label p q)
      (M : Matrix (Fin rank) (Fin rank) (ZMod p)) (A₀ : Fin stages → E →+ E)
      (A : Fin stages → Fin m → E →+ E),
      (∑ s, R * StageScript.cost (fun u => (atlas.routeWord u).price) (stage r I J M (A₀ s) (A s))) +
        4*m*correctedRows m*N ≤ batchCalls p k m 108 := by
  intro q N rank a r stages R atlas I J M A₀ A
  have hD : 2*(54*(a+2)) = 108*Fintype.card (GramIndex (2*p-1) (Word p q)) := by
    rw [card_gramIndex]
    dsimp only [a]
    omega
  let inc := labelIncidence p k (Fact.out : p.Prime).pos
  have hstage (s : Fin stages) := atlas.stage_cost_le I J (Fin R) M (A₀ s) (A s)
    (hamming_incident_le p k (Fact.out : p.Prime).pos)
  simp only [Fintype.card_fin,hD] at hstage
  dsimp only [batchCalls]
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _s : Fin stages, 108*Fintype.card (GramIndex (2*p-1) (Word p q))*R*(1+inc)*
          (N+m*rank) := Finset.sum_le_sum fun s _ => hstage s
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] <;> ring

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeContractedFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Lower.flatMap_mulVec _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Lower.flattenMatrix_mulVec _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Lower.flattenMatrix_pow_mulVec _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Lower.flatten_unflatten _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.SwapRepair.ROMCheck.scalarMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A single physical atlas and radix satisfying the recursion contraction

The last group of radix digits can be incomplete. Choosing the common
specialization prime larger than the number of independent label rows makes
its padding affordable in the same inequality as the occupied reserve.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Filter OAI.LinearAlgebra.FiniteFourier IntegerMultiplication.Port

/-- One choice supplies the source and destination Gram diagrams, a legal
P192 instruction catalog for every prime-power width, and contraction of the
actual packed request budget. The prime may also specialize any given finite
catalog of extra rational coefficients. -/
theorem exists_contracted_frame {α γ : ℝ} (hγ : 1/2 < γ) (ha : γ < α) :
    ∃ p : ℕ, ∃ hp : Fact p.Prime, 2 < p ∧ ∀ᶠ m : ℕ in atTop, ∃ k : ℕ,
      let q := 2^k
      let a := (2*p-1)*Fintype.card (Word p q)
      let W := independentRows m * Fintype.card (Label p q)
      let r := hammingRectangle (p:=p) (k:=k) (hp:=hp.out.pos)
      ∃ atlas : RectangleAtlas r a, ∀ (threshold : ℕ) (extra : Finset ℚ),
        ∃ b : ℕ, b.Prime ∧ max threshold W < b ∧ ∃ code : ℚ → Pinpoint b,
          (∀ x ∈ extra, (code x = none ↔ x = 0) ∧ ∀ f, Token x ((code x).stamp f)) ∧
          Nonempty (RectangleAtlas.Frame atlas m b) ∧
          let packed := @batchCalls p k m 108 hp * BatchRows.groups b W
          (packed : ℝ)/b < 2*(m : ℝ)^γ ∧ (packed : ℝ)/b + 2*a < (m : ℝ)^α := by
  obtain ⟨p,hp,hodd,hbatch⟩ := exists_contracted_batch hγ ha 108
  let := hp
  refine ⟨p,hp,hodd,?_⟩
  filter_upwards [hbatch,eventually_gt_atTop (0:ℕ)] with m hm hmpos
  obtain ⟨k,hcost,hspace⟩ := hm
  let q := 2^k
  let a := (2*p-1)*Fintype.card (Word p q)
  let W := independentRows m * Fintype.card (Label p q)
  have hW : 0 < W := by
    apply Nat.mul_pos
    · simp only [independentRows,componentWidth,SwapRepair.width,SwapRepair.BasisIndex,
        primePredictorRows,Fintype.card_fin,countPencilOrder]
      positivity
    · apply Fintype.card_pos_iff.mpr
      exact ⟨fun _ _ => ⟨0, by dsimp [q] <;> positivity⟩⟩
  obtain ⟨atlas⟩ := hamming_atlas p k hp.out.pos
  refine ⟨k,atlas,?_⟩
  intro threshold extra
  obtain ⟨b,hb,hlarge,code,hcode,hframe⟩ := atlas.compile_frame m (max threshold W) extra
  refine ⟨b,hb,hlarge,code,hcode,hframe,?_⟩
  have h₁ := packed_price_lt hW ((le_max_right threshold W).trans_lt hlarge) hmpos
    (ncall := batchCalls p k m 108) (γ:=γ) (by simpa only [W,Nat.cast_mul] using hcost)
  refine ⟨h₁, (add_lt_add_left h₁ _).trans ?_⟩
  simpa only [Word,Fintype.card_fun,Fintype.card_fin] using hspace

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeConfiguredBatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instPrimeSpectrumOrthogonalNumber _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed control data and recursive cost of a Hamming interchange node

A single choice of rank minor, finite pencil, repair table and address atlas
serves every native input width. The stage price is computed on the actual
packed ground-field program and counts every independent basis component.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open OAI.LinearAlgebra.FiniteFourier Matrix StageRoute

noncomputable abbrev nodeRectangles (p k : ℕ) [Fact p.Prime] :=
  hammingRectangle (p:=p) (k:=k) (hp:=(Fact.out : p.Prime).pos)

/-- All the algebraic and finite table decisions needed by the predictor and
the repair step. -/
structure StageKernel (p k m : ℕ) [Fact p.Prime] where
  source : HammingRank p k → HammingLabels p k
  target : HammingRank p k → HammingLabels p k
  source_injective : Function.Injective source
  target_injective : Function.Injective target
  matrix : Matrix (HammingRank p k) (HammingRank p k) (ZMod p)
  factor : (rectangleMatrix (K:=ZMod p) (nodeRectangles p k)).submatrix id target * matrix *
    (rectangleMatrix (nodeRectangles p k)).submatrix source id = rectangleMatrix (nodeRectangles p k)
  env : SwapRepair.Environment (ZMod p) m
  table : SwapRepair.Table (ZMod p) m
  correct : ∀ (C : Type) [LinearOrder C]
    (x : Fin (SwapRepair.width m) → SwapSpectrum.Row (Fin m) C (SwapRepair.Coeff (ZMod p) m)) i a,
    SwapRepair.run env table x i a = x i (SwapRepair.swapAll a)

namespace StageKernel

variable {p k m : ℕ} [Fact p.Prime]

theorem exists_kernel (p k m : ℕ) [Fact p.Prime] (hp : 2 < p) (hm : 2 ≤ m) :
    Nonempty (StageKernel p k m) := by
  let R := hammingLabelMatrix p (2^k)
  obtain ⟨I,J,hi,hj,_,hf⟩ := exists_skeleton R
  have odd := (Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)
  have h2 : IsUnit (2 : ZMod p) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 p).mpr odd.coprime_two_left
  obtain ⟨env⟩ := SwapRepair.exists_environment (ZMod p) h2 m
  obtain ⟨T,hT⟩ := SwapRepair.exists_table hm env
  refine ⟨⟨I,J,hi,hj,(R.submatrix I J)⁻¹,?_,env,T,hT⟩⟩
  unfold nodeRectangles
  rw [rectangleMatrix_hammingRectangle]
  exact hf

noncomputable abbrev program (K : StageKernel p k m) := PackedPencil.program (nodeRectangles p k)
  K.source K.target K.matrix K.env

/-- Four complete predictors followed by the forward and backward passes on
the two sets of check rows. -/
noncomputable def calls (K : StageKernel p k m)
    (A : RectangleAtlas (nodeRectangles p k) (hammingReserve p k)) : ℕ :=
  (4*SwapRepair.order m) *
    (Fintype.card (PackedPencil.Index m) * StageScript.cost (fun v => (A.routeWord v).price) K.program) +
    4*m*correctedRows m*Fintype.card (HammingLabels p k)

theorem calls_le_batchCalls (K : StageKernel p k m)
    (A : RectangleAtlas (nodeRectangles p k) (hammingReserve p k)) :
    K.calls A ≤ batchCalls p k m 108 := by
  let T := 4*SwapRepair.order m
  let M₀ := PackedPencil.mixer K.env.pencil.A₀
  let Mj := fun j => PackedPencil.mixer (fun β => K.env.pencil.A β j 1)
  have h := hamming_cost_le_batchCalls p k m A K.source K.target K.matrix
    (fun _ : Fin T => M₀) (fun _ : Fin T => Mj)
  have hcard : Fintype.card (PackedPencil.Index m) = independentRows m := by
    simp only [PackedPencil.Index,independentRows,componentWidth,Fintype.card_prod,Fintype.card_fin]
  simpa only [calls,hcard,program,PackedPencil.program,T,M₀,Mj,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h

end StageKernel

open Filter IntegerMultiplication.Port

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTRouting
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordered physical address changes of both CRT stream passes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code DigitPacking FixedPoint

noncomputable section

variable {n : ℕ} (h : Directory n)

noncomputable def outcome (inv : Bool) (v : Array n) : Array n :=
  bif inv then afterInverseCRT h v else route h v

noncomputable def destination (inv : Bool) : Equiv.Perm (Fin (capacity n)) :=
  let := BoxFin.modulus_neZero h
  bif inv then (BoxFin.crtSlotPerm h).symm else BoxFin.crtSlotPerm h

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTStages
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed table stages rendered in the original Dusk record order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code DigitPacking FixedPoint

noncomputable section

variable {n : ℕ} (h : Directory n)

noncomputable def packing (s : Switch n) : Fin (capacity n) ≃ Packed n s :=
  letI := BoxFin.modulus_neZero h
  (index h).symm.trans (CRTTable.packAddress _ _ (fits h) s.1.val)

noncomputable def packedSlot (inv : Bool) (s : Switch n) : Equiv.Perm (Packed n s) :=
  letI := BoxFin.modulus_neZero h
  Benes.packedStage _ (CRTTable.packedTables _ _ (fits h) s.1.val inv) s.2

noncomputable def pack (s : Switch n) (r : Array n) : Packed n s → Record (addressBits n) :=
  r ∘ (packing h s).symm

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framed execution of a prefix-table pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code

noncomputable def extendTable {w : ℕ} (f : ℕ) (s t : List (Dusk.Grain w)) : List (Dusk.Grain w) :=
  PhaseStream.extend (fun x y => Grid.launch (x, tally f, Dusk.mark y)) s t

@[simp] theorem extendTable_length {w : ℕ} (f : ℕ) (s t : List (Dusk.Grain w)) :
    (extendTable f s t).length = s.length * t.length := PhaseStream.length_extend ..

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical execution of the full chronological transform

The same finite layer command consumes each short ticket on the forest tape.
Only one record bank and the unprocessed part of the ticket list remain live.
The length ruler is present at every boundary.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code Space FixedCandidate ProductRecovery DigitPacking
open FixedPoint FixedLayerTickets ShortFourier.BatchWord

noncomputable section

variable {n : ℕ} (h : Directory n)

noncomputable def steps (F : Program h) : ℕ :=
  letI := BoxFin.modulus_neZero h
  F.count

/-- The tape array after j completed rows, in the original packed address numbering. -/
noncomputable def stateAfter (F : Program h) (v : Array n) (j : ℕ) : Array n :=
  letI := BoxFin.modulus_neZero h
  F.run (v ∘ index h) j ∘ (index h).symm

theorem prefix_zero (F : Program h) (v : Array n) : stateAfter h F v 0 = v := by
  funext i
  simp [stateAfter, Layers.run]

theorem prefix_comp_index (F : Program h) (v : Array n) (j : ℕ) :
    letI := BoxFin.modulus_neZero h
    stateAfter h F v j ∘ index h = F.run (v ∘ index h) j := by
  funext i
  simp [stateAfter]

/-- Action of one stage on an already packed array. -/
noncomputable def nextArray (F : Program h) (j : ℕ) (v : Array n) : Array n :=
  letI := BoxFin.modulus_neZero h
  F.apply j (v ∘ index h) ∘ (index h).symm

theorem prefix_succ (F : Program h) (v : Array n) (j : ℕ) :
    nextArray h F j (stateAfter h F v j) = stateAfter h F v (j+1) := by
  let _ := BoxFin.modulus_neZero h
  rw [nextArray, prefix_comp_index]
  rfl

theorem prefix_working (F : Program h) (hk : 1 ≤ addressBits n) (v : Array n)
    (hadm : Admissible h v)
    (correct : ForwardOK h F ∨ InverseOK h F) {j : ℕ} (hj : j ≤ steps h F) :
    working h (stateAfter h F v j) := by
  let _ := BoxFin.modulus_neZero h
  unfold working
  rw [prefix_comp_index]
  cases correct with
  | inl hF => exact prefix_workingRange F hF hk _ hadm hj
  | inr hF => exact prefix_workingRange F hF hk _ hadm hj

variable {I : Type} (n : I → ℕ) (hv : ∀ i, Directory (n i)) (dir : I → Bool)

/-- The direct-order position is used by all physical row subroutines, even
though the machine traverses the word in reverse. -/
noncomputable def rowKey (i : I) : Key := (dir i,tally (addressBits (n i)))

structure RowInput where
  instanceIndex : I
  position : Fin (directedPlan (rowKey n dir instanceIndex)).length
  payload : Array (n instanceIndex)
  inRange : working (hv instanceIndex) payload

noncomputable def RowInput.ticket (e : RowInput n hv dir) : Ticket :=
  header (rowKey n dir e.instanceIndex,tally e.position.val)

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One prepared forest of bounded physical CRT switch calls -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code Space FixedPoint DigitPacking

/-- The short per-stage header carries the original box, level, direction and Beneš phase. -/
noncomputable def seed (inv : Bool) {n : ℕ} (s : Switch n) : CRTTable.HeaderSeed :=
  ((s.2.1,tally s.2.2),inv,tally s.1.val,BoxProgram.encoded (tally (addressBits n)))

end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeMachine
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A compiled recursive Walsh piece on the actual ordered records

The only external array operation is an ordinal same-column XOR permutation.
The template's dyadic arithmetic, scan order, batch split and merge, terminal
four-point transform, compact child geometry, and recursive calls are realized
by fixed stack commands. The child-time coefficient is exactly `p.calls`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code Space KernelPass PhysicalWalsh PhysicalWalshContext

/-- Peak local workspace, including the compact descriptor carried by an
arithmetic or permutation leaf. -/
noncomputable def nodeArena (a W d : ℕ) (s : Shape) := max (allowance (a+1) d s)
  (routeArena (coords a W) Shape.w (Header.wire (a+1)) s)

/-- A packed interchange can take more steps than its visited workspace. -/
noncomputable def nodeScan (a W d : ℕ) (extra : Shape → ℕ) (s : Shape) := nodeArena a W d s + extra s

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeRouteIO
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A packed column gate on a compact descriptor and one flat array

The permutation sees a single ordered list of complete records. The Walsh
caller retains its own header and restores the singleton bank on return.
When both column indices coincide the caller simply returns its input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode
open IntegerMultiplication Code Space PhysicalWalsh

@[simp] theorem xorIndex_diag (a : ℕ) (i : Fin (a+1)) (s : Shape) (n : ℕ) :
    xorIndex a (i,i) s n = n := by
  let h := (a+1)^(s.level-1)
  let D := 2^((a+1)*(2*h))
  have Dpos : 0 < D := pow_pos (by decide) _
  have e : KernelPass.xorColumn (i,i) ∘ KernelScaleLayout.coord a h s.suff n =
      KernelScaleLayout.coord a h s.suff n := by funext j k b; simp [KernelPass.xorColumn]
  have r := KernelScaleLayout.rank_address (a:=a) (h:=h) (⟨(n/s.suff)%D,Nat.mod_lt _ Dpos⟩ : Fin D)
  change (n/s.suff/D*D+(KernelScaleLayout.rank (KernelPass.xorColumn _ ∘ KernelScaleLayout.coord a h s.suff n)).val)*s.suff+n%s.suff = n
  rw [e]
  change (n/s.suff/D*D+(KernelScaleLayout.rank (KernelScaleLayout.address a h ((n/s.suff)%D))).val)*s.suff+n%s.suff = n
  rw [congrArg Fin.val r]
  rw [Nat.div_add_mod', Nat.div_add_mod']

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryStages
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Partial aligned XOR on the physical lane during the elementary sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ElementarySweep

open PhysicalWalsh
open ElementarySchedule (slotWidth)

noncomputable def address {a : ℕ} (src dst : Fin (a+1)) (s : Shape) (j n : ℕ) :=
  let L := slotWidth (a+1) s
  XorBits.window (XorBits.offset L src) (XorBits.offset L dst) j (n/s.suff)*s.suff+n%s.suff

@[simp] theorem address_zero {a : ℕ} (src dst : Fin (a+1)) (s : Shape) (n : ℕ) :
    address src dst s 0 n = n := by simp [address,Nat.div_add_mod']

end PhysicalWalshNode.ElementarySweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTBatchKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One physical sparse batch on the original padded CRT array -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTKernel

open IntegerMultiplication Code Adic Strip Loom Dims Staff
open NearSquareRoot.Space Controlled Controlled.PermutationLayout CRTTable

noncomputable section

namespace Batch
noncomputable abbrev view (p : Batch) : Block 2 p.k ≃ p.Address := Native.view p.valid
noncomputable abbrev action (p : Batch) : Equiv.Perm p.Address :=
  Native.subbatch p.valid p.j p.which p.batch p.side p.inv

end Batch

variable {X : Type} (p : X → Batch) {U : X → Type} (u : (x : X) → Series (U x))
    (f : (x : X) → (p x).Address → U x → Bead)

noncomputable def array : X → Tree :=
  cloth (fun x => line 2 (p x).k) u (fun x a => f x ((p x).view a))

noncomputable def result : X → Tree :=
  cloth (fun x => line 2 (p x).k) u (fun x a => Benes.scatter (p x).action (f x) ((p x).view a))

end
end FixedCandidate.CRTKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTBatchEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective physical batch composition for an actual CRT seed -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTKernel

open IntegerMultiplication Code Adic Strip Loom Dims Staff
open NearSquareRoot.Space Controlled Controlled.PermutationLayout CRTTable EffectiveBoundedTask

noncomputable section

variable {X : Type} (p : X → Batch) {U : X → Type} (u : (x : X) → Series (U x))
    (f : (x : X) → (p x).Address → U x → Bead)

noncomputable abbrev data (x : X) (a : Block 2 (p x).k) := f x ((p x).view a)

noncomputable abbrev file (v : (x : X) → Block 2 (p x).k → U x → Bead) : X → Tree :=
  cloth (fun x => line 2 (p x).k) u v

end
end FixedCandidate.CRTKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOddCoordinates
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinal coordinates of the physical odd Walsh pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Odd

open IntegerMultiplication FixedPoint ButterflyTask FlatWalshNode
variable {k : ℕ}

/-- Return both normalized branches to their original flat slots. -/
noncomputable def output (hk : 1 ≤ k) (x : Fin (2^k) → Record k) : Fin (2^k) → Record k :=
  arrayOutput (x ∘ pack hk) ∘ (pack hk).symm

end PhysicalWalsh.Odd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOdd
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conditional normalized butterfly on the terminal selected bit

After truncating the padded spectator rows, the last selected bit is the
low bit of the ordered record stream. The controller reads the parity of
the selected width from its unary tally and forwards the precision ruler to
the normalized butterfly precisely on the odd branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Odd

open IntegerMultiplication Code Space FixedPoint Matrix

noncomputable def words {k : ℕ} (x : Fin (2^k) → Record k) : List Dusk.Pair :=
  (List.ofFn x).map Dusk.mark

variable {I : Type} (k s : I → ℕ) (sel : ∀ i, s i ≤ k i)
  (x y : (i : I) → Fin (2^k i) → Record (k i))


/-- Return the original records or the normalized adjacent-pair result, as
selected by the low bit of the unary width. -/
noncomputable def finish {k : ℕ} (s : ℕ) (x : Fin (2^k) → Record k) :=
  if h : 1 ≤ k ∧ s%2 = 1 then output h.1 x else x

end PhysicalWalsh.Odd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGrouped
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # End-to-end ordered selected-Walsh traversal

A compact `(k,s)` control word and the original records enter the program.
It emits the grid width, pads spectator rows, executes the even pieces, removes
padding, and conditionally computes the normalized final one-bit butterfly.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space FixedPoint KernelPass

variable {a W : ℕ} (hw : 0<W) (p : Plan (a+1) W W)

/-- Rounded result on the original finite record space. -/
noncomputable def result (k s : ℕ) (x : ℕ → Record k) : Fin (2^k) → Record k :=
  let b := root k s x
  Odd.finish s (fun j => b.stage hw p (b.pieces (a:=a) hw).length j.val)

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conjugating the physical grouped Walsh pass by bit-position routing

The input controller supplies both orientations of the compact routing table.
The return table is parked throughout the forward routing and the grouped
Walsh pass. All three commands share the ordered-list record encoding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code Space FixedPoint Controlled.Reflections

variable {I : Type}

noncomputable abbrev Header := (Tally × Tally) × Table × Table

noncomputable abbrev R := List Dusk.Pair

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPositionCloth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered fixed-point records in the native position permuter

Each record travels as one film containing both component words. Their equal
lengths let the receiver retrieve the split point by halving the film's ruler.
The native permutation therefore requires one linear conversion at either end.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.PositionCloth

open IntegerMultiplication Code Adic Packed Strip Loom FixedPoint Space
open Controlled Controlled.PositionProgram Controlled.Reflections
noncomputable section

/-- Recover the two component words from a film with equal-length halves. -/
noncomputable def untie (l : Dusk.Film) : Dusk.Pair := cutLists ((Carry.half (ruler l)).1,l.map notify)

@[simp] theorem untie_mark {w : ℕ} (x : Dusk.Grain w) : untie (Dusk.tie (Dusk.mark x)) = Dusk.mark x := by
  have half : (Carry.half (ruler (Dusk.tie (Dusk.mark x)))).1 = ruler (Dusk.mark x).1 := by
    rw [Carry.half_v,ruler_length,Dusk.film]
    change tally (2*(w+1)/2) = ruler (Dusk.mark x).1
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    convert recover_tally (ruler (Dusk.mark x).1) using 2
    all_goals try with_reducible_and_instances rfl
    simp [Dusk.mark]
  unfold untie
  rw [half]
  exact Dusk.tied (Dusk.mark x) (Dusk.mark x) rfl

end
end PhysicalWalsh.PositionCloth

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTCloth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged conversion of arbitrary CRT record arrays to and from physical bit rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code FixedPoint DigitPacking Space Adic Packed Loom Strip Controlled
open PhysicalWalsh.PositionCloth

noncomputable section

variable {I H : Type} [Codec H] (n : I → ℕ)

noncomputable def packFilm (p : H × Tally × List Dusk.Pair) := (p.2.1,p.1,p.2.2.map Dusk.tie)

noncomputable def unpackFilm (p : Tally × List Dusk.Film) := (p.1,p.2.map untie)

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selecting active CRT targets by physical batch and switch depth -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTDispatch
open IntegerMultiplication Code Staff Strip Carry
open ShortFourier.BatchWord

noncomputable abbrev IDQuery := (Tally × Tally × Tally) × List Tally

noncomputable def selected (p : IDQuery × Tally) : Bool :=
  let q := p.1
  decide (p.2.length / q.1.1.length = q.1.2.1.length) &&
    decide (q.1.2.2.length < (Iter.pick [] (q.2,p.2)).length)

/-- Collect the active block indices from the global width, batch number,
local switch index and width directory, all given in unary. -/
noncomputable def activeIDs (q : IDQuery) : List Tally :=
  (((Iter.lineup (ruler q.2)).map fun i => (i,selected (q,i))).filter Prod.snd).map Prod.fst

theorem activeIDs_eq {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) :
    activeIDs ((tally k,tally β,tally step),List.ofFn fun i => tally (w i)) =
      (activeBlocks k β step w).map (fun i => tally i.val) := by
  let q : IDQuery := ((tally k,tally β,tally step),List.ofFn fun i => tally (w i))
  have line : Iter.lineup (ruler q.2) = (List.finRange d).map (fun i => tally i.val) := by
    rw [← recover_tally (ruler q.2),ruler_length]
    change Iter.lineup (tally (List.ofFn (fun i => tally (w i))).length) = _
    rw [List.length_ofFn,Iter.lined,List.ofFn_eq_map]
  change (((Iter.lineup (ruler q.2)).map _).filter _).map _ = _
  rw [line,List.map_map]
  change (((List.finRange d).map (fun i => (tally i.val, selected (q,tally i.val)))).filter Prod.snd).map Prod.fst = _
  rw [collect]
  simp only [q,selected,tally_length,Iter.entry,activeBlocks]

theorem activeIDs_ofFn {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) :
    activeIDs ((tally k,tally β,tally step),List.ofFn fun i => tally (w i)) =
      List.ofFn fun t => tally (selectBlock k β step w t).val := by
  conv_lhs => rw [activeIDs_eq, ← List.ofFn_get (activeBlocks k β step w),List.map_ofFn]
  rfl


end FixedCandidate.CRTDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTDirectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete physical batch directory generated from each CRT stage seed -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTDispatch
open IntegerMultiplication Code Staff Strip Carry Controlled CRTTable

/-- Read the actual address width by concatenating the unary axis width rulers. -/
noncomputable def bits (s : HeaderSeed) : Tally := (s.2.2.2.map Prod.fst).flatten

/-- Every target ordinal appears, even if its current Beneš stage is inactive. -/
noncomputable def widths (s : HeaderSeed) : List Tally := (stageHeader s).2.map (fun b => b.2.1)

noncomputable def batchN (s : HeaderSeed) := s.2.2.2.length ⌈/⌉ Cap (bits s).length

/-- Native input includes the reserve, guard, address width and actual list of
active target ordinals for this contiguous physical group. -/
noncomputable def issue (low : Tally → Tally) (p : HeaderSeed × Tally) : Native.Seed :=
  let k := bits p.1
  (p.1,(low k,tally (guardWidth k.length)),k,
    activeIDs ((tally (Cap k.length),p.2,p.1.1.2),widths p.1))

noncomputable def directory (low : Tally → Tally) (s : HeaderSeed) : List Native.Seed :=
  polyPush (issue low) (s,Iter.lineup (tally (batchN s)))

theorem directory_eq (low : Tally → Tally) (s : HeaderSeed) :
    directory low s = List.ofFn (fun i : Fin (batchN s) => issue low (s,tally i.val)) := by
  simp [directory,Iter.lined,polyPush,Function.comp_def]

theorem box_encoded (box : List (ℕ × ℕ)) :
    (box.map fun p => (tally p.1,tally p.2)) =
      (List.finRange box.length).map (descriptor (BoxFin.modulus box) (axisWidth box)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [descriptor,BoxFin.modulus,axisWidth]

variable {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box) {d : ℕ}
noncomputable abbrev row (side : Bool) (j : ℕ) (inv : Bool) (depth : ℕ) (box : List (ℕ × ℕ)) : HeaderSeed :=
  ((side,tally j),inv,tally depth,(List.finRange box.length).map (descriptor (BoxFin.modulus box) (axisWidth box)))

include hb in
theorem bits_row (side : Bool) (j : ℕ) (inv : Bool) (depth : ℕ) :
    bits (row side j inv depth box) = tally k := by
  rw [← recover_tally (bits _)]
  congr 1
  simp [bits,descriptor,Function.comp_def,List.length_flatten,← List.ofFn_eq_map,
    List.map_ofFn,List.sum_ofFn,Native.total hb]

include hb in
theorem batch_count (side inv : Bool) (depth j : ℕ) :
    batchN (row side j inv depth box) = batchCount box.length k 4 (CRTBudget.stride k) := by
  simp [batchN,bits_row hb,row,batchCount]

end FixedCandidate.CRTDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTDispatchCases
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coverage, size and effective native-seed bounds for active CRT batches -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTDispatch
open IntegerMultiplication Code Staff Strip Controlled CRTTable

noncomputable def low (t : Tally) : Tally := tally (t.length/16)

variable {box : List (ℕ × ℕ)} {k depth j β : ℕ}

theorem seed_eq_row {n : ℕ} (inv : Bool) (s : CRTStream.Switch n) :
    CRTStream.seed inv s = row s.2.1 s.2.2 inv s.1.val (FixedCandidate.box n) := by
  unfold CRTStream.seed row
  rw [BoxProgram.encoded,tally_length,box_encoded]

theorem countAt {n : ℕ} (h : Directory n) (inv : Bool) (s : CRTStream.Switch n) :
    batchN (CRTStream.seed inv s) = CRTBudget.batches (DigitPacking.addressBits n) := by
  rw [seed_eq_row,batch_count h]
  rfl

end FixedCandidate.CRTDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTHalfStageModel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape boundaries of the batches within one physical CRT half-stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Half
open IntegerMultiplication Code DigitPacking FixedPoint

noncomputable section

noncomputable def tables {u : ℕ} (h : Directory u) (inv : Bool) (s : Switch u) :=
  letI := BoxFin.modulus_neZero h
  CRTTable.packedTables _ _ (fits h) s.1.val inv

noncomputable def batch {u : ℕ} (h : Directory u) (inv : Bool) (s : Switch u) (β : ℕ) : Equiv.Perm (Packed u s) :=
  Benes.batchStage (which s) (widths s) (tables h inv s) s.2 β

end
end FixedCandidate.CRTStream.Half

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTKernelCases
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The single family of original coefficient arrays presented to native CRT kernels -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code Adic Strip Loom Space Controlled CRTTable DigitPacking FixedPoint
open CRTDispatch

noncomputable section

namespace Site

variable {ρ : ℝ} {inv : Bool} (x : Site ρ inv)

noncomputable def scattered := Benes.scatter x.actual.action x.values

noncomputable def modelList {w : ℕ} (p : CRTKernel.Batch) (v : p.Address → Dusk.Grain w) :=
  let idx := (flatAddress 2 p.k).symm.trans p.view
  List.ofFn fun t : Fin (2^p.k) => Dusk.tie (Dusk.mark (v (idx t)))

noncomputable def rankPack (p : CRTKernel.Batch) : Fin (2^p.k) ≃ p.Address :=
  (BoxFin.recordIndex p.valid).symm.trans (packAddress _ _ (Native.fitAxis p.valid) p.n)

theorem unflat (p : CRTKernel.Batch) (t : Fin (2^p.k)) :
    p.view ((flatAddress 2 p.k).symm t) = rankPack p t :=
  congrArg (rankPack p) ((flatAddress 2 p.k).apply_symm_apply t)

end Site
end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassGeometry
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelScaleLayout.address_rank _root_.OAI.Computability.NearSquareRoot.KernelScaleLayout.joinColumns_single _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The compiled binary rectangle pencil

The free and charged routes use the same archived transfer in physical
coordinates. Their signed weights cancel every cross-label route. On each
label the diagonal transfer is the binary quadratic query.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect.Binary

open OAI.LinearAlgebra.FiniteFourier BinaryQuery KernelNormalization
open scoped CyclotomicCode Classical BigOperators

noncomputable section

variable {L b : ℕ} {W : Type} [Fintype W] [DecidableEq W]
variable (S : System L b) (m : ℕ)

/-- Every label block carries the constant and quadratic-query row matrices. -/
theorem block_geometricPencil (B₀ : W → W → Coefficient) (B : Fin (m+1) → W → W → Coefficient)
    (h : ℕ) (w v : Label L b) (k l : W) :
    block (I := Label L b × W) (O := Label L b × W) (geometricPencil S m B₀ B) h (w,k) (v,l) =
      if w = v then value (B₀ k l) • (1 : Mat (Charged.Axes (m := m) S.geometry) h) +
        ∑ j, value (B j k l) • rationalLift (A := Charged.Axes (m := m) S.geometry) h (query (u := S.D-1) j) else 0 := by
  refine (block_pencil (freePlans S m) (chargedPlans S m) B₀ B (Charged.routed S.geometry m)
    (fun r => freeGeometry_factors S.geometry r (physical (m+1) (S.D-1)) (freeSupport S r).weight)
    (fun r => Charged.rectangleData_factors S.geometry m (chargedSupport S r))
    (weight_identity S) h w v k l).trans ?_
  by_cases e : w = v
  · subst v
    simp only [ite_true, if_true, Charged.routed]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun M => value (B j k l) • rationalLift h M)
      (BinaryQuery.transfer_self S.geometry j w)
  · simp [e]

end
end KernelPass.Rect.Binary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelFrequencyStage
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dyadic coefficients of the physical rectangle pencil

A bank has one independent rational row for each basis coordinate of each clock lane.
The same finite coefficient tables work at every address width and at every label.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect.Binary

open Matrix Plan KernelPassSaving
open scoped CyclotomicCode

variable {L b m N h : ℕ}

/-- Every physical address width and every label has the rational stage used
by the correction program. The spectral sign comes from the routed query. -/
theorem generatedStage_frequency (S : System L b) (hm : 2 ≤ m+1) (e : Label L b ≃ Fin N)
    (w : Label L b) (x : Bank (BinaryQuery.Arity (m+1) (S.D-1)) h (N * basisWidth (m+1)))
    (y : Addr (BinaryQuery.Arity (m+1) (S.D-1)) h) :
    labelSlice e w y ((generatedStage S hm e).applyAt h x) =
      stageMatrix hm (∑ t, BinaryQuery.test (m+1) (S.D-1) (y t)) *ᵥ labelSlice e w y x := by
  apply labelSlice_stage hm e _
    (fun k l => value (stageCoefficient hm none k l))
    (fun j k l => value (stageCoefficient hm (some j) k l))
    (fun _ y => ∑ t, BinaryQuery.test (m+1) (S.D-1) (y t))
    (fun j _ => rationalLift h (BinaryQuery.query (u := S.D-1) j))
  · exact block_geometricPencil S m _ _ h
  · exact fun j _ v z => BinaryQuery.rational_frequency j v z
  · exact fun t k l => (stageMatrix_entry hm t k l).symm

end KernelPass.Rect.Binary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelBinaryTemplate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed normalized binary Walsh templates with strict call savings

The retained program has literal finite dyadic tables and the same instructions
at every even child width. The rational finite-word checker makes the template
choice executable for rational exponents. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open BinaryQuery KernelPassSaving OAI.LinearAlgebra.FiniteFourier Rect.Binary
open scoped CyclotomicCode

/-- Compile the physical pencil and all independent repair rows to one plan.
Every call and each fixed signed table is part of the resulting syntax. -/
theorem compiled_system {L b m : ℕ} (S : System L b) (hm : 2 ≤ m) (hodd : m ≡ 1 [MOD 2]) :
    ∃ t : Plan (axes m S.D) (labels L b * expandedWidth m) (labels L b * expandedWidth m),
      Correct t ∧ ∃ stage, stage ≤ stageBound L b m S.D ∧ t.calls ≤ callBound L b m S.D stage := by
  cases m with
  | zero => omega
  | succ m =>
    let e := labelIndex L b
    exact corrected_stage S rfl hm hodd e (generatedStage S hm e)
      (fun _ => generatedStage_frequency S hm e) (generatedStage_calls S hm e)

/-- The normalized binary template of the call-saving construction. A single
finite restricted program realizes the target at every even child width. -/
theorem exists_normalized_template {θ : ℝ} (hθ : 1/2 < θ) :
    ∃ t : Candidate, 5 ≤ t.arity ∧ 2 ≤ t.rows ∧ Correct t.program ∧
      (t.program.calls : ℝ) / t.rows < (t.arity : ℝ)^θ := by
  obtain ⟨L,b,m,_,_,hm,hodd,S,hA,hW,hcost⟩ := exists_system hθ
  obtain ⟨p,hp,stage,hs,hc⟩ := compiled_system S hm hodd
  exact ⟨⟨_,_,p⟩,hA,hW,hp,hcost stage p.calls hs hc⟩

theorem exists_good_template {num den : ℕ} (hθ : 1/2 < (num : ℝ)/den) :
    ∃ t : Candidate, t.Good num den := exists_normalized_template hθ

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableTemplateSearch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Certified search for the finite normalized template in a uniform program

Natural numbers enumerate an arity and a finite list of raw instructions.
The finite shape, call-count and bounded width checks are primitive recursive;
an unbounded search therefore gives a computable function of the exponent.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax
open KernelComputableMatrix

/-- Any primitive-recursive numerical evaluator with the represented entry
semantics supplies a common template selector. Each selected literal opcode
list interprets to a correct program with the strict child-call saving. -/
theorem select_of_evaluation (u : Raw → ℕ → Table) (hu : Primrec₂ u)
    (ue : ∀ r h, (Packed.decode r.1 r.2).Represents h (u r h))
    (num den : ℕ → ℕ) (hnum : Primrec num) (hden : Primrec den)
    (hd : ∀ j, 0 < den j) (hθ : ∀ j, 1/2 < (num j : ℝ)/(den j)) :
    ∃ select : ℕ → Raw, Computable select ∧ ∀ j, (interpreted (select j)).Good (num j) (den j) := by
  let valid (j k : ℕ) :=
    let r := readRaw k
    check (num j) (den j) r.1 ((Shape.algebra r.1).parse r.2) (u r)
  let (j k : ℕ) : Decidable (valid j k) := inferInstanceAs (Decidable (check _ _ _ _ _))
  have hv : PrimrecRel valid := by
    have hr := primrec_readRaw.comp (Primrec.snd (α := ℕ) (β := ℕ))
    exact primrec_check (hnum.comp Primrec.fst) (hden.comp Primrec.fst) (Primrec.fst.comp hr)
      (Shape.primrec_algebra.comp (Primrec.fst.comp hr) (Primrec.snd.comp hr))
      (hu.comp (hr.comp Primrec.fst) Primrec.snd).to₂
  have he (j k : ℕ) : valid j k ↔ (interpreted (readRaw k)).Good (num j) (den j) := by
    dsimp only [valid, interpreted]
    rw [← Packed.decode_shape]
    exact check_packed (hd j) _ _ (ue _)
  have hex (j : ℕ) : ∃ k : ℕ, decide (valid j k) = true := by
    obtain ⟨⟨A,W,p⟩,hg⟩ := exists_good_template (hθ j)
    let r : Raw := (A,Packed.encode p)
    refine ⟨Encodable.encode r,decide_eq_true ((he _ _).mpr ?_)⟩
    rw [readRaw_encode]
    change (packedCandidate (Packed.decode A (Packed.encode p))).Good _ _
    rw [Packed.decode_encode,packedCandidate_square]
    exact hg
  obtain ⟨f,hf,hv⟩ := Generator.first_certificate (fun j k => decide (valid j k)) hv.decide.to_comp hex
  exact ⟨fun j => readRaw (f j),primrec_readRaw.to_comp.comp hf,
    fun j => (he _ _).mp (of_decide_eq_true (hv j).1)⟩

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelUniformBinaryTemplate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A Turing-computable family of normalized, strictly saving templates

The returned arity and opcode list contain all control, parity masks and
signed dyadic coefficients. The selector has a single program for all
values of its input index. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

theorem computable_templates (num den : ℕ → ℕ) (hnum : Primrec num) (hden : Primrec den)
    (hd : ∀ j, 0 < den j) (hθ : ∀ j, 1/2 < (num j : ℝ)/(den j)) :
    ∃ select : ℕ → Raw, Computable select ∧ ∀ j, (interpreted (select j)).Good (num j) (den j) :=
  select_of_evaluation (fun r h => compiledTable r.1 h r.2)
    (primrec_compiledTable (Primrec.fst.comp Primrec.fst) Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
    (fun r h => compiledTable_represents r.1 h r.2) num den hnum hden hd hθ

/-- Use the exponent midway between a half and the scheduler target
`1/2 + 1/(j+2)`. The returned bytecode already contains the finite tables. -/
theorem computable_midpoint_templates :
    ∃ select : ℕ → Raw, Computable select ∧
      ∀ j, (interpreted (select j)).Good (j+3) (2*(j+2)) := by
  apply computable_templates (fun j => j+3) (fun j => 2*(j+2))
    (Primrec.nat_add.comp Primrec.id (Primrec.const 3))
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))
  · intro j; omega
  · intro j
    rw [midpoint_exponent]
    have : (0:ℝ) < 1/(2*((j:ℝ)+2)) := by positivity
    linarith

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGroupedAccuracy
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical correctness of the physical grouped Walsh pass

The original records enter the same zero-padded root consumed by the
interpreter. Truncation is a contraction and the terminal pair pass is
unitary, so the two rounding budgets add in the original finite array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces
open Matrix Filter IntegerMultiplication KernelPass PhysicalWalshNode FlatWalshNode FixedPoint

noncomputable section

/-- Pointwise numerical certificate at address width `k`. -/
noncomputable def GroupedAccurateAt {a W : ℕ} (ha : 1<a+1) (hw : 0<W) (plan : Plan (a+1) W W) (k : ℕ) : Prop :=
  ∀ (s : ℕ) (hs : s ≤ k), ∀ x : ℕ → Record k,
    ‖recordArray (fun j : Fin (2^k) => x j.val)‖ ≤ (2:ℝ)^(13*k) →
    (root k s x).Feasible hw plan ha ∧
    ‖recordArray (result hw plan k s x) - WithLp.toLp 2
      (BoxFin.flatWalsh (FlatWalshWindow.bits k s 0 (by omega)) *ᵥ
        (fun i => FixedPoint.value k (x i.val)))‖ ≤ 1/(2:ℝ)^(50*k)

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxRow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding the individual physical coordinates and rows of a computed box -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication.Code Matrix SynchronizedBlocks SynchronizedLayers.ScheduleProgram
  SynchronizedPadding ResidueFourier

noncomputable section

variable {k : ℕ} {b : List (ℕ × ℕ)} [∀ i, NeZero (BoxFin.modulus b i)]
  (layout : BoxLayout b)

/-- Read a generated row in the physical padded residue address order, with the
recorded direction bit controlling the adjoint of its global operation. -/
noncomputable def boxRow (hd : 4 ≤ b.length) (r : Bool × Row SlotDescriptor) :
    Matrix (∀ i, BoxAxis b i) (∀ i, BoxAxis b i) ℂ :=
  let M := rowMatrix (fun j x => (boxSlot layout j x).matrix (layout.bits j)) r.2
  (if r.1 then Mᴴ else M).submatrix (regroup hd _) (regroup hd _)

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dispatching a physical row by its two encoded opcode bits -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate Space FixedPoint DigitPacking FixedLayerTickets
  SynchronizedLayers SynchronizedLayers.ScheduleProgram ShortFourier.BatchWord SynchronizedPadding Matrix

set_option maxRecDepth 3500
noncomputable section

variable {I : Type} (n : I → ℕ) (hv : ∀ i, Directory (n i)) (dir : I → Bool)
  (hd : ∀ i, 4 ≤ (box (n i)).length)

noncomputable abbrev Payload := Ticket × (Tally × List Dusk.Pair)

noncomputable def encodedInput (e : RowInput n hv dir) : Payload :=
  (e.ticket n hv dir,tally (n e.instanceIndex),records e.payload)

noncomputable def rowError (e : RowInput n hv dir) (y : Array (n e.instanceIndex)) : Prop :=
  let _ := BoxFin.modulus_neZero (hv e.instanceIndex)
  let r := (directedPlan (rowKey n dir e.instanceIndex))[e.position.val]
  let M := boxRow (physicalLayout (hv e.instanceIndex)) (hd e.instanceIndex) r
  ‖recordArray (y ∘ index (hv e.instanceIndex)) - WithLp.toLp 2
    (M *ᵥ (fun z => recordArray (e.payload ∘ index (hv e.instanceIndex)) z))‖ ≤
      1/(2:ℝ)^(50*addressBits (n e.instanceIndex))

noncomputable def HasKind (kind : Kind) (e : RowInput n hv dir) : Prop :=
  (e.ticket n hv dir).1 = kindCode kind

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherAccuracy
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-point accuracy of a Walsh pass on arbitrary selected address bits

The forward address permutation places the selected bits at the low end.
The inverse permutation restores the rounded records in original order;
both reindexings preserve Euclidean norm exactly.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open Matrix Filter IntegerMultiplication KernelPass FixedPoint

noncomputable section

/-- The actual rounded low-field result restored to the original address order. -/
noncomputable def gatherResult {a W k : ℕ} (hw : 0 < W) (plan : Plan (a+1) W W) (bits : Finset (Fin k))
    (p : Equiv.Perm (Fin k)) (x : Fin (2^k) → Record k) : Fin (2^k) → Record k :=
  Pieces.result hw plan k bits.card (lift (gatherInput p x)) ∘ BoxFin.bitAddress p

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherMask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating both position tables for a selected-bit mask

The unary header lists one destination position for each source bit.
Its inverse is read directly from a stable partition of the source ordinals.
Both tables use the increasing, least-significant-first order of mask bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherMask

open IntegerMultiplication Code Controlled.Reflections

/-- Unary count of occurrences of the tag in the specified prefix. -/
noncomputable def countWord (b : Bool) (mask : List Bool) : Tally := ruler (mask.filter (· == b))

@[fun_prop] theorem poly_countWord (b : Bool) : Poly (countWord b) :=
  (Poly.filter (· == b) (Easy.finite _).poly).compose ((Easy.ruler Easy.identity).poly)

/-- Destination of one physical position in the stable gather. -/
noncomputable def rankWord (p : List Bool × Tally) : Tally :=
  let before := (cutLists (p.2,p.1)).1
  bif Iter.pick false p then countWord true before else countWord true p.1 ++ countWord false before

end PhysicalWalsh.GatherMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPositionPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying a uniform physical bit-position router in both directions

One call interprets the original bit-to-packed-position table. The same
command on the inverse table returns the rounded records to original order.
The runtime includes both table calls, full stream scans and the output.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code Space FixedPoint KernelPass Controlled.Reflections

structure PositionInput where
  k : ℕ
  positions : Equiv.Perm (Fin k)
  row : Fin (2^k) → Record k

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSelectedPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected Walsh pass on original ordered records

From a low-to-high Boolean selection mask, generate the gather and inverse
tables, execute the variable-depth rounded recursion and parity pass, and
restore every physical address. One machine processes all the represented
arrays in its input family. The final clock includes the output copy.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code Space KernelPass FixedPoint PhysicalWalshNode Filter Matrix

noncomputable section

/-- The rounded output in original address order, with the canonical
stable-gather completion determined solely by the supplied bit mask. -/
noncomputable def selectedResult {a W k : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)
    (bits : Finset (Fin k)) (x : Fin (2^k) → Record k) : Fin (2^k) → Record k :=
  gatherResult hw p bits (gatherPerm bits) x

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxDecode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact semantics of the full finite-tape box program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication.Code Matrix SynchronizedBlocks SynchronizedLayers.ScheduleProgram
  SynchronizedPadding ResidueFourier

noncomputable section

variable {k : ℕ} {b : List (ℕ × ℕ)} [∀ i, NeZero (BoxFin.modulus b i)]
  (layout : BoxLayout b)

variable [∀ i, NeZero (BoxFin.modulus (CoprimeBox.box k) i)]

theorem orient_box_stages {b : List (ℕ × ℕ)} [∀ i, NeZero (BoxFin.modulus b i)]
    (hd : 4 ≤ b.length) (layout : BoxLayout b) (rows : List (Row SlotDescriptor)) (dir : Bool)
    (hs : ∀ r ∈ rows, GlobalStage layout.bits
      (rowMatrix (fun j x => (boxSlot layout j x).matrix (layout.bits j)) r)) :
    ∀ r ∈ orientRows (dir, rows), BoxStage hd layout.bits (boxRow layout hd r) := by
  rintro ⟨d,s⟩ hmem
  have hm := hs s (orientRows_member dir rows (d,s) hmem)
  cases d
  · exact ⟨_, hm, rfl⟩
  · exact ⟨_, hm.adjoint, rfl⟩

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerEffectiveWalsh
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected Walsh command on the row dispatcher's typed inputs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1200000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint FixedLayerTickets DigitPacking
  ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram
  PhysicalWalsh PhysicalWalshNode PhysicalWalsh.GatherProgram KernelPass EffectiveBoundedTask

variable {P : Type} [Primcodable P] {I : P → Type}
  (n : ∀ p, I p → ℕ) (hv : ∀ p i, Directory (n p i)) (dir : ∀ p, I p → Bool)

/-- A dispatcher input whose chronological row carries the Walsh opcode. -/
noncomputable abbrev WalshRowInput (p : P) :=
  {e : RowInput (n p) (hv p) (dir p) // HasKind (n p) (hv p) (dir p) .walsh e}

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorPacket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calling a named flat XOR command on one row of a routed node packet -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorPacket

open IntegerMultiplication Code Space KernelPass KernelPass.ComputableSyntax
open PhysicalWalsh PhysicalWalshNode PhysicalWalshCompile
open CommonRegisters GeneratorSyntax Filter

/-- The flat router acts on an increasing-address record list. Its clock and
workspace are separately bounded on each well-framed recursive shape. -/
noncomputable def FlatRuns {a W : ℕ} (scan arena : PhysicalWalshNode.Shape → ℕ)
    (g : Fin (a+1) × Fin (a+1)) (c : Cmd) : Prop :=
  ClosedRuns c (fun t : XorInput W => scan t.shape) (fun t => arena t.shape)
    (fun t => .fork (send (Header.wire (a+1) t.shape)) (send (laneFlat (a+1) W t.shape t.row)))
    (fun t => send (laneFlat (a+1) W t.shape (xor a g t.shape t.row)))

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode (prep)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode (done_)

end PhysicalWalshCompileXorPacket

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileDispatchPlans
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the normalized Walsh successor kernel on its reached lanes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Dispatch

open IntegerMultiplication Code Space KernelPass KernelPass.ComputableSyntax
open PhysicalWalsh PhysicalWalshNode PhysicalWalshContext GeneratorSyntax CommonRegisters

/-- Only distinct, in-range XOR axes require the external flat permutation.
The physical header contains the shape of the currently reached invocation. -/
noncomputable def XorRuns (flat : Raw → Op → Cmd) (a W : ℕ) (ops : List Op)
    (scan arena : PhysicalWalshNode.Shape → ℕ) : Prop :=
  ∀ op : Op, op.1 = 1 → ∀ (ha : arg op 0 < a+1) (hb : arg op 1 < a+1), arg op 0 ≠ arg op 1 →
    PhysicalWalshCompileXorPacket.FlatRuns (a:=a) (W:=W) scan arena (⟨_,ha⟩,⟨_,hb⟩)
      (flat (a+1,ops) op)

end PhysicalWalshCompile.Dispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common effective selector for the physical and numerical Walsh kernels -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Dispatch

open IntegerMultiplication Code KernelPass KernelPass.ComputableSyntax PhysicalWalshNode
open PhysicalWalsh PhysicalWalshContext Pieces GeneratorSyntax CommonRegisters

/-- Semantic certificates for the decoded plan at its two computed dimensions. -/
structure Selected (num den : ℕ) (r : Raw) where
  arity : r.1 = (dimensions r).1+1
  large : 5 ≤ (dimensions r).1+1
  wide : 2 ≤ (dimensions r).2
  plan : Plan ((dimensions r).1+1) (dimensions r).2 (dimensions r).2
  decode : Packed.decode ((dimensions r).1+1) r.2 = ⟨_,_,plan⟩
  correct : Correct plan
  saving : (plan.calls : ℝ) / (dimensions r).2 < (((dimensions r).1+1 : ℕ) : ℝ)^((num : ℝ)/den)
  precision : ∀ k ≥ rawPrecisionCutoff r, GroupedAccurateAt (a := (dimensions r).1)
    (by have := large; omega) (by have := wide; omega) plan k

end PhysicalWalshCompile.Dispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRationalVerifier
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite verification of native P192 address programs

Interpret each signed ratio and each opcode over the rationals. Two lists induce
the same address map at every prime-power width exactly when their rational
actions agree on the finitely many coordinate vectors.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.AddressROM

open IntegerMultiplication.Port

variable {J : Type} [DecidableEq J] {b : ℕ}

/-- Agreement at every width detects the numerator of a rational difference. -/
theorem separated (hb : 1 < b) {r s : ℚ} {v : (f : ℕ) → Tower b f}
    (hr : ∀ f, Token r (v f)) (hs : ∀ f, Token s (v f)) : r = s := by
  let q := r-s
  have zero (f : ℕ) : Token q (0 : Tower b f) := by simpa [q] using (hr f).sub (hs f)
  have residue (f : ℕ) : (q.num : Tower b f) = 0 := by
    have h := (Token.nat (R:=Tower b f) q.den).mul (zero f)
    rw [Rat.den_mul_eq_num, mul_zero] at h
    exact (Token.whole q.num).unique h
  have hd (f : ℕ) : b^f ∣ q.num.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd q.num (b^f)).mp (residue f))
  apply sub_eq_zero.mp
  apply Rat.num_eq_zero.mp
  by_contra hn
  exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (hd _))) (Nat.lt_pow_self hb)

theorem ratio_token (s : Span b) (f : ℕ) : Token (ratio s) (s.land f) := by
  have sign : Token (if s.neg then -1 else 1 : ℚ) ((Span.polarity b f s.neg : (Tower b f)ˣ) : Tower b f) := by
    cases s.neg <;> simp [Span.polarity, Token.unit, Token.neg Token.unit]
  have hn : (s.down.count : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.down.pos
  exact (sign.mul (Token.nat s.top.count)).mul <|
    (Token.nat s.down.count).inv (s.down.own f) rfl hn

theorem scalar_token (s : Pinpoint b) (f : ℕ) : Token (scalar s) (s.stamp f) := by
  cases s with
  | none => exact Token.zero
  | some s => exact ratio_token s f

/-- Rational evaluation uses the same instruction order and physical coordinates. -/
noncomputable def fire (x : Spot J → ℚ) : Lag J b → Spot J → ℚ
  | .width a s => Function.update x a (ratio s * x a)
  | .gather a k s => Function.update x a (x a + scalar s * x k)
  | .pivot h d => fun t => x ((Equiv.swap (false,h) (true,d)) t)

noncomputable def applyWord (ops : List (Lag J b)) (x : Spot J → ℚ) : Spot J → ℚ :=
  ops.foldl fire x

theorem fire_token (op : Lag J b) (f : ℕ) {x : Spot J → ℚ} {y : Duplex J (Tower b f)}
    (h : ∀ j, Token (x j) (hear y j)) (t : Spot J) :
    Token (fire x op t) (hear (op.fire f y) t) := by
  cases op with
  | width a s =>
    by_cases e : t = a
    · subst t
      simpa [fire,Lag.fire] using (ratio_token s f).mul (h a)
    · simpa [fire,Lag.fire,e] using h t
  | gather a k s =>
    by_cases e : t = a
    · subst t
      simpa [fire,Lag.fire] using (h a).add ((scalar_token s f).mul (h k))
    · simpa [fire,Lag.fire,e] using h t
  | pivot a d =>
    by_cases e : t = (false,a)
    · subst t
      simpa [fire,Lag.fire] using h (true,d)
    by_cases g : t = (true,d)
    · subst t
      simpa [fire,Lag.fire] using h (false,a)
    · simpa [fire,Lag.fire,e,g,Equiv.swap_apply_of_ne_of_ne e g] using h t

theorem applyWord_token (ops : List (Lag J b)) (f : ℕ) {x : Spot J → ℚ} {y : Duplex J (Tower b f)}
    (h : ∀ j, Token (x j) (hear y j)) (t : Spot J) :
    Token (applyWord ops x t) (hear (ops.foldl (Lag.fire f) y) t) := by
  induction ops generalizing x y with
  | nil => exact h t
  | cons op ops ih => exact ih (fire_token op f h)

end Interchange.AddressROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRomEquality
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A complete finite equality test for two P192 address programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.AddressROM

open IntegerMultiplication.Port

variable {J : Type} [DecidableEq J] {b : ℕ} {R : Type} [CommRing R]

noncomputable def linearStep (f : ℕ) (op : Lag J b) :
    (Spot J → Tower b f) →ₗ[Tower b f] (Spot J → Tower b f) :=
  let get (i : Spot J) := LinearMap.proj (R:=Tower b f) (φ:=fun _ : Spot J => Tower b f) i
  LinearMap.pi fun t => match op with
    | .width a s => if t = a then s.land f • get a else get t
    | .gather a k s => if t = a then get a + s.stamp f • get k else get t
    | .pivot h d => get ((Equiv.swap (false,h) (true,d)) t)

theorem linearStep_apply (f : ℕ) (op : Lag J b) (x : Duplex J (Tower b f)) :
    linearStep f op (hear x) = hear (op.fire f x) := by
  funext t
  cases op with
  | width a s =>
    by_cases e : t = a <;> simp [linearStep,Lag.fire,e]
  | gather a k s =>
    by_cases e : t = a <;> simp [linearStep,Lag.fire,e]
  | pivot h d =>
    by_cases e : t = (false,h)
    · subst t; simp [linearStep,Lag.fire]
    by_cases g : t = (true,d)
    · subst t; simp [linearStep,Lag.fire]
    · simp [linearStep,Lag.fire,e,g,Equiv.swap_apply_of_ne_of_ne e g]

noncomputable def linearWord (f : ℕ) : List (Lag J b) →
    (Spot J → Tower b f) →ₗ[Tower b f] (Spot J → Tower b f)
  | [] => LinearMap.id
  | op :: ops => (linearWord f ops).comp (linearStep f op)

theorem linearWord_apply (f : ℕ) (ops : List (Lag J b)) (x : Duplex J (Tower b f)) :
    linearWord f ops (hear x) = hear (ops.foldl (Lag.fire f) x) := by
  induction ops generalizing x with
  | nil => rfl
  | cons op ops ih =>
    simp only [linearWord,LinearMap.comp_apply,linearStep_apply,ih,List.foldl_cons]

/-- The matrix read by the finite verifier. Only rational arithmetic is used. -/
noncomputable def columns (ops : List (Lag J b)) : Matrix (Spot J) (Spot J) ℚ :=
  fun i j => applyWord ops (Pi.single j 1) i

theorem columns_token [Fintype J] (ops : List (Lag J b)) (f : ℕ) (i j : Spot J) :
    Token (columns ops i j) (LinearMap.toMatrix' (linearWord f ops) i j) := by
  rw [LinearMap.toMatrix'_apply]
  let x := duplexCoords J (Tower b f) (Pi.single j 1)
  have hx : hear x = Pi.single j 1 := funext fun _ => hear_duplexCoords _ _
  rw [← hx,linearWord_apply]
  apply applyWord_token
  intro t
  rw [hx]
  by_cases ht : t = j
  · subst t
    simpa using (Token.unit : Token 1 (1 : Tower b f))
  · simpa [Pi.single_apply,ht] using (Token.zero : Token 0 (0 : Tower b f))

/-- Equality of the two finite rational matrices is equivalent to equality of
the native action at every width, including exponent zero. -/
theorem columns_eq_iff [Fintype J] (hb : 1 < b) (ops qs : List (Lag J b)) :
    columns ops = columns qs ↔ ∀ (f : ℕ) (x : Duplex J (Tower b f)),
      ops.foldl (Lag.fire f) x = qs.foldl (Lag.fire f) x := by
  constructor
  · intro h f x
    have heq : linearWord f ops = linearWord f qs := by
      apply LinearMap.toMatrix'.injective
      ext i j
      exact ((h ▸ columns_token ops f i j) : Token (columns qs i j) _).unique
        (columns_token qs f i j)
    exact hear_all fun t => congrFun ((linearWord_apply f ops x).symm.trans <|
      (congrArg (fun h => (h : (Spot J → Tower b f) →ₗ[Tower b f] _) (hear x)) heq).trans
        (linearWord_apply f qs x)) t
  · intro h
    ext i j
    apply separated hb (v:=fun f => LinearMap.toMatrix' (linearWord f ops) i j)
      (fun f => columns_token ops f i j)
    intro f
    have eqL : linearWord f ops = linearWord f qs := by
      apply LinearMap.ext
      intro x
      have hd : hear (duplexCoords J (Tower b f) x) = x := funext fun _ => hear_duplexCoords _ _
      rw [← hd,linearWord_apply,linearWord_apply,h]
    rw [eqL]
    exact columns_token qs f i j

noncomputable def equal [Fintype J] (ops qs : List (Lag J b)) : Bool :=
  decide (columns ops = columns qs)

theorem equal_iff [Fintype J] (hb : 1 < b) (ops qs : List (Lag J b)) :
    equal ops qs = true ↔ ∀ (f : ℕ) (x : Duplex J (Tower b f)),
      ops.foldl (Lag.fire f) x = qs.foldl (Lag.fire f) x :=
  decide_eq_true_iff.trans (columns_eq_iff hb ops qs)

end Interchange.AddressROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeAtlasVerifier
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Verifying an atlas from its finite native instruction lists

The tests compare the two endpoint triangles and the diagonal pivot on rational
coordinate vectors. Thus they inspect a bounded number of entries even though
the same lists will be run at unbounded field widths.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.AddressROM

open IntegerMultiplication.Port StageLedger RectangleAtlas InterchangeSlots InterchangeStageLift

variable {L B : Type} {r : B → Rectangle L} {a m b : ℕ}

noncomputable abbrev Catalog (r : B → Rectangle L) (a m b : ℕ) :=
  Chart r m → List (Lag (Fin (a+m+a)) b)

noncomputable def affordable (a : ℕ) : Chart r m → ℕ
  | .inr (.inr (.inr _)) => 0
  | _ => 54*(a+2)

noncomputable def lawful (op : Lag (Fin (a+m+a)) b) : Bool :=
  match op with
  | .gather q t _ => decide ((t.1 = false ∧ q.1 = true) ∨ (t.1 = q.1 ∧ t.2.val < q.2.val))
  | _ => true

theorem lawful_iff (op : Lag (Fin (a+m+a)) b) : lawful op = true ↔ op.legal Fin.val := by
  cases op <;> simp [lawful,Lag.legal,Lag.early]

noncomputable def shapeOK (words : Catalog r a m b) (c : Chart r m) : Bool :=
  (words c).all lawful && decide (((words c).map Lag.prices).sum ≤ affordable a c)

noncomputable def edgeOK (words : Catalog r a m b) (s : Bool) (j : Fin m) (u : Endpoint r s) : Bool :=
  equal (words (Chart.prepare u) ++ words (Chart.localMap j u) ++ words (Chart.common j u.2))
    (words (Chart.label s j u.1))

noncomputable def pivotOK (words : Catalog r a m b) (j : Fin m) (v : L) : Bool :=
  equal ((Lag.pivot (mainRank a j) (mainRank a j)) :: words (Chart.label true j v))
    (words (Chart.label false j v))

/-- One total Boolean test on finite chart data. -/
noncomputable def valid [DecidableEq L] [Fintype L] [Fintype B] (words : Catalog r a m b) : Bool :=
  decide ((∀ c, shapeOK words c = true) ∧ (∀ s j u, edgeOK words s j u = true) ∧
    ∀ j v, pivotOK words j v = true)

noncomputable def run (words : Catalog r a m b) (c : Chart r m) (f : ℕ)
    (x : Duplex (Fin (a+m+a)) (Tower b f)) := (words c).foldl (Lag.fire f) x

/-- The verified conditions in precisely the form used by the native predictor. -/
theorem valid_iff [DecidableEq L] [Fintype L] [Fintype B] (hb : 1 < b) (w : Catalog r a m b) :
    valid w = true ↔
      (∀ c, (∀ op ∈ w c, op.legal Fin.val) ∧ ((w c).map Lag.prices).sum ≤ affordable a c) ∧
      (∀ s j (u : Endpoint r s) f x,
        run w (Chart.common j u.2) f (run w (Chart.localMap j u) f (run w (Chart.prepare u) f x)) =
          run w (Chart.label s j u.1) f x) ∧
      (∀ j v f x, run w (Chart.label true j v) f (Lag.fire f x (.pivot (mainRank a j) (mainRank a j))) =
        run w (Chart.label false j v) f x) := by
  rw [valid, decide_eq_true_iff]
  simp only [decide_eq_true_iff,shapeOK,Bool.and_eq_true,List.all_eq_true,lawful_iff,
    edgeOK,pivotOK,equal_iff hb,List.foldl_append,List.foldl_cons,run]

theorem price_ok (A : RectangleAtlas r a) (c : Chart r m) :
    (Chart.word A c).price ≤ affordable a c := by
  rcases c with ⟨s,j,v⟩ | ⟨j,t⟩ | ⟨s,u⟩ | ⟨j,s,u⟩
  · simp [Chart.word,affordable]
  · have := A.size t
    simp [Chart.word,affordable]; omega
  · have := A.size u.2
    simp [Chart.word,affordable]; omega
  · simp [Chart.word,affordable]

/-- Every frame furnished by the Hamming construction supplies a passing
finite certificate, retaining the exact chart maps at every recursive width. -/
theorem complete_with_prices [DecidableEq L] [Fintype L] [Fintype B] (hb : 1 < b)
    {A : RectangleAtlas r a} (g : Frame A m b) :
    ∃ w : Catalog r a m b, valid w = true ∧ (∀ c, ((w c).map Lag.prices).sum ≤ (Chart.word A c).price) ∧
      ∀ c f x, run w c f x = g.chart c f x := by
  choose w legal cost act using g.runs
  refine ⟨w, (valid_iff hb w).mpr ⟨fun c => ⟨legal c,(cost c).trans (price_ok A c)⟩,?_,?_⟩,cost,act⟩
  · intro s j u f x
    simp only [run,act]
    cases s
    · exact DFunLike.congr_fun ((g.layout f).source_triangle j u) x
    · exact DFunLike.congr_fun ((g.layout f).target_triangle j u) x
  · intro j v f x
    simp only [run,act]
    have h := DFunLike.congr_fun (g.layout_diagonal j v f) x
    change (g.chart (Chart.label true j v) f).symm (g.chart (Chart.label false j v) f x) =
      update _ _ x at h
    rw [update_querySwap] at h
    exact (congrArg (g.chart (Chart.label true j v) f) h.symm).trans
      ((g.chart (Chart.label true j v) f).apply_symm_apply _)

theorem complete [DecidableEq L] [Fintype L] [Fintype B] (hb : 1 < b)
    {A : RectangleAtlas r a} (g : Frame A m b) :
    ∃ w : Catalog r a m b, valid w = true ∧ ∀ c f x, run w c f x = g.chart c f x := by
  obtain ⟨w,hw,_,hr⟩ := complete_with_prices hb g
  exact ⟨w,hw,hr⟩

end Interchange.AddressROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFlatAtlasPacking
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packing the four finite chart families into a flat opcode table

The four intervals have room for every tuple of indices. An endpoint with a
false incidence mask has no typed chart and its slot contains an empty word.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatAtlas

open Interchange Interchange.RectangleAtlas Interchange.StageLedger

variable {m L T : ℕ} {r : Fin T → Rectangle (Fin L)}

noncomputable def chartIndex : Chart r m → ℕ
  | .inl (s,j,v) => labelIdx m L s j v
  | .inr (.inl (j,t)) => commonIdx m L T j t
  | .inr (.inr (.inl ⟨s,v,t⟩)) => prepareIdx m L T s v t.val
  | .inr (.inr (.inr (j,⟨s,v,t⟩))) => localIdx m L T s j v t.val

noncomputable abbrev Endpoints (r : Fin T → Rectangle (Fin L)) := (s : Bool) × Endpoint r s

noncomputable def flatten (u : Endpoints r) : (Bool × Fin L) × Fin T := ((u.1,u.2.1),u.2.2.val)

theorem flatten_injective : Function.Injective (@flatten L T r) := by
  rintro ⟨s,v,t,ht⟩ ⟨s',v',t',ht'⟩ he
  simp only [flatten, Prod.mk.injEq] at he
  rcases he with ⟨⟨rfl,rfl⟩,rfl⟩
  rfl

noncomputable def code (r : Fin T → Rectangle (Fin L)) (m : ℕ) : Code (Chart r m) :=
  let M := finiteCode m
  let V := finiteCode L
  let B := finiteCode T
  let label := restrict (product (product boolCode M) V) (fun (x : Bool × Fin m × Fin L) =>
    ((x.1, x.2.1), x.2.2)) (fun ⟨_,_,_⟩ ⟨_,_,_⟩ h => by simpa [and_assoc] using h)
  let prep := restrict (product (product boolCode V) B) flatten flatten_injective
  let loc := restrict (product (product (product boolCode M) V) B)
    (fun (x : Fin m × Endpoints r) => (((x.2.1,x.1),x.2.2.1), x.2.2.2.val)) (by
      rintro ⟨j,s,v,t,ht⟩ ⟨j',s',v',t',ht'⟩ he
      simp only [Prod.mk.injEq] at he
      rcases he with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
      rfl)
  union label (union (product M B) (union prep loc))

theorem chartIndex_eq (c : Chart r m) : chartIndex c = (code r m).index c := by
  rcases c with ⟨s,j,v⟩ | ⟨j,t⟩ | ⟨s,v,t⟩ | ⟨j,s,v,t⟩ <;>
    simp [chartIndex,code,union,restrict,product,flatten,finiteCode,boolCode,labelIdx,commonIdx,
      prepareIdx,localIdx,Nat.add_assoc]

theorem chartIndex_injective : Function.Injective (@chartIndex m L T r) := by
  simpa only [funext chartIndex_eq] using (code r m).inj

theorem chartIndex_lt (c : Chart r m) : chartIndex c < capacity m L T := by
  rw [chartIndex_eq]
  simpa only [capacity,code,union,restrict,product,finiteCode,boolCode,Nat.add_assoc] using
    (code r m).bound c

/-- All chart words in the order expected by the flat verifier. -/
noncomputable def pack (w : Chart r m → Opcode.Word) : List Opcode.Word :=
  PackingList.pack [] chartIndex (capacity m L T) w

@[simp] theorem length_pack (w : Chart r m → Opcode.Word) : (pack w).length = capacity m L T :=
  PackingList.length_pack ..

@[simp] theorem chart_pack (w : Chart r m → Opcode.Word) (c : Chart r m) :
    chart (pack w) (chartIndex c) = w c :=
  PackingList.getD_pack [] chartIndex _ w chartIndex_injective c (chartIndex_lt c)

end FlatAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFlatAtlas
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Equivalence between numerical tests and the finite chart conditions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatAtlas

open Interchange Interchange.StageLedger Interchange.RectangleAtlas Opcode

variable {L T b a m : ℕ} {bits : List Bool} {r : Fin T → Rectangle (Fin L)}

/-- Every active native chart receives its price and legality checks. Every occupied
endpoint is tested in both coordinate diagrams and every label receives its pivot test. -/
theorem valid_iff_on (H : Represents bits r) (A : List Word) :
    valid b a m L T bits A = true ↔
      (∀ c : Chart r m, shape b a m A (AddressROM.affordable a c) (chartIndex c) = true) ∧
      (∀ s (j : Fin m) (u : Endpoint r s), edge a m L T A s j u.1 u.2.val = true) ∧
      ∀ (j : Fin m) (v : Fin L), diag a m L A j v = true := by
  simp only [valid, Bool.and_eq_true, sides_iff, allN_iff, guard_iff]
  constructor
  · rintro ⟨⟨⟨⟨labels,common⟩,prep⟩,localRows⟩,diagonal⟩
    refine ⟨?_,?_,diagonal⟩
    · rintro (⟨s,j,v⟩ | ⟨j,t⟩ | ⟨s,v,t,h⟩ | ⟨j,s,v,t,h⟩)
      · exact labels s j v
      · exact common j t
      · exact prep s v t ((H s t v).mpr h)
      · exact (localRows s j v t ((H s t v).mpr h)).1
    · rintro s j ⟨v,t,h⟩
      exact (localRows s j v t ((H s t v).mpr h)).2
  · rintro ⟨forms,edges,diagonal⟩
    refine ⟨⟨⟨⟨fun s j v => forms (Chart.label s j v), fun j t => forms (Chart.common j t)⟩,?_⟩,?_⟩,diagonal⟩
    · intro s v t h
      exact forms (Chart.prepare (s:=s) ⟨v,t,(H s t v).mp h⟩)
    · intro s j v t h
      let u : Endpoint r s := ⟨v,t,(H s t v).mp h⟩
      exact ⟨forms (Chart.localMap j u), edges s j u⟩

end FlatAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOpcode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the numeric two-wing address checker -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Opcode
open IntegerMultiplication.Port Interchange.AddressROM

variable {n b : ℕ}

noncomputable def position (s : Spot (Fin n)) := index n (eraseSpot s)

theorem position_lt (s : Spot (Fin n)) : position s < 2*n := by
  rcases s with ⟨_ | _,i⟩ <;> simp [position,index,eraseSpot] <;> omega

theorem position_injective : Function.Injective (position (n:=n)) := by
  rintro ⟨_ | _,i⟩ ⟨_ | _,j⟩ h <;> simp [position,index,eraseSpot] at h ⊢ <;> omega

theorem position_surj (i : ℕ) (hi : i < 2*n) : ∃ a : Spot (Fin n), position a = i := by
  by_cases h : i < n
  · exact ⟨(false,⟨i,h⟩),rfl⟩
  · exact ⟨(true,⟨i-n,by omega⟩),by change n + (i-n) = i; omega⟩

noncomputable def Agrees (v : List Scalar) (x : Spot (Fin n) → ℚ) : Prop :=
  v.length = 2*n ∧ ∀ a, Scalar.val (v.getD (position a) Scalar.zero) = x a

theorem agrees_set {v : List Scalar} {x : Spot (Fin n) → ℚ} (h : Agrees v x)
    (a : Spot (Fin n)) (d : Scalar) : Agrees (v.set (position a) d) (Function.update x a (Scalar.val d)) := by
  refine ⟨by simpa using h.1,fun t => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [h.1,position_lt]), List.getElem_set]
  by_cases e : a=t
  · subst t; simp
  · have he : position a ≠ position t := position_injective.ne e
    simp only [he,ite_false, if_false,Function.update_of_ne (Ne.symm e)]
    rw [← List.getD_eq_getElem _ _ (by rw [h.1]; exact position_lt t)]
    exact h.2 t

theorem agrees_step {v : List Scalar} {x : Spot (Fin n) → ℚ} (h : Agrees v x)
    (op : Lag (Fin n) b) : Agrees (step n v (encode op)) (fire x op) := by
  cases op with
  | width a s =>
    have g := agrees_set h a (Scalar.mul (Scalar.ofRaw s.neg s.top.count s.down.count)
      (v.getD (position a) Scalar.zero))
    simp only [Scalar.val_mul,scalar_span,h.2] at g
    exact g
  | gather a k s =>
    rcases s with _ | s
    · have g := agrees_set h a (Scalar.add (v.getD (position a) Scalar.zero)
        (Scalar.mul (Scalar.ofRaw false 0 1) (v.getD (position k) Scalar.zero)))
      have zero : Scalar.val (Scalar.ofRaw false 0 1) = 0 := by
        rw [Scalar.val_ofRaw _ _ _ (by decide)]; norm_num
      simp only [Scalar.val_add,Scalar.val_mul,zero,h.2] at g
      exact g
    · have g := agrees_set h a (Scalar.add (v.getD (position a) Scalar.zero)
        (Scalar.mul (Scalar.ofRaw s.neg s.top.count s.down.count) (v.getD (position k) Scalar.zero)))
      simp only [Scalar.val_add,Scalar.val_mul,scalar_span,h.2] at g
      exact g
  | pivot i j =>
    let a : Spot (Fin n) := (false,i)
    let k : Spot (Fin n) := (true,j)
    have ak : a ≠ k := by simp [a,k]
    have g := agrees_set (agrees_set h a (v.getD (position k) Scalar.zero)) k
      (v.getD (position a) Scalar.zero)
    rw [h.2,h.2] at g
    have eq : Function.update (Function.update x a (x k)) k (x a) = fun t => x ((Equiv.swap a k) t) := by
      funext t
      by_cases e : t = a
      · subst t; simp [ak]
      by_cases e' : t = k
      · subst t; simp
      simp [e,e',Equiv.swap_apply_of_ne_of_ne e e']
    rw [eq] at g
    exact g

theorem agrees_word (w : List (Lag (Fin n) b)) {v : List Scalar} {x : Spot (Fin n) → ℚ}
    (h : Agrees v x) : Agrees ((w.map encode).foldl (step n) v) (applyWord w x) := by
  induction w generalizing v x with
  | nil => exact h
  | cons o w ih => exact ih (agrees_step h o)

theorem basis_agrees (j : Spot (Fin n)) : Agrees (basis n (position j)) (Pi.single j 1) := by
  refine ⟨by simp [basis],fun t => ?_⟩
  have ht := position_lt t
  rw [List.getD_eq_getElem _ _ (by simpa [basis] using ht)]
  simp only [basis,List.getElem_map,List.getElem_range]
  by_cases e : j=t
  · subst t; simp
  · simp [position_injective.ne e,Ne.symm e]

theorem cell (w : List (Lag (Fin n) b)) (i j : Spot (Fin n)) :
    Scalar.val ((column n (w.map encode) (position j)).getD (position i) Scalar.zero) = columns w i j :=
  (agrees_word w (basis_agrees j)).2 i

/-- The raw list computation reads precisely the matrices of the typed address words. -/
theorem equal_encode (p q : List (Lag (Fin n) b)) :
    equal n (p.map encode) (q.map encode) = Interchange.AddressROM.equal p q := by
  apply Bool.eq_iff_iff.mpr
  simp only [equal,List.all_eq_true,List.mem_range,Scalar.eqb_eq_true,
    Interchange.AddressROM.equal,decide_eq_true_eq]
  constructor
  · intro h
    ext i j
    exact ((cell p i j).symm.trans (h (position j) (position_lt j) (position i) (position_lt i))).trans (cell q i j)
  · intro h j hj i hi
    obtain ⟨i,rfl⟩ := position_surj i hi
    obtain ⟨j,rfl⟩ := position_surj j hj
    rw [cell,cell,h]

/-- The primitive-recursive checker validates universal field-width equality. -/
theorem equal_encode_iff (hb : 1 < b) (p q : List (Lag (Fin n) b)) :
    equal n (p.map encode) (q.map encode) = true ↔
      ∀ (f : ℕ) (x : Duplex (Fin n) (Tower b f)), p.foldl (Lag.fire f) x = q.foldl (Lag.fire f) x := by
  rw [equal_encode,Interchange.AddressROM.equal_iff hb]

end Opcode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFlatAtlasCodec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoding verified flat atlas tables

When a flat word spells a typed instruction list, the raw price and legality tests
recover its typed resource bounds. Equality of raw matrix columns then verifies
the endpoint triangles and the diagonal pivot at every recursive width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatAtlas

open IntegerMultiplication.Port Interchange Interchange.RectangleAtlas Interchange.StageLedger
  InterchangeSlots Opcode

variable {L T b a m : ℕ} {r : Fin T → Rectangle (Fin L)} (A : List Opcode.Word)
    (w : AddressROM.Catalog r a m b)
    (h : ∀ c : Chart r m, chart A (chartIndex c) = (w c).map encode)

include h

theorem shape_iff (c : Chart r m) :
    shape b a m A (AddressROM.affordable a c) (chartIndex c) = true ↔
      (∀ op ∈ w c, op.legal Fin.val) ∧ ((w c).map Lag.prices).sum ≤ AddressROM.affordable a c := by
  rw [shape, h, Bool.and_eq_true, admissible_encode_iff, price_encode, decide_eq_true_eq]

theorem edge_iff (hb : 1 < b) (s : Bool) (j : Fin m) (u : Endpoint r s) :
    edge a m L T A s j u.1 u.2.val = true ↔ ∀ f x,
      AddressROM.run w (Chart.common j u.2) f (AddressROM.run w (Chart.localMap j u) f
        (AddressROM.run w (Chart.prepare u) f x)) = AddressROM.run w (Chart.label s j u.1) f x := by
  change Opcode.equal _ (chart A (chartIndex (Chart.prepare u)) ++
    chart A (chartIndex (Chart.localMap j u)) ++ chart A (chartIndex (Chart.common (r := r) j u.2)))
    (chart A (chartIndex (Chart.label (r := r) s j u.1))) = true ↔ _
  rw [h,h,h,h, ← List.map_append, ← List.map_append, equal_encode_iff hb]
  simp only [List.foldl_append, AddressROM.run]

theorem diag_iff (hb : 1 < b) (j : Fin m) (v : Fin L) :
    diag a m L A j v = true ↔ ∀ f x, AddressROM.run w (Chart.label true j v) f
      (Lag.fire f x (.pivot (mainRank a j) (mainRank a j))) = AddressROM.run w (Chart.label false j v) f x := by
  let p : Lag (Fin (a+m+a)) b := .pivot (mainRank a j) (mainRank a j)
  change Opcode.equal _ (encode p :: chart A (chartIndex (Chart.label (r := r) true j v)))
    (chart A (chartIndex (Chart.label (r := r) false j v))) = true ↔ _
  rw [h,h, ← List.map_cons, equal_encode_iff hb]
  simp only [List.foldl_cons, AddressROM.run,p]

omit h

/-- A table spelling a typed catalog passes the flat verifier exactly when that
catalog satisfies the native verifier at the same radix. -/
theorem catalog_iff {bits : List Bool} (H : Represents bits r) (hb : 1 < b)
    (A : List Opcode.Word) (w : AddressROM.Catalog r a m b)
    (h : ∀ c : Chart r m, chart A (chartIndex c) = (w c).map encode) :
    valid b a m L T bits A = true ↔ AddressROM.valid w = true := by
  rw [valid_iff_on H A, AddressROM.valid_iff hb w]
  simp only [shape_iff A w h, edge_iff A w h hb, diag_iff A w h hb]

end FlatAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFlatAtlasTransfer
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Serialization and reconstruction of verified address catalogs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatAtlas

open Interchange Interchange.RectangleAtlas Opcode

variable {L T b a m : ℕ} {bits : List Bool} {r : Fin T → Rectangle (Fin L)}

/-- The packed table for a supplied catalog passes exactly when its native chart tests do. -/
theorem valid_pack_iff (H : Represents bits r) (hb : 1 < b) (w : AddressROM.Catalog r a m b) :
    valid b a m L T bits (pack fun c => (w c).map encode) = true ↔ AddressROM.valid w = true :=
  catalog_iff H hb _ w (chart_pack _)

/-- The finite raw certificate retains every instruction of the supplied catalog. -/
theorem exists_table_of_catalog (H : Represents bits r) (hb : 1 < b)
    (w : AddressROM.Catalog r a m b) (hw : AddressROM.valid w = true) :
    ∃ A : List Word, valid b a m L T bits A = true ∧
      A.length = capacity m L T ∧ ∀ c, chart A (chartIndex c) = (w c).map encode :=
  ⟨_,(valid_pack_iff H hb w).mpr hw,length_pack _,chart_pack _⟩

end FlatAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTemplateCost
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer contraction tests for interchange templates

The selected minor and the incidence list determine the maximum number of
recursive calls for one batch. Integer exponentiation checks its normalized
cost at the rational exponent chosen by the schedule generator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.TemplateCost

open OAI.LinearAlgebra.FiniteFourier InterchangeROMRepair.Sizes Generator

open StageRoute StageLedger IntegerMultiplication.Port

variable {X : Type*} [Primcodable X]

/-- The search test has witnesses at every exponent and above every fixed
radix threshold. A single physical address frame serves all field widths. -/
theorem exists_frame (j threshold : ℕ) :
    ∃ p : ℕ, ∃ hp : Fact p.Prime, 2 < p ∧ ∃ m : ℕ, 2 ≤ m ∧ ∃ k : ℕ,
      letI := hp
      let a := hammingReserve p k
      let L := Fintype.card (HammingLabels p k)
      let h := (hammingLabelMatrix p (2^k)).rank
      let inc := labelIncidence p k hp.out.pos
      let W := width m L
      ∃ (K : StageKernel p k m) (atlas : RectangleAtlas (nodeRectangles p k) a) (b : ℕ),
        b.Prime ∧ max threshold W < b ∧ Nonempty (RectangleAtlas.Frame atlas m b) ∧
        K.calls atlas ≤ calls m a L h inc ∧ accept j m a b W (calls m a L h inc) = true := by
  have hγ : 1/2 < midExponent j := by
    unfold midExponent
    exact lt_add_of_pos_right _ (by positivity)
  have hα : midExponent j < targetExponent j := by
    unfold midExponent targetExponent
    apply add_lt_add_right
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  obtain ⟨p,hp,odd,sel⟩ := exists_contracted_frame hγ hα
  let := hp
  obtain ⟨m,hm,large⟩ := (sel.and (Filter.eventually_ge_atTop (2:ℕ))).exists
  obtain ⟨k,atlas,radix⟩ := hm
  obtain ⟨b,hb,big,code,_,frame,_,contract⟩ := radix threshold ∅
  obtain ⟨K⟩ := StageKernel.exists_kernel p k m odd large
  refine ⟨p,hp,odd,m,large,k,K,atlas,b,hb,?_,frame,?_,?_⟩
  · simpa only [width_eq] using big
  · rw [calls_eq]
    exact K.calls_le_batchCalls atlas
  · rw [accept_iff _ _ _ _ _ _ hb.pos,calls_eq,width_eq]
    exact contract

end Interchange.TemplateCost

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTemplateMasks
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FlatAtlas.chart_pack _root_.OAI.Computability.NearSquareRoot.FlatAtlas.length_pack _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.act_add _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.act_ident _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.act_neg _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.act_scale _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.interpret_matrixTape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical reconstruction of rectangle matrices and incidence bounds -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.TemplateMasks

open InterchangeROMRepair.Raw FlatAtlas KernelComputableAddress StageLedger

noncomputable def MaskRepresents {l t : ℕ} (bits : List Bool) (r : Fin t → Rectangle (Fin l)) :=
  ∀ s (i : Fin t) (v : Fin l), (v ∈ if s then (r i).destinations else (r i).sources) ↔
    _root_.OAI.Computability.NearSquareRoot.FlatAtlas.mask bits l t s i v = true

theorem degree_eq {l t : ℕ} (bits : List Bool) (r : Fin t → Rectangle (Fin l))
    (hr : MaskRepresents bits r) (s : Bool) (v : Fin l) :
    degree bits l t s v = Fintype.card (Incident r s v) := by
  rw [degree,← Fin.sum_univ_eq_sum_range]
  change _ = Fintype.card {i : Fin t // v ∈ if s then (r i).destinations else (r i).sources}
  rw [Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [flag,hr s i v]

theorem matrix_eq (p l t : ℕ) [Fact (p+1).Prime] (bits : List Bool) (r : Fin t → Rectangle (Fin l))
    (hr : MaskRepresents bits r) :
    interpret p l l (matrix bits l t) = rectangleMatrix r := by
  rw [matrix,interpret_add,interpret_ident,interpret_mult]
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,rectangleMatrix,Matrix.of_apply,Matrix.one_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hd : i ∈ (r k).destinations ↔ _root_.OAI.Computability.NearSquareRoot.FlatAtlas.mask bits l t true k i = true := hr true k i
  have hs : j ∈ (r k).sources ↔ _root_.OAI.Computability.NearSquareRoot.FlatAtlas.mask bits l t false k j = true := hr false k j
  simp only [interpret,flag,hd,hs]
  cases _root_.OAI.Computability.NearSquareRoot.FlatAtlas.mask bits l t true k i <;> cases _root_.OAI.Computability.NearSquareRoot.FlatAtlas.mask bits l t false k j <;> simp

end Interchange.TemplateMasks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTemplateGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FlatAtlas.chart_pack _root_.OAI.Computability.NearSquareRoot.FlatAtlas.length_pack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # CNumbering the labels and rectangle keys of a finite template

Relabeling replaces each endpoint and chart by the same geometric incidence
in finite ordinal coordinates. It preserves chart words, incidence counts,
rectangle-matrix coefficients, and the factorization supplied by a minor.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.TemplateGeometry

open StageLedger RectangleAtlas

variable {L B : Type} {l t : ℕ} (e : L ≃ Fin l) (k : B ≃ Fin t) (r : B → Rectangle L)

noncomputable def rect [DecidableEq L] (i : Fin t) : Rectangle (Fin l) where
  sources := Finset.univ.filter fun v => e.symm v ∈ (r (k.symm i)).sources
  destinations := Finset.univ.filter fun v => e.symm v ∈ (r (k.symm i)).destinations

variable [DecidableEq L]

theorem mem_side (s : Bool) (v : Fin l) (i : Fin t) :
    v ∈ (if s then (rect e k r i).destinations else (rect e k r i).sources) ↔
      e.symm v ∈ (if s then (r (k.symm i)).destinations else (r (k.symm i)).sources) := by
  cases s <;> simp [rect]

noncomputable def incidentEquiv (s : Bool) (v : Fin l) :
    Incident (rect e k r) s v ≃ Incident r s (e.symm v) where
  toFun i := ⟨k.symm i.1, (mem_side e k r s v i.1).mp i.2⟩
  invFun i := ⟨k i.1, (mem_side e k r s v _).mpr (by simpa using i.2)⟩
  left_inv i := Subtype.ext (k.apply_symm_apply _)
  right_inv i := Subtype.ext (k.symm_apply_apply _)

theorem card_incident [Fintype B] (s : Bool) (v : Fin l) :
    Fintype.card (Incident (rect e k r) s v) = Fintype.card (Incident r s (e.symm v)) :=
  Fintype.card_congr (incidentEquiv e k r s v)

theorem card_hamming_incident {p d : ℕ} [Fact p.Prime]
    (e : HammingLabels p d ≃ Fin l) (k : HammingRectangleKey p d (Fact.out : p.Prime).pos ≃ Fin t)
    (s : Bool) (v : Fin l) :
    Fintype.card (Incident (rect e k (nodeRectangles p d)) s v) ≤
      labelIncidence p d (Fact.out : p.Prime).pos := by
  rw [card_incident]
  exact hamming_incident_le p d _ _ _

noncomputable def endpoint {s : Bool} (u : Endpoint (rect e k r) s) : Endpoint r s :=
  ⟨e.symm u.1, incidentEquiv e k r s u.1 u.2⟩

noncomputable def chart {m : ℕ} : Chart (rect e k r) m → Chart r m
  | .inl (s,j,v) => Chart.label s j (e.symm v)
  | .inr (.inl (j,i)) => Chart.common j (k.symm i)
  | .inr (.inr (.inl ⟨_,u⟩)) => Chart.prepare (endpoint e k r u)
  | .inr (.inr (.inr (j,⟨_,u⟩))) => Chart.localMap j (endpoint e k r u)

noncomputable def catalog {a m b : ℕ} (w : AddressROM.Catalog r a m b) : AddressROM.Catalog (rect e k r) a m b :=
  fun c => w (chart e k r c)

theorem valid_tests [Fintype L] [Fintype B] {a m b : ℕ} (w : AddressROM.Catalog r a m b) :
    AddressROM.valid w = true ↔
    (∀ c, AddressROM.shapeOK w c = true) ∧
      (∀ s j u, AddressROM.edgeOK w s j u = true) ∧ ∀ j v, AddressROM.pivotOK w j v = true :=
  decide_eq_true_iff

theorem valid_catalog [Fintype L] [Fintype B] {a m b : ℕ} (w : AddressROM.Catalog r a m b)
    (hw : AddressROM.valid w = true) : AddressROM.valid (catalog e k r w) = true := by
  obtain ⟨hs,he,hp⟩ := (valid_tests r w).mp hw
  apply (valid_tests (rect e k r) _).mpr
  refine ⟨?_,fun s j u => he s j (endpoint e k r u),fun j v => hp j (e.symm v)⟩
  intro c
  rcases c with ⟨s,j,v⟩ | ⟨j,i⟩ | ⟨s,u⟩ | ⟨j,s,u⟩
  all_goals exact hs (chart e k r _)

theorem rectangleMatrix_apply [Fintype B] {K : Type} [Field K] (v u : Fin l) :
    rectangleMatrix (K:=K) (rect e k r) v u = rectangleMatrix (K:=K) r (e.symm v) (e.symm u) := by
  classical
  simp only [rectangleMatrix, Matrix.of_apply, e.symm.injective.eq_iff]
  congr 1
  apply Fintype.sum_equiv k.symm
  intro i
  simp [rect]

/-- Both orientations of an ordinal rectangle family in the flat mask's
physical order, including an empty label or key space. -/
noncomputable def maskBits (r : Fin t → Rectangle (Fin l)) : List Bool :=
  List.ofFn fun i : Fin (2*t*l) =>
    let p := (ordinal l t).symm i
    decide (p.2 ∈ if p.1.1 then (r p.1.2).destinations else (r p.1.2).sources)

@[simp] theorem length_maskBits (r : Fin t → Rectangle (Fin l)) :
    (maskBits r).length = 2*t*l := List.length_ofFn

theorem represents_maskBits (r : Fin t → Rectangle (Fin l)) :
    FlatAtlas.Represents (maskBits r) r := by
  intro s j v
  unfold FlatAtlas.mask
  rw [← ordinal_val s j v]
  simp [maskBits, List.getD]

section Minor
variable {K : Type} [Field K] [DecidableEq K] {h : ℕ}

theorem valid_rect_minor [Fintype B] [Fintype L] (c : MinorROM.Code L K h)
    (hc : MinorROM.valid (rectangleMatrix r) c = true) :
    MinorROM.valid (rectangleMatrix (rect e k r)) (minor e c) = true := by
  have eq : rectangleMatrix (K:=K) (rect e k r) =
      (rectangleMatrix r).submatrix e.symm e.symm := by
    ext v u
    exact rectangleMatrix_apply e k r v u
  rw [eq]
  exact valid_minor e _ c hc

end Minor
end Interchange.TemplateGeometry

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTemplateExists
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of a passing interchange ROM

Number the labels and rectangles of the contracted Hamming frame and encode
its two incidence masks, address catalog, and selected rank minor in that
numbering. The repair-table witness uses the same odd characteristic and
the same number of main coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open InterchangeROMRepair

theorem exists_valid (j threshold : ℕ) : ∃ x : Data, x.Valid j threshold := by
  classical
  obtain ⟨p,hp,odd,m,hm,k,stage⟩ := TemplateCost.exists_frame j threshold
  cases p with
  | zero => omega
  | succ p =>
    let := hp
    obtain ⟨_,atlas,b,prime,above,⟨frame⟩,_,contract⟩ := stage
    let L := HammingLabels (p+1) k
    let B := HammingRectangleKey (p+1) k hp.out.pos
    let n := Fintype.card L
    let t := Fintype.card B
    let e := Fintype.equivFin L
    let d := Fintype.equivFin B
    let r := nodeRectangles (p+1) k
    let ord := TemplateGeometry.rect e d r
    let bits := TemplateGeometry.maskBits ord
    let a := hammingReserve (p+1) k
    let h := (hammingLabelMatrix (p+1) (2^k)).rank
    let inc := labelIncidence (p+1) k hp.out.pos
    have repr : FlatAtlas.Represents bits ord := TemplateGeometry.represents_maskBits ord
    have native : TemplateMasks.MaskRepresents bits ord := fun s v w => (repr s v w).symm
    have deg (s : Bool) (u : Fin n) : TemplateMasks.degree bits n t s u ≤ inc :=
      (TemplateMasks.degree_eq bits ord native s u).trans_le (TemplateGeometry.card_hamming_incident e d s u)
    obtain ⟨ws,validW,_⟩ := AddressROM.complete prime.one_lt frame
    have vord := TemplateGeometry.valid_catalog e d r ws validW
    obtain ⟨charts,vcharts,_,_⟩ := FlatAtlas.exists_table_of_catalog repr prime.one_lt _ vord
    obtain ⟨c,hc⟩ := MinorROM.complete (hammingLabelMatrix (p+1) (2^k))
    have hmtrx : rectangleMatrix (K:=ZMod (p+1)) r = hammingLabelMatrix (p+1) (2^k) :=
      rectangleMatrix_hammingRectangle _ _
    have hnum : MinorROM.valid (Raw.interpret p n n (TemplateMasks.matrix bits n t))
        (TemplateGeometry.minor e c) = true := by
      rw [TemplateMasks.matrix_eq p n t bits ord native]
      exact TemplateGeometry.valid_rect_minor e d r c (hmtrx.symm ▸ hc)
    obtain ⟨rs,cs,mid,hr,hc',check⟩ := NumericMinor.exists_encoding _ _ hnum
    obtain ⟨tape,htape⟩ := Raw.exists_valid hp.out odd hm
    have pos : 0 < n := by
      apply Fintype.card_pos_iff.mpr
      exact ⟨fun _ _ => ⟨0, by positivity⟩⟩
    let x : Data := (([p+1,b,m,a,n,t,h,inc],bits),charts,rs,cs,mid,tape)
    refine ⟨x,?_,?_,check,vcharts,htape,contract⟩
    · exact ⟨hp.out,odd,prime,(le_max_left _ _).trans_lt above,(le_max_right _ _).trans_lt above,hm,pos,hr,hc'⟩
    · exact ⟨fun v hv => deg false ⟨v,hv⟩,fun v hv => deg true ⟨v,hv⟩⟩

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTemplateSelect
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.RepairSearch.tableEnc _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective, uniform selection of all recursive interchange instructions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

theorem hasCode (j t : ℕ) : ∃ n, Valid j t (enumerate n) := by
  obtain ⟨x,h⟩ := exists_valid j t
  exact ⟨Encodable.encode x, by simpa only [enumerate_encode] using h⟩

/-- The code of the first passing finite ROM. The termination proof uses
the Hamming construction; each iteration only tests the supplied numeral. -/
noncomputable def first (j threshold : ℕ) := Nat.find (hasCode j threshold)

noncomputable def select (j threshold : ℕ) := enumerate (first j threshold)

theorem selected_valid (j threshold : ℕ) : Valid j threshold (select j threshold) :=
  Nat.find_spec (hasCode j threshold)

theorem computable_first : Computable₂ first := by
  let test (s n : ℕ) := decide (Valid (Nat.unpair s).1 (Nat.unpair s).2 (enumerate n))
  have htest : Primrec₂ test := (primrec_valid
    ((Primrec.fst.comp Primrec.unpair).comp Primrec.fst)
    ((Primrec.snd.comp Primrec.unpair).comp Primrec.fst)
    (primrec_enumerate.comp Primrec.snd)).decide.to₂
  have hex (s : ℕ) : ∃ n, test s n = true := by
    obtain ⟨n,h⟩ := hasCode (Nat.unpair s).1 (Nat.unpair s).2
    exact ⟨n,decide_eq_true h⟩
  obtain ⟨pick,hpick,h⟩ := NearSquareRoot.Generator.first_certificate test htest.to_comp hex
  apply (hpick.comp₂ Primrec₂.natPair.to_comp).of_eq
  rintro ⟨j,t⟩
  obtain ⟨hit,minimal⟩ := h (Nat.pair j t)
  have good : Valid j t (enumerate (pick (Nat.pair j t))) := by simpa [test] using hit
  apply Nat.le_antisymm _ (Nat.find_min' (hasCode j t) good)
  by_contra! above
  have before := minimal _ above
  have hbad : ¬ Valid j t (enumerate (first j t)) := by simpa [test, first] using before
  exact hbad (selected_valid j t)

theorem computable_select : Computable₂ select := primrec_enumerate.to_comp.comp₂ computable_first

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateJointParameters
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Joint computed Fourier, interchange and reserve parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Filter DigitPacking KernelPass.ComputableSyntax Controlled

noncomputable def signedTemplate (p : Guess) : Raw := computable_midpoint_templates.choose (exponent p)

/-- The last degree is a fixed polynomial bound on the compact serialized
CRT ticket. It does not vary with the outer template or any guessed reserve. -/
noncomputable def addressCut (ticketDegree : ℕ) (p : Guess) :=
  baseWidth + rawPrecisionCutoff (signedTemplate p) + FixedLayer.walshTemplateCut (positionCutoff p) (signedTemplate p) +
    boxCutoff (exterior p) 2 +
    boxCutoff (4*exterior p*(ticketDegree+1)) 0

noncomputable def inputCut (ticketDegree : ℕ) (p : Guess) := widthGuard 2 (addressCut ticketDegree p)

theorem inputCut_ge_two (degree : ℕ) (p : Guess) : 2 ≤ inputCut degree p := (widthGuard_ge ..).1

theorem accepted_width {degree n : ℕ} {p : Guess} (h : inputCut degree p ≤ n) :
    Directory n ∧ 1024+rawPrecisionCutoff (signedTemplate p) ≤ addressBits n ∧
      SynchronizedPermutationBudget.BoxPasses (addressBits n) (exterior p) 2 := by
  have big := widthGuard_addressBits h
  dsimp [addressCut] at big
  have hbase : CoprimeBox.eventually_valid.choose ≤ baseWidth := le_max_left ..
  have valid := CoprimeBox.eventually_valid.choose_spec (addressBits n) (by omega)
  exact ⟨valid,by omega,boxPasses_of_cutoff (by omega) valid⟩

theorem accepted_walsh {degree n : ℕ} {p : Guess} (h : inputCut degree p ≤ n) :
    4 ≤ (box n).length ∧ FixedLayer.walshTemplateCut (positionCutoff p) (signedTemplate p) ≤ addressBits n := by
  obtain ⟨shape,hk,_⟩ := accepted_width h
  have big := widthGuard_addressBits h
  dsimp [addressCut] at big
  exact ⟨SynchronizedBlocks.four_le_length shape (SynchronizedBlocks.three_width_lt (by omega)),by omega⟩

theorem accepted_native {degree n : ℕ} {p : Guess} (h : inputCut degree p ≤ n)
    {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) {b depth slot Q : ℕ}
    (sel : Fin b → Fin (CRTTable.targetOrder (box n).length depth).length)
    (card : b ≤ blocksPerBatch (addressBits n) 4 (CRTBudget.stride (addressBits n)))
    (scale : Q ≤ (addressBits n+1)^degree) :
    CRTBudget.NativeAdmission sel (addressBits n) slot (addressBits n/16) (exterior p) Q ρ := by
  let k := addressBits n
  have big := widthGuard_addressBits h
  dsimp [addressCut] at big
  have shape := (accepted_width h).1
  have bas : (eventually_atTop.mp (CRTBudget.eventually_layout_room 0 0)).choose ≤ baseWidth := le_max_right ..
  have guard := ((eventually_atTop.mp (CRTBudget.eventually_layout_room 0 0)).choose_spec k
    (by dsimp [k]; omega)).1
  have hk : 16 ≤ k := by dsimp [k]; omega
  have hd : boxCutoff (4*exterior p*(degree+1)) 0 ≤ k := by dsimp [k]; omega
  have room := boxRoom_of_cutoff hd
  have wide : BoxScale.width k ≤ CRTBudget.stride k := le_max_right ..
  have res : 32*(k/16+payloadBits 2 k) ≤ 3*k := by
    unfold SynchronizedPermutationBudget.width at room
    unfold payloadBits
    omega
  have half : 2*BoxScale.width k ≤ k := by omega
  apply CRTBudget.native_admission (k := k) (by omega) h₀ h₁ shape sel half guard card res (by omega)
  apply (CRTBudget.payload_of_polynomial_scale (k := k) (D := exterior p) (by omega) scale).trans
  have g := room.2
  unfold payloadBits at g ⊢
  have e : 4*exterior p*(degree+1)*Nat.clog 2 (k+1) = 4*(exterior p*(degree+1)*Nat.clog 2 (k+1)) := by ring
  rw [e] at g
  omega

theorem directory (e : ℕ) (p : Guess) (i : LargeInput (inputCut e p)) :
    Directory i.val.width := (accepted_width i.property).1

theorem axes (e : ℕ) (p : Guess) (i : LargeInput (inputCut e p)) :
    4 ≤ (box i.val.width).length := (accepted_walsh i.property).1

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTJoint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concrete CRT batches at the common computable acceptance threshold -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Joint

open IntegerMultiplication Code Space DigitPacking FixedPoint Controlled CRTDispatch
open CandidateParameters EffectiveBoundedTask

noncomputable section

noncomputable abbrev N (degree : ℕ) (p : Guess) (i : LargeInput (inputCut degree p)) := i.val.width
noncomputable abbrev Job (degree : ℕ) (inv : Bool) (p : Guess) := Half.KernelIndex (N degree p) inv

theorem valid (degree : ℕ) (p : Guess) (i : LargeInput (inputCut degree p)) : Directory (N degree p i) :=
  (accepted_width i.property).1

theorem capPos (degree : ℕ) (p : Guess) (i : LargeInput (inputCut degree p)) :
    0 < Cap (addressBits (N degree p i)) := by
  let empty : Fin 0 → Fin (CRTTable.targetOrder (box i.val.width).length 0).length := Fin.elim0
  exact (accepted_native i.property (ρ := 0) le_rfl zero_le_one (slot := 0) (Q := 0)
    empty (Nat.zero_le _) (Nat.zero_le _)).capacity_pos

variable (degree : ℕ) (pos : 0 < degree) (rho : Guess → ℝ) (h₀ : ∀ p, 0 ≤ rho p) (h₁ : ∀ p, rho p ≤ 1)
variable (inv : Bool) (p : Guess)

include pos h₀ h₁ in
theorem eligible (z : Job degree inv p) :
    let k := addressBits (N degree p z.1.1)
    let s := z.1.2.1.val
    CRTBudget.NativeAdmission (selection (box (N degree p z.1.1)) s.1.val k s.2.2 z.2.1.val)
      k s.2.2 (k/16) (exterior p) k (rho p) := by
  dsimp only
  let k := addressBits (N degree p z.1.1)
  have one : (k+1)^1 ≤ (k+1)^degree := Nat.pow_le_pow_right (Nat.succ_pos _) pos
  exact accepted_native z.1.1.property (h₀ p) (h₁ p) _
    (selected_count (capPos _ _ _) _ _ _) ((Nat.le_succ k).trans (by simpa using one))

noncomputable def site (z : Job degree inv p) : Site (rho p) inv :=
  let h := eligible degree pos rho h₀ h₁ inv p z
  { n := N degree p z.1.1, valid := valid degree p z.1.1, stage := z.1.2.1.val,
    generated := z.1.2.1.property, β := z.2.1
    admit := { h with payload := by simp [payloadBits] }
    values := Benes.scatter z.2.2 (pack (valid degree p z.1.1) z.1.2.1.val z.1.2.2) }

end
end FixedCandidate.CRTStream.Joint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEmit
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the chronological sequence of batched half-stage descriptors -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermDirectory

open IntegerMultiplication Code Staff Strip Carry SynchronizedPermutationBudget

noncomputable abbrev HalfTicket := Bool × Tally
noncomputable abbrev BatchTicket := HalfTicket × Tally

/-- The numerical half-stage and batch in the unary representation expected by
the position and switch table compiler. -/
noncomputable def batchTicket (a : (Bool × ℕ) × ℕ) : BatchTicket := ((a.1.1,tally a.1.2),tally a.2)

end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepBranch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact permutation branch of the framed Fourier interpreter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1800000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking FixedLayerTickets
open ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram Matrix
open scoped Matrix

/-- The literal output record at a tape address reads its source from the
generated block table, for both normal and adjoint schedule tickets. -/
noncomputable def permutedRow {n : ℕ} (h : Directory n) (hd : 4 ≤ (box n).length) (r : PermDirectory.Directed)
    (v : FixedCandidate.Array n) : FixedCandidate.Array n :=
  letI := BoxFin.modulus_neZero h
  v ∘ BoxFin.permutationSource h hd (PermDirectory.localSource h r)

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Completing the permutation branch from its native batched switch command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 2200000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking FixedLayerTickets
open ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram BoxFin PermutationSweep
open SynchronizedPermutationBudget (order)
open Benes (PackedAddress)

variable {I : Type} (n : I → ℕ) (h : ∀ i, Directory (n i)) (dir : I → Bool)

/-- Valid input row at the permutation branch of the two-bit decoder. -/
noncomputable abbrev PermutationRow := {e : RowInput n h dir // HasKind n h dir .permutation e}

namespace PermutationRow

variable {n h dir}

noncomputable def key (e : PermutationRow n h dir) : PermDirectory.Query :=
  (dir e.val.instanceIndex,tally (addressBits (n e.val.instanceIndex)),tally e.val.position.val)

theorem tag (e : PermutationRow n h dir) :
    (directedPlan (rowKey n dir e.val.instanceIndex))[e.val.position.val].2.1 = kindCode .permutation := by
  simpa only [HasKind,RowInput.ticket,header_at] using e.property

end PermutationRow

/-- Actual directory call, including the current location of every coefficient
after previous passes. -/
noncomputable abbrev PermutationBatch :=
  (e : PermutationRow n h dir) ×
    {a // a ∈ order (addressBits (n e.val.instanceIndex)) ((box (n e.val.instanceIndex)).length/4)} ×
    Equiv.Perm (PackedAddress Unit (physicalWidth (box := box (n e.val.instanceIndex))))

namespace PermutationBatch

variable {n h dir} (z : PermutationBatch n h dir)

noncomputable def descriptor (D : ℕ) : Benes.PackedBatchHeader.PlacedHeader :=
  Benes.PackedBatchHeader.placedHeader (tally D, z.1.key, PermDirectory.batchTicket z.2.1.val)

noncomputable def switch :=
  let e := z.1
  let k := addressBits (n e.val.instanceIndex)
  let w := physicalWidth (box := box (n e.val.instanceIndex))
  let a := z.2.1.val
  Benes.batchStage (fun b => b.val / SynchronizedPermutationBudget.capacity k) w
    (fun _ : Unit => PermDirectory.switchTable (dir e.val.instanceIndex) e.val.position.val) a.1 a.2

variable (hd : ∀ i, 4 ≤ (box (n i)).length)

noncomputable def rank :=
  let e := z.1
  let _ := modulus_neZero (h e.val.instanceIndex)
  packedRecord (h e.val.instanceIndex) (hd e.val.instanceIndex)

noncomputable def current := Benes.scatter z.2.2 (z.1.val.payload ∘ (rank z hd).symm)
noncomputable def after := Benes.scatter (switch z) (current z hd)

end PermutationBatch

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPermutationRunPoint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A live Fourier batch as an input to the universal native switch program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer.PermutationBatch
open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking
open SynchronizedPermutationBudget SynchronizedLayers.ScheduleProgram
open Benes.PackedBatchHeader (PassPoint)

noncomputable section

variable {I : Type} {n : I → ℕ} {h : ∀ i, FixedCandidate.Directory (n i)} {dir : I → Bool}
  (z : PermutationBatch n h dir) (hd : ∀ i, 4 ≤ (box (n i)).length)
  {D : ℕ} (big : ∀ i, BoxPasses (addressBits (n i)) D 2)

/-- Read the actual row, switch depth and batch number of the generated Fourier
ticket. The membership proof supplies the native interpreter's range checks. -/
noncomputable def point : PassPoint where
  k := addressBits (n z.1.val.instanceIndex)
  D := D
  dir := dir z.1.val.instanceIndex
  row := z.1.val.position
  kind := z.1.tag
  budget := big z.1.val.instanceIndex
  long := hd z.1.val.instanceIndex
  side := z.2.1.val.1.1
  depth := ⟨z.2.1.val.1.2,(batch_bounds z.2.1.property).1⟩
  batch := ⟨z.2.1.val.2,(batch_bounds z.2.1.property).2⟩

end
end FixedLayer.PermutationBatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepBeads
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unframed Fourier record arrays and the native binary-address cloth -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer
open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking PermutationSweep
open PhysicalWalsh.PositionCloth
open _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask (bare_count)

noncomputable section
section Bounded
variable {I : Type} {A : I → Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
  (rank : (i : I) → Fin (2^addressBits (n i)) ≃ A i)

/-- Replacing each marked record by a bead row retains the same natural address order. -/
noncomputable abbrev batchCloth (v : (i : I) → A i → Record (addressBits (n i))) :=
  CRTStream.clothRows n (fun i => v i ∘ rank i)

end Bounded

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPermutationRunData
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The native switch on an actual Fourier interpreter batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
noncomputable section
namespace FixedLayer
open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking ShortFourier.BatchWord
open Controlled.PositionProgram SynchronizedPermutationBudget
open Benes.PackedBatchHeader (PassPoint)

namespace PermutationBatch
variable {I : Type} {n : I → ℕ} {h : ∀ i, FixedCandidate.Directory (n i)} {dir : I → Bool}
  (z : PermutationBatch n h dir) (hd : ∀ i, 4 ≤ (box (n i)).length)
  {D : ℕ} (big : ∀ i, BoxPasses (addressBits (n i)) D 2)

/-- At this index the native routine sees all coefficient records as currently
ordered by earlier switches on the same Fourier row. -/
noncomputable def input : PassPoint.Input := ⟨point z hd big,current z hd⟩

end PermutationBatch

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPermutationRunDataEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective raw Fourier batches with measured time and workspace -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking EffectiveBoundedTask
open SynchronizedPermutationBudget Controlled.PositionProgram
open Benes.PackedBatchHeader (PassPoint)

variable {P : Type} [Primcodable P] {I : P → Type}
  (n : (p : P) → I p → ℕ) (h : ∀ p i, Directory (n p i)) (dir : (p : P) → I p → Bool)
  (D : P → ℕ) (hd : ∀ p i, 4 ≤ (box (n p i)).length) (hn : ∀ p i, 2 ≤ n p i)
  (big : ∀ p i, BoxPasses (addressBits (n p i)) (D p) 2)

noncomputable abbrev BatchState (p : P) := PermutationBatch (n p) (h p) (dir p)

/-- Restrict the physical command for one candidate to its own declared reserve.
Each value still contains its actual switch tables, address widths and coefficients. -/
noncomputable abbrev NativePass (D : ℕ) := {s : PassPoint.Input // s.1.D = D}

noncomputable def BatchState.sample {p : P} (z : BatchState n h dir p) : NativePass (D p) :=
  ⟨z.input (hd p) (big p),rfl⟩

/-- Cost of the physical table, including its actual payload, on a single pass. -/
noncomputable def nativeWork (η : ℝ) (x : PassPoint) :=
  x.volumeB * (positionFactor η x.k + rowFactor x.k η + 1)

noncomputable def extend {D : ℕ} (m : NativePass D → ℕ) (u : PassPoint.Input) :=
  if hD : u.1.D = D then m ⟨u,hD⟩ else 0

/-- Even an inaccurate candidate has a finite measured budget on each operand
width. The maximum ranges over all possible coefficient values and pass indices. -/
noncomputable def passMaximum {D : ℕ} (m : NativePass D → ℕ) (N : ℕ) :=
  PassPoint.maximumAt (addressBits N) D (extend m)

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPlan
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-candidate transform program from physical opcode semantics

The physical branch at a ticket updates the array in packed address order.
The program translates the incoming and outgoing records through the fixed
directory equivalence. Its exact isometry at tick `t` is the matrix of ticket
`length - 1 - t` in the generated directed word.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code DigitPacking FixedPoint FixedCandidate Matrix WithLp
  SynchronizedLayers.ScheduleProgram ShortFourier ShortFourier.BatchWord ProductMatrixLayers
  SynchronizedPadding ResidueFourier ProductRecovery

noncomputable section

noncomputable abbrev tickets (n : ℕ) (dir : Bool) := directedPlan (dir,tally (addressBits n))

variable {n : ℕ} (h : Directory n) (hd : 4 ≤ (FixedCandidate.box n).length)

noncomputable def ticketMatrix (r : Bool × Row SlotDescriptor) : Matrix (FixedCandidate.Axis n) (FixedCandidate.Axis n) ℂ :=
  letI := BoxFin.modulus_neZero h
  boxRow (physicalLayout h) hd r

/-- Required numerical guarantee from a physical branch. Both terms use
the padded residue grid on which the exact Fourier matrix acts. -/
noncomputable def TicketError (dir : Bool) (out : Fin (tickets n dir).length → Array n → Array n) : Prop :=
  letI := BoxFin.modulus_neZero h
  ∀ (j : Fin (tickets n dir).length) (x : Array n), working h x →
    ‖recordArray (out j x ∘ index h) -
      toLp 2 (ticketMatrix h hd (tickets n dir)[j.val] *ᵥ (fun z => recordArray (x ∘ index h) z))‖ ≤
        1/(2:ℝ)^(50*addressBits n)

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshPackedProfile
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The effective Walsh row profile from named packed programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint DigitPacking Filter
open PhysicalWalsh PhysicalWalsh.GatherProgram PhysicalWalshNode KernelPass
  KernelPass.ComputableSyntax PhysicalWalshCompile.Dispatch EffectiveBoundedTask
  CommonRegisters GeneratorSyntax

/-- A good tuple supplies a packed time and space estimate for its own
recursive piece command, with constants allowed to depend on the tuple. -/
noncomputable def PackedPieceRate {num den : ℕ} {r : Raw} (sel : Selected num den r) (piece : Cmd) (ρ : ℝ) : Prop :=
  let hw : 0 < (dimensions r).2 := (show 0 < 2 by decide).trans_le sel.wide
  ∃ (B c : ℝ) (K d : ℕ), 0 ≤ B ∧ 0 ≤ c ∧
    Runs piece (fun v : PhysicalWalshNode.Admitted hw sel.plan =>
      pieceTimeBound ((dimensions r).1+1) sel.plan.calls ρ B RouterClock.logWidth
        (envelopeSetup K d (fun _ => 0)) v.val.shape)
      (fun v => pieceSpaceBound ((dimensions r).1+1) c (envelopeSetup K d (fun _ => 0)) v.val.shape)
      (rawInput hw sel.plan) (rawOutput hw sel.plan)

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshCompiler
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From the physical XOR opcodes to both costs of the same compiled piece -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1500000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code Space FixedPoint KernelPass KernelPass.ComputableSyntax
open PhysicalWalsh PhysicalWalshNode PhysicalWalshCompile PhysicalWalshCompile.Dispatch
open CommonRegisters GeneratorSyntax EffectiveBoundedTask

/-- A closed physical estimate for the controlled routing opcodes in one
selected file. The local estimates may use any sufficient reserve degree. -/
noncomputable def SharpXorCosts (flat : Raw → Op → Cmd) (r : Raw) (ρ : ℝ) (D : ℕ) : Prop :=
  let a := (dimensions r).1
  let W := (dimensions r).2
  ∃ d ≥ D, ∃ (extra : PhysicalWalshNode.Shape → ℕ) (c : ℝ), 0 ≤ c ∧
    Dispatch.XorRuns flat a W r.2 (nodeScan a W d extra) (nodeArena a W d) ∧
    ∀ t, withinWidth (a+1) t → (extra t : ℝ) ≤
      localTime (a+1) ρ c (RouterClock.logWidth t.w) 0 t.level (bitVolume (a+1) t)

noncomputable def TotalXorCosts (flat : Raw → Op → Cmd) (r : Raw) : Prop :=
  ∃ scan arena, Dispatch.XorRuns flat (dimensions r).1 (dimensions r).2 r.2 scan arena

noncomputable def TotalPiece {num den : ℕ} {r : Raw} (sel : Selected num den r) (c : Cmd) : Prop :=
  let hw : 0 < (dimensions r).2 := (show 0<2 by decide).trans_le sel.wide
  ∃ time space, Runs c time space (rawInput hw sel.plan) (rawOutput hw sel.plan)

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHaloAuto
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Automatic filling from the first binary stock record -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Ticket
open IntegerMultiplication Code Strip Strip.Dims Loom Adic
open BinaryHalo CommonRegisters Space BoxMaskedRecords

noncomputable section

noncomputable abbrev denseChart (x : Ticket) := nativeView x.grid x.grid.D 2 x.n x.P x.G x.B rfl rfl rfl rfl
noncomputable abbrev haloChart (x : Ticket) := nativeView x.grid x.grid.E x.b x.e x.P x.G x.B rfl rfl rfl rfl

theorem count_dense (x : Ticket) : x.rows.count = x.grid.denseVolume := by
  have H := congrArg List.length (((denseChart x).route fun _ => ()).trans (series_tab _))
  simpa only [Series.card,stream,List.length_ofFn,Shape.denseVolume] using H

theorem dense_pos (x : Ticket) : 0 < x.rows.count := by
  rw [count_dense, Shape.denseVolume]
  obtain ⟨hP,hD,hG,hB,_⟩ := grid_good x
  positivity

/-- The first genuine record, in the native binary order. -/
noncomputable def firstRow (x : Ticket) : DenseKey x := x.rows.index.symm ⟨0,dense_pos x⟩

noncomputable def extendFirst {A : Type} (x : Ticket) (f : DenseKey x → A) : HaloKey x → A :=
  BinaryHalo.extend (denseChart x).cast (haloChart x).cast (f (firstRow x)) f

theorem extendFirst_prop {A : Type} (x : Ticket) (f : DenseKey x → A) (Q : A → Prop)
    (h : ∀ i, Q (f i)) (j : HaloKey x) : Q (extendFirst x f j) := extend_prop _ _ Q (h _) h j

variable (f : (x : Ticket) → DenseKey x → Tree) (w : Ticket → ℕ)
variable (sized : ∀ x i, (f x i).count ≤ w x)

noncomputable def autoInput (grow : Bool) (x : Ticket) : Tree := .fork (send x.grid.header)
  (if grow then stripe x.rows (f x) else stripe x.haloStock (extendFirst x (f x) ∘ swapper _ _ _))

noncomputable def autoOutput (grow : Bool) (x : Ticket) : Tree :=
  if grow then stripe x.haloStock (extendFirst x (f x)) else stripe x.rows (f x ∘ swapper _ _ _)

theorem dense_len (x : Ticket) : x.rows.count ≤ x.total := by
  rw [count_dense]; unfold Shape.denseVolume total Shape.volume; gcongr <;> exact (grid_good x).hDE

theorem halo_len (x : Ticket) : x.haloStock.count = x.total := by
  have H := congrArg List.length (((haloChart x).route fun _ => ()).trans (series_tab _))
  simpa only [Series.card,stream,List.length_ofFn,Shape.volume] using H

theorem first_of_list (x : Ticket) : (x.rows.tab (f x)).headD (.atom false) = f x (firstRow x) := by
  let j : Fin x.rows.count := ⟨0,dense_pos x⟩
  have hj : j.val < (x.rows.tab (f x)).length := by simpa only [Series.card] using j.isLt
  rw [List.headD_eq_head?_getD,List.head?_eq_getElem?,List.getElem?_eq_getElem hj]
  exact x.rows.get (f x) j hj

noncomputable def desc (grow : Bool) (x : Ticket) : BinaryHalo.Packet where
  shape := x.grid
  good := grid_good x
  width := w x
  rows := if grow then x.rows.tab (f x) else x.haloStock.tab (extendFirst x (f x) ∘ swapper _ _ _)
  fill := f x (firstRow x)
  length_le := by
    cases grow
    · simpa only [Bool.false_eq_true,ite_false, if_false,Series.card] using (halo_len x).le
    · simpa only [ite_true, if_true,Series.card] using dense_len x
  sized := by
    intro t ht
    cases grow
    · obtain ⟨j,rfl⟩ := (x.haloStock.elements _ _).mp ht
      exact extendFirst_prop x (f x) (fun t => t.count ≤ w x) (sized x) _
    · obtain ⟨j,rfl⟩ := (x.rows.elements _ _).mp ht
      exact sized x j
  fill_sized := sized x _

theorem filled (x : Ticket) :
    BinaryHalo.output true (desc f w sized true x) = autoOutput f true x := by
  simp only [BinaryHalo.output,desc,autoOutput,ite_true, if_true,stripe_eq]
  rw [(denseChart x).route,series_tab,expandWith_stream (grid_good x).hDE,(haloChart x).route,series_tab]
  apply congrArg (fun g => send (stream g)); funext y; simp [extendFirst,extend]

theorem cropped (x : Ticket) :
    BinaryHalo.output false (desc f w sized false x) = autoOutput f false x := by
  simp only [BinaryHalo.output,desc,autoOutput,Bool.false_eq_true,ite_false, if_false,stripe_eq]
  rw [(haloChart x).route,series_tab,compress_stream (grid_good x).hDE,(denseChart x).route,series_tab]
  apply congrArg (fun g => send (stream g)); funext y
  have hy : occupied (swap (embed (grid_good x).hDE y)) := ⟨y.2.2.2.1.isLt,y.2.1.isLt⟩
  change extendFirst x (f x) ((haloChart x).cast (swap (embed (grid_good x).hDE y))) =
    f x ((denseChart x).cast (swap y))
  simp only [extendFirst,extend,Function.comp_apply,Equiv.symm_apply_apply,padded,hy,↓reduceDIte]
  rfl

include sized

/-- Uniform scan, including physical selection and duplication of the first record. -/
theorem auto_task (grow : Bool) : Task (autoCost w) (autoInput f grow) (autoOutput f grow) := by
  have run := (BinaryHalo.task grow).on (desc f w sized grow)
  cases grow
  · exact run.conform (fun _ => rfl) (fun x => by simp only [autoInput, Bool.false_eq_true, ite_false, if_false,stripe_eq]; rfl) (cropped f w sized)
  · let src (x : Ticket) := (x.grid.header, x.rows.tab (f x))
    have select : Easy (fun a : BinaryHalo.Header × List Tree => (a.1,a.2,a.2.headD (.atom false))) :=
      Easy.fst.pair (Easy.snd.pair (Easy.snd.compose (Iter.leader _)))
    have pre := select.on src
    have pre' : Task (fun x => size (src x)) (autoInput f true) (fun x => BinaryHalo.input true (desc f w sized true x)) :=
      pre.conform (fun _ => rfl) (fun x => by change _ = Tree.fork _ (stripe _ _); rw [stripe_eq]; rfl)
        (fun x => by change send (x.grid.header, x.rows.tab (f x), (x.rows.tab (f x)).headD (.atom false)) = _; rw [first_of_list]; rfl)
    have scan := pre'.compose (run.conform (fun _ => rfl) (fun _ => rfl) (filled f w sized))
    apply scan.bound 18
    intro x
    have H := BinaryHalo.input_count_le (desc f w sized true x) false
    change size (src x) ≤ 16*(autoCost w x+1) at H
    change size (src x) + autoCost w x + 1 ≤ 18*(autoCost w x + 1)
    omega

theorem autoInput_count_le (grow : Bool) (x : Ticket) :
    (autoInput f grow x).count ≤ 16*(autoCost w x+1) := by
  have hi := BinaryHalo.input_count_le (desc f w sized grow x) false
  cases grow <;> simpa [autoInput,BinaryHalo.input,BinaryHalo.cost,autoCost,desc] using hi

/-- Both directions are physical subroutines charged to the binary data and the compact descriptor.
The row widths may include any fixed polynomial descriptor padding allowed by the native stage. -/
theorem auto_rip {k C : ℕ} (hw : ∀ x, w x ≤ C*(x.w+pad k x+1)) (grow : Bool) :
    Rip regime total (fun x => x.w) (autoInput f grow) (autoOutput f grow) :=
  halo_task_rip hw (halo_alive w hw (autoInput_count_le f w sized grow)) (auto_task f w sized grow)

end
end InterchangeROMBinary.Ticket

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryRequest
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A canonical native request for each binary interchange packet -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Ticket

open IntegerMultiplication Code Strip Strip.Dims Loom Adic
open NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request

open _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.Ticket (halo_len)

noncomputable section

/-- The request has the native field radix, width and canonical numerical
alphabet. A missing halo position receives a copy of a genuine record. -/
noncomputable def request (k : ℕ) (x : Ticket) : Request x.b :=
  ⟨x.P,x.G,x.B,x.e,pad k x+x.w,x.extendFirst (recordTree k x)⟩

theorem request_volume (k : ℕ) (x : Ticket) :
    (x.request k).recordVolume = x.total*(pad k x+x.w+1) := by
  change x.haloStock.count * _ = _
  rw [halo_len]
  rfl

theorem request_valid (k : ℕ) {p : ℕ} (hp : 2 ≤ p) (x : Ticket) :
    Packed (fun z : ZMod p => InterchangeROMTable.numeral z.val) (x.request k) ∧ Thick k (x.request k) := by
  refine ⟨⟨fun d hd => ⟨(x.admissible d hd).1,(x.admissible d hd).2.trans x.large⟩,
    (width_bounds x.radix_ok x.n).1,?_⟩,?_⟩
  · intro a
    apply x.extendFirst_prop (recordTree k x) (record _ (pad k x+x.w)) _ a
    intro i
    simpa only [recordTree,x.exactWidth] using InterchangeBeadConvert.record_padded hp (pad k x) (x.bits i)
  · change (Nat.log 2 x.haloStock.count+1)^k ≤ pad k x+x.w+1
    rw [halo_len]
    have := pad_thick k x
    omega

end
end InterchangeROMBinary.Ticket

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryParts
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed programs around the selected native radix command

The outer header is saved while the native command is running. Both adapters
are single programs for all radices, geometries and payloads, at each fixed
thickness exponent of the native stage.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Ticket

open IntegerMultiplication Code Strip Strip.Dims Loom Adic
open NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
open NearSquareRoot.PhysicalWalsh

open _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.Ticket (dense_len)
open _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.Ticket (dense_pos)

noncomputable section

theorem lift_dense {p q : Ticket → Tree}
    (h : Rip regime (fun x : Ticket => x.rows.count) rowWidth p q) : Rip regime rateRows rowWidth p q :=
  h.monoSize dense_len (fun _ => le_rfl)

theorem converted (k : ℕ) (f : (x : Ticket) → DenseKey x → List Bool)
    (hf : ∀ x a, (f x a).length = x.w) :
    let orig x := stripe x.rows (fun a => send (f x a))
    let enc x := stripe x.rows (fun a => send (InterchangeBeadConvert.padded (pad k x) (f x a)))
    Drive regime rateRows rowWidth orig enc ∧ Drive regime rateRows rowWidth enc orig := by
  have active := InterchangeBeadConvert.stream_alive (fun x : Ticket => x.rows) dense_station f
    (fun x a => (hf x a).le)
  obtain ⟨a,b⟩ := InterchangeBeadConvert.charge _ dense_station (pad k) (has_pad k) f active
  exact ⟨lift_dense a,lift_dense b⟩

/-- The binary prefix, gap and suffix already use the native header codec.
Only the leading field width changes. -/
theorem native_head (k : ℕ) : regime.Small (fun x : Ticket => (x.request k).header) :=
  has_e.pair (toldP.shape.pair (toldG.shape.pair toldB.shape))

theorem positive (x : Ticket) : 1 ≤ x.total := (dense_pos x).trans_le (dense_len x)

theorem local_parts (k : ℕ) :
    let input x := (send x.compact).fork (stripe x.rows (send ∘ x.bits))
    let kept x := (send x.compact).fork ((job x.b).issue (x.request k))
    let back x := (send x.compact).fork ((job x.b).reply (x.request k))
    Rip regime total rowWidth input kept ∧ Rip regime total rowWidth back (fun x => x.toPacket.output) := by
  have scan (grow : Bool) := auto_rip (recordTree k) (recordSize k) (recordTree_size k)
    (k:=k) (C:=4) (fun x => by simp [recordSize,Nat.add_comm (pad k x) x.w]) grow
  have hall := halo_header.monoSize (L:=rowWidth) (fun _ => le_rfl) (fun _ => Nat.zero_le _)
  have conv := (converted k (fun x => x.bits) (fun x => x.exactWidth)).1
  have head := (Rip.split conv.again).1
  have code := (head.chain hall).twice conv
  have forward := code.chain (scan true)
  have issue := (head.chain (Rip.header positive (native_head k))).twice forward
  refine ⟨head.twice issue,?_⟩
  have reply := (Rip.split (scan false).again).2.idle
  have restore := Drive.fetch positive reply
  have crop := ((restore.chain hall).twice (Drive.self positive reply)).chain (scan false)
  have conv' := (converted k (fun x a => x.bits (swapper _ _ _ a))
    (fun x a => x.exactWidth _)).2
  exact (restore.twice crop).chain conv'

/-- One fixed pair of commands and one exponent suffice simultaneously for all
chosen radices. The native call between these commands acts on the right. -/
theorem parts (k : ℕ) : ∃ t pre post,
    ClosedRuns pre (rawMass t) (rawMass t)
      (fun x => (send x.compact).fork (stripe x.rows (send ∘ x.bits)))
      (fun x => (send x.compact).fork ((job x.b).issue (x.request k))) ∧
    ClosedRuns post (rawMass t) (rawMass t)
      (fun x => (send x.compact).fork ((job x.b).reply (x.request k)))
      (fun x => x.toPacket.output) := by
  obtain ⟨⟨a,pre⟩,⟨b,post⟩⟩ := local_parts k
  let t := max a b
  obtain ⟨c,hc⟩ := InterchangeSpace.carries_bounded (pre.larger (mass_le (le_max_left a b)))
  obtain ⟨d,hd⟩ := InterchangeSpace.carries_bounded (post.larger (mass_le (le_max_right a b)))
  exact ⟨t,c,d,hc,hd⟩

end
end InterchangeROMBinary.Ticket

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected native interchange codes at every requested exponent -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFamily

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Interchange
  InterchangeAddress InterchangeAddress.Request InterchangeROMFrame InterchangeROMRecursion
  CommonRegisters GeneratorSyntax

noncomputable def selected (u : Index) := Template.Data.select u.1 u.2

theorem computable_selected : Computable selected := Template.Data.computable_select

/-- Data consumed by the binary rectangular adapter. Both the register
cutoff and the record-padding degree are fixed across all selections. -/
structure NativeFamily where
  command : Index → Cmd
  registers : ℕ
  degree : ℕ
  effective : Effective ltr command
  within (u : Index) : Within registers (command u)
  run (u : Index) : Executes u.1 (selected u) degree (command u)

namespace NativeFamily

theorem geometry (u : Index) :
    (selected u).p.Prime ∧ 2 < (selected u).p ∧
    (selected u).b.Prime ∧ u.2 < (selected u).b := by
  have h := (Template.Data.selected_valid u.1 u.2).1
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

end NativeFamily
end InterchangeROMFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedKernelProfiles
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The six physical source files on the common effective parameter tuple

The scheduler enumerates every tuple. Eventual inequalities on the three
reserve parameters serve to identify one simultaneous comparison for each
requested exponent. They do not enter its executable control.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Code DigitPacking FixedPoint FixedLayer
  SynchronizedLayers SynchronizedPermutationBudget Filter KernelPass.ComputableSyntax

/-- The run on accepted rows reads the physically present unary input length.
The validity proof uses only the computable size guard. -/
noncomputable abbrev Input (degree : ℕ) (p : Guess) := LargeInput (inputCut degree p)
noncomputable abbrev operandWidth (degree : ℕ) (p : Guess) (i : Input degree p) := i.val.width

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end


