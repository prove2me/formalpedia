-- Prove2me | Definitions.hex_63.hex_0a.Def_OAIQ684E000
-- name    : OAIQ684E000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T16:24:19.069233+00:00
-- url     : https://prove2.me/theorems/630a6c99-5a57-5a5f-9518-0a46dc95449c
-- title:
--   Definitions bundle OAIQ684E000 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2168 declarations of OpenAI's Lean: 1276 definitions, 50 inductive types or structures, 17 instances, 824 theorems and 1 other declaration. The definitions and types are `Lemmata.FockCircuits.FiniteIdentity.DegreeBound`, `Lemmata.FockCircuits.FiniteIdentity.ExteriorBound`, `Lemmata.FockCircuits.FiniteIdentity.Index`, `Lemmata.FockCircuits.FiniteIdentity.IsCrossPair`, `Lemmata.FockCircuits.FiniteIdentity.LowerBound`, `Lemmata.FockCircuits.FiniteIdentity.SourceBound`, `Lemmata.FockCircuits.FiniteIdentity.SourceIndex`, `Lemmata.FockCircuits.FiniteIdentity.State`, `Lemmata.FockCircuits.FiniteIdentity.UpperBound`, `Lemmata.FockCircuits.FiniteIdentity.actualTerm`, `Lemmata.FockCircuits.FiniteIdentity.augmentationEntry`, `Lemmata.FockCircuits.FiniteIdentity.balanceGrade`, `Lemmata.FockCircuits.FiniteIdentity.clearedForward`, `Lemmata.FockCircuits.FiniteIdentity.clearedReverse`, `Lemmata.FockCircuits.FiniteIdentity.colourBasis`, `Lemmata.FockCircuits.FiniteIdentity.colourEntry`, `Lemmata.FockCircuits.FiniteIdentity.colourIndex`, `Lemmata.FockCircuits.FiniteIdentity.colourParticleBasis`, `Lemmata.FockCircuits.FiniteIdentity.colourParticles`, `Lemmata.FockCircuits.FiniteIdentity.commonTerm`, `Lemmata.FockCircuits.FiniteIdentity.constantEmbedding`, `Lemmata.FockCircuits.FiniteIdentity.constantMatrix`, `Lemmata.FockCircuits.FiniteIdentity.derivative`, `Lemmata.FockCircuits.FiniteIdentity.diagonal`, `Lemmata.FockCircuits.FiniteIdentity.dilation`, `Lemmata.FockCircuits.FiniteIdentity.dilationBy`, `Lemmata.FockCircuits.FiniteIdentity.dilationParticleBy`, `Lemmata.FockCircuits.FiniteIdentity.dualSign`, `Lemmata.FockCircuits.FiniteIdentity.exteriorWeight`, `Lemmata.FockCircuits.FiniteIdentity.finiteProjection`, `Lemmata.FockCircuits.FiniteIdentity.finiteVector`, `Lemmata.FockCircuits.FiniteIdentity.forwardMonomial`, `Lemmata.FockCircuits.FiniteIdentity.forwardTail`, `Lemmata.FockCircuits.FiniteIdentity.fullMatchingSum`, `Lemmata.FockCircuits.FiniteIdentity.inversePrefix`, `Lemmata.FockCircuits.FiniteIdentity.kernel`, `Lemmata.FockCircuits.FiniteIdentity.kernelEntry`, `Lemmata.FockCircuits.FiniteIdentity.leftGrade`, `Lemmata.FockCircuits.FiniteIdentity.leftInclusion`, `Lemmata.FockCircuits.FiniteIdentity.leftParticle` and 1286 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `FockCircuits_BasisAction`, `FockCircuits_Duality`, `FockCircuits_Exterior`, `FockCircuits_ExteriorMatching`, `FockCircuits_FiniteIdentity`, `FockCircuits_Kernel`, `FockCircuits_KernelCoevaluation`, `FockCircuits_KernelOperators`, `FockCircuits_KernelRectangle`, `FockCircuits_KernelScaling`, `FockCircuits_Laplace`, `FockCircuits_LaurentExterior`, `FockCircuits_Matching`, `FockCircuits_MatchingResidue`, `FockCircuits_Modes`, `FockCircuits_NormalSymbol`, `FockCircuits_OperatorMatrix`, `FockCircuits_PartialCancellation`, `FockCircuits_Partition`, `FockCircuits_PartitionAnalysis`, `FockCircuits_Pascal`, `FockCircuits_SignedKernel`, `FockCircuits_Wick`, `IntegerMultiplication_Adic_Words`, `IntegerMultiplication_Bits_Add`, `IntegerMultiplication_Bits_Small`, `IntegerMultiplication_Bits_Word`, `IntegerMultiplication_Carry_Shrink`, `IntegerMultiplication_Code_Auto`, `IntegerMultiplication_Code_Automata`, `IntegerMultiplication_Code_Chunk`, `IntegerMultiplication_Code_CodePolyBasic`, `IntegerMultiplication_Code_Decompose`, `IntegerMultiplication_Code_Dup`, `IntegerMultiplication_Code_Finite`, `IntegerMultiplication_Code_Fold`, `IntegerMultiplication_Code_FoldLeft`, `IntegerMultiplication_Code_Iter`, `IntegerMultiplication_Code_List`, `IntegerMultiplication_Code_Move`, `IntegerMultiplication_Code_Pace`, `IntegerMultiplication_Code_Padding`, `IntegerMultiplication_Code_Product`, `IntegerMultiplication_Code_Slice`, `IntegerMultiplication_Code_Task`, `IntegerMultiplication_Code_Tree`, `IntegerMultiplication_Code_Zip`, `IntegerMultiplication_Grid_Signs`, `IntegerMultiplication_Match`, `IntegerMultiplication_Packed_Mixture`, `IntegerMultiplication_Spindle_Parcel`, `IntegerMultiplication_Strip_Dims`, `IntegerMultiplication_Strip_Room`, `IntegerMultiplication_TMProgram`, `SubexponentialSAT_ArithmeticCalls`, `SubexponentialSAT_ArithmeticExpressionSupport`, `SubexponentialSAT_BinaryArithmetic`, `SubexponentialSAT_BinaryPrograms`, `SubexponentialSAT_BitProgram`, `SubexponentialSAT_BitProgramSpace`, `SubexponentialSAT_BranchTree`, `SubexponentialSAT_Computation`, `SubexponentialSAT_CoreMaskProgram`, `SubexponentialSAT_CounterForPrograms`, `SubexponentialSAT_CounterPrograms`, `SubexponentialSAT_Encoding`, `SubexponentialSAT_ExecBranchControllerSupport`, `SubexponentialSAT_ExecCNF`, `SubexponentialSAT_ExecCNFCodeTransport`, `SubexponentialSAT_ExecCNFMembership`, `SubexponentialSAT_ExecCNFRecords`, `SubexponentialSAT_ExecCNFSubset`, `SubexponentialSAT_ExecClauseCost`, `SubexponentialSAT_ExecClauseCost39Lift`, `SubexponentialSAT_ExecClauseDedupProgram`, `SubexponentialSAT_ExecClauseFilterReverse`, `SubexponentialSAT_ExecClauseFiltersProgram`, `SubexponentialSAT_ExecClauseRelationScan`, `SubexponentialSAT_ExecClauseRelationScanEncoding`, `SubexponentialSAT_ExecClauseRelationScanPreserve`, `SubexponentialSAT_ExecClauseRelationsProgram`, `SubexponentialSAT_ExecClauseSelfFilterProgram`, `SubexponentialSAT_ExecCleanLiteralsProgram`, `SubexponentialSAT_ExecCoreChildProgram`, `SubexponentialSAT_ExecLiteralDedupProgram`, `SubexponentialSAT_ExecPetalChildProgram`, `SubexponentialSAT_ExecPetalFamilyProgram`, `SubexponentialSAT_ExecPetalProgram`, `SubexponentialSAT_ExecQuantitativeSparsify`, `SubexponentialSAT_ExecSparsifyWorklist`, `SubexponentialSAT_ExecSunflowerSearch`, `SubexponentialSAT_ExecWorklistProgram`, `SubexponentialSAT_FixedParameters`, `SubexponentialSAT_FrontendProgram`, `SubexponentialSAT_InsertionInvariant`, `SubexponentialSAT_LeanCompat`, `SubexponentialSAT_ListRegisterProgram`, `SubexponentialSAT_ParserProgram`, `SubexponentialSAT_PowerPrograms`, `SubexponentialSAT_ProgramEncoding`, `SubexponentialSAT_ProgramLinking`, `SubexponentialSAT_ProgramStateFrames`, `SubexponentialSAT_RecordMappedPrograms`, `SubexponentialSAT_RecordPrograms`, `SubexponentialSAT_RegisterResetProgram`, `SubexponentialSAT_RemovalCharging`, `SubexponentialSAT_SAT`, `SubexponentialSAT_Sparsify`, `SubexponentialSAT_SqrtLogSpace_CountDFS`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_BinaryClogProgram`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_BinaryCompareProgram`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_CNFNormalize`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_CountModel`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_DFSCompletedTree`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_NegatedCoreProgram`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_ParameterBank`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseBudget`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseBudgetProgram`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseCharging`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseControllerProgram`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseCountProgram`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseDFSBoundarySpace`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseDFSProgram`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseFrontierProgram`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriority`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriorityPrimitives`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriorityProgram`, `SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseSelectorRefinement`, `SubexponentialSAT_SqrtLogSpace_DisjointSparsify`, `SubexponentialSAT_SqrtLogSpace_DisjointSparsifyProgram`, `SubexponentialSAT_SqrtLogSpace_EncodingBounds`, `SubexponentialSAT_StackRoutines`, `SubexponentialSAT_StructuredCalls`, `SubexponentialSAT_StructuredProgram`, `SubexponentialSAT_SubexpFrontend`, `SubexponentialSAT_SubexpNegatedQueryProgram`, `SubexponentialSAT_SubexpNormalizationCorrectness`, `SubexponentialSAT_SubexpNormalizationPrefixProgram`, `SubexponentialSAT_SubexpNormalizationProgram`, `SubexponentialSAT_SubexpNormalizeProgram`, `SubexponentialSAT_SubexpPostfixControl`, `SubexponentialSAT_SubexpSunflowerProgram`, `SubexponentialSAT_SubexpTautologyFilterProgram`, `SubexponentialSAT_SubexpTautologyProgram`, `SubexponentialSAT_Sunflower`, `SubexponentialSAT_SunflowerBranch`.
--
--   **Imports.** It imports the published bundle `Def_SubexponentialSAT`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E003` and `OAIQ684E004`; the statements `OAI.Algorithms.SubexponentialSAT.PowerPrograms.callback_spec`, `OAI.Algorithms.SubexponentialSAT.PowerPrograms.multiply_eval` and `OAI.Computability.MultitapeWeakETH.SparsePreparation.split_program`; the proofs of `OAI.Algorithms.SubexponentialSAT.PowerPrograms.callback_spec` and `OAI.Algorithms.SubexponentialSAT.PowerPrograms.multiply_eval`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra at commit 3344da5

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.PowersetCard
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT

section
-- module Solutions.OAIQ684.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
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
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_1_2 : ((1 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_2_0 : ((2 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_2_1 : ((2 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_2 : ((0 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_0_3 : ((0 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_1_2 : ((1 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_1_3 : ((1 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_2_0 : ((2 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_2_1 : ((2 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_2_3 : ((2 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_3_0 : ((3 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_3_1 : ((3 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_3_2 : ((3 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_3 : ((0 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_1_3 : ((1 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_2_3 : ((2 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_4_3 : ((4 : Fin 5) = 3) ↔ False := by decide
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ684.FockCircuits_Exterior
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits

abbrev OneParticle (R : Type*) [Zero R] := ℕ →₀ R

abbrev Fock (R : Type*) [CommRing R] := ExteriorAlgebra R (OneParticle R)

def doubledEnergy (I : Finset ℕ) : ℕ := ∑ i ∈ I, (2 * i + 1)

namespace Fock

variable (R : Type*) [CommRing R]

noncomputable def basis : Module.Basis (Finset ℕ) R (Fock R) :=
  (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra

noncomputable def generator (i : ℕ) : Fock R :=
  ExteriorAlgebra.ι R (Finsupp.single i 1)

noncomputable def create (i : ℕ) : Fock R →ₗ[R] Fock R :=
  LinearMap.mulLeft R (generator R i)

noncomputable def contract (i : ℕ) : Fock R →ₗ[R] Fock R :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))
    (Finsupp.lapply i)

@[simp] theorem create_apply (i : ℕ) (x : Fock R) :
    create R i x = generator R i * x := rfl

@[simp] theorem contract_one (i : ℕ) : contract R i 1 = 0 :=
  CliffordAlgebra.contractLeft_one _ _

@[simp] theorem generator_sq (i : ℕ) :
    generator R i * generator R i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

@[simp] theorem create_create_self (i : ℕ) (x : Fock R) :
    create R i (create R i x) = 0 := by
  simp only [create_apply, ← mul_assoc, generator_sq, zero_mul]

@[simp] theorem contract_contract_self (i : ℕ) (x : Fock R) :
    contract R i (contract R i x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ _

end Fock

end Lemmata.FockCircuits
end
end

section
-- module Solutions.OAIQ684.FockCircuits_BasisAction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

@[simp] theorem basis_empty : basis R ∅ = 1 := by
  change (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra ∅ = 1
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_empty)]
  simp [ExteriorAlgebra.ιMulti_family]

@[simp] theorem basis_singleton (i : ℕ) : basis R {i} = generator R i := by
  change (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra {i} = _
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton i)]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, generator]

end Lemmata.FockCircuits.Fock
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Partition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits


def partitionSlice (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range k).powerset.filter fun I => doubledEnergy I = k

def partitionDimension (k : ℕ) : ℕ := (partitionSlice k).card

@[simp] theorem partitionDimension_zero : partitionDimension 0 = 1 := by
  rfl

@[simp] theorem mem_partitionSlice {k : ℕ} {I : Finset ℕ} :
    I ∈ partitionSlice k ↔ doubledEnergy I = k := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, h⟩
    intro i hi
    have hb := Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1)
      (fun j _ => Nat.zero_le _) hi
    change 2 * i + 1 ≤ doubledEnergy I at hb
    exact Finset.mem_range.mpr (by omega)

end Lemmata.FockCircuits
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Pascal
attribute [-simp] _root_.Lemmata.FockCircuits.Fock.basis_empty _root_.Lemmata.FockCircuits.Fock.basis_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits

def positiveCoefficient (m k : ℕ) : ℤ := k.choose m

def negativeCoefficient (m k : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * ((k + m).choose m : ℤ)

namespace Fock

variable (R : Type*) [CommRing R]

noncomputable def polynomialCoordinates : OneParticle R ≃ₗ[R] Polynomial R :=
  (Polynomial.basisMonomials R).repr.symm

@[simp] theorem polynomialCoordinates_single (m : ℕ) :
    polynomialCoordinates R (Finsupp.single m 1) = Polynomial.X ^ m := by
  simp [polynomialCoordinates, Polynomial.coe_basisMonomials,
    Polynomial.monomial_one_right_eq_X_pow]

@[simp] theorem polynomialCoordinates_coeff (v : OneParticle R) (j : ℕ) :
    (polynomialCoordinates R v).coeff j = v j := by
  rfl

end Fock

end Lemmata.FockCircuits
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Modes
attribute [-simp] _root_.Lemmata.FockCircuits.Fock.basis_empty _root_.Lemmata.FockCircuits.Fock.basis_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

noncomputable def coordinateDual :
    OneParticle R →ₗ[R] Module.Dual R (OneParticle R) :=
  Finsupp.linearCombination R fun i : ℕ => Finsupp.lapply i

@[simp] theorem coordinateDual_single (i : ℕ) (r : R) (v : OneParticle R) :
    coordinateDual R (Finsupp.single i r) v = r * v i := by
  simp [coordinateDual, Finsupp.lapply_apply, smul_eq_mul]

noncomputable def createVector (v : OneParticle R) : Fock R →ₗ[R] Fock R :=
  LinearMap.mulLeft R (ExteriorAlgebra.ι R v)

noncomputable def contractVector (v : OneParticle R) : Fock R →ₗ[R] Fock R :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))
    (coordinateDual R v)

@[simp] theorem createVector_apply (v : OneParticle R) (x : Fock R) :
    createVector R v x = ExteriorAlgebra.ι R v * x := rfl

@[simp] theorem createVector_single (i : ℕ) (x : Fock R) :
    createVector R (Finsupp.single i 1) x = create R i x := rfl

@[simp] theorem contractVector_single (i : ℕ) :
    contractVector R (Finsupp.single i 1) = contract R i := by
  simp [contractVector, coordinateDual, contract]

@[simp] theorem contractVector_one (v : OneParticle R) :
    contractVector R v 1 = 0 :=
  CliffordAlgebra.contractLeft_one _ _

@[simp] theorem createVector_createVector_self (v : OneParticle R) (x : Fock R) :
    createVector R v (createVector R v x) = 0 := by
  simp only [createVector_apply, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

@[simp] theorem contractVector_contractVector_self (v : OneParticle R) (x : Fock R) :
    contractVector R v (contractVector R v x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ _

def contractionCoefficient (m n : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * ((m + n).choose m : ℤ)

end Lemmata.FockCircuits.Fock
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Wick
attribute [-simp] _root_.Lemmata.FockCircuits.Fock.basis_empty _root_.Lemmata.FockCircuits.Fock.basis_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

open scoped BigOperators

variable (R : Type*) [CommRing R]

noncomputable def normalList (L : List (OneParticle R × OneParticle R)) :
    Fock R →ₗ[R] Fock R :=
  L.rec LinearMap.id fun a l n =>
    (createVector R a.1).comp n +
      (-1 : R) ^ l.length • n.comp (contractVector R a.2)

@[simp] theorem normalList_nil : normalList R [] = LinearMap.id := rfl

@[simp] theorem normalList_cons (a : OneParticle R × OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    normalList R (a :: L) x = createVector R a.1 (normalList R L x) +
      (-1 : R) ^ L.length • normalList R L (contractVector R a.2 x) := rfl

noncomputable def wickDerivative (v : OneParticle R)
    (L : List (OneParticle R × OneParticle R)) : Fock R →ₗ[R] Fock R :=
  L.rec 0 fun a l d =>
    coordinateDual R v a.1 • normalList R l -
      (createVector R a.1).comp d +
      (-1 : R) ^ l.length • d.comp (contractVector R a.2)

@[simp] theorem wickDerivative_nil (v : OneParticle R) :
    wickDerivative R v [] = 0 := rfl

@[simp] theorem wickDerivative_cons (v : OneParticle R)
    (a : OneParticle R × OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    wickDerivative R v (a :: L) x =
      coordinateDual R v a.1 • normalList R L x -
        createVector R a.1 (wickDerivative R v L x) +
        (-1 : R) ^ L.length • wickDerivative R v L (contractVector R a.2 x) := rfl

end Lemmata.FockCircuits.Fock
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Kernel
attribute [-simp] _root_.Lemmata.FockCircuits.Fock.basis_empty _root_.Lemmata.FockCircuits.Fock.basis_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.TwoColour

variable (R : Type*) [CommRing R]

noncomputable def left (i : ℕ) : Fock R := Fock.generator R (2 * i)

noncomputable def right (i : ℕ) : Fock R := Fock.generator R (2 * i + 1)

noncomputable def factor (i : ℕ) : Fock R := 1 + left R i * right R i

noncomputable def kernel : ℕ → Fock R
  | 0 => 1
  | N + 1 => factor R N * kernel N

@[simp] theorem kernel_zero : kernel R 0 = 1 := rfl

@[simp] theorem kernel_succ (N : ℕ) :
    kernel R (N + 1) = factor R N * kernel R N := rfl

noncomputable def leftVector (N : ℕ) (a : Fin N → R) : OneParticle R :=
  ∑ i, a i • Finsupp.single (2 * (i : ℕ)) 1

noncomputable def rightVector (N : ℕ) (a : Fin N → R) : OneParticle R :=
  ∑ i, a i • Finsupp.single (2 * (i : ℕ) + 1) 1

noncomputable def colouredList (N : ℕ) (L : List ((Fin N → R) × (Fin N → R))) :
    List (OneParticle R × OneParticle R) :=
  L.map fun a => (leftVector R N a.1, leftVector R N a.2)

noncomputable def colouredProduct (N : ℕ) (L : List ((Fin N → R) × (Fin N → R))) :
    Fock R :=
  (L.map fun a => ExteriorAlgebra.ι R (leftVector R N a.1) +
    ExteriorAlgebra.ι R (rightVector R N a.2)).prod

end Lemmata.FockCircuits.TwoColour
end
end

section
-- module Solutions.OAIQ684.FockCircuits_FiniteIdentity
attribute [-simp] _root_.Lemmata.FockCircuits.mem_partitionSlice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

abbrev Index (L : ℕ) := ↥((Finset.range L).powerset)

abbrev State (R : Type*) (L : ℕ) := Index L → R

def colourIndex (I J : Finset ℕ) : Finset (ℕ ⊕ₗ ℕ) :=
  I.image (fun i => toLex (Sum.inl i)) ∪ J.image (fun j => toLex (Sum.inr j))

def dualSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card * (I.card - 1) / 2)

def markCoefficient (W w : ℕ) (k : Fin W) : ℤ :=
  (-1) ^ (W + (k : ℕ) + 1) * (((W + w) / 2 - 1).choose k : ℤ)

variable (R : Type*) [CommRing R]

noncomputable def colourBasis :
    Module.Basis (Finset (ℕ ⊕ₗ ℕ)) R (Fock R) :=
  ((Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).reindex
    (Equiv.natSumNatEquivNat.symm.trans toLex)).ExteriorAlgebra

noncomputable def substitution (L : ℕ) : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun m : ℕ =>
    TwoColour.leftVector R L (fun k => (positiveCoefficient m k : R)) +
      TwoColour.rightVector R L (fun k => (negativeCoefficient m k : R))

@[simp] theorem substitution_single (L m : ℕ) :
    substitution R L (Finsupp.single m 1) =
      TwoColour.leftVector R L (fun k => (positiveCoefficient m k : R)) +
        TwoColour.rightVector R L (fun k => (negativeCoefficient m k : R)) := by
  simp [substitution]

noncomputable def sourceWord (L : ℕ) (I : Index L) :
    List ((Fin L → R) × (Fin L → R)) :=
  I.val.sort.map fun m =>
    ((fun k => (positiveCoefficient m k : R)), (fun k => (negativeCoefficient m k : R)))

noncomputable def realize (L : ℕ) : State R L →ₗ[R] Fock R where
  toFun v := ∑ I, v I • Fock.basis R I.val
  map_add' v w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

@[simp] theorem realize_single (L : ℕ) (I : Index L) (c : R) :
    realize R L (Pi.single I c) = c • Fock.basis R I.val := by
  classical
  simp [realize, Pi.single_apply, eq_comm]

noncomputable def kernel (L : ℕ) (v : State R L) : Fock R :=
  ExteriorAlgebra.map (substitution R L) (realize R L v) * TwoColour.kernel R L

noncomputable def matrix (L : ℕ) (v : State R L) : Matrix (Index L) (Index L) R :=
  fun I J => (dualSign J.val : R) *
    (colourBasis R).repr (kernel R L v) (colourIndex I.val J.val)

noncomputable def diagonal (L : ℕ) (r : ℤ) (v : State R L) :
    Matrix (Index L) (Index L) R :=
  fun I J => if (doubledEnergy I.val : ℤ) - doubledEnergy J.val = r then
    matrix R L v I J else 0

noncomputable def mark (L W : ℕ) (k : Fin W) : State R L →ₗ[R] State R L where
  toFun v I := (markCoefficient W (doubledEnergy I.val) k : R) * v I
  map_add' v w := by ext I; simp [mul_add]
  map_smul' c v := by ext I; simp [smul_eq_mul, mul_left_comm]

@[simp] theorem mark_apply (L W : ℕ) (k : Fin W) (v : State R L) (I : Index L) :
    mark R L W k v I = (markCoefficient W (doubledEnergy I.val) k : R) * v I := rfl

@[simp] theorem kernel_add (L : ℕ) (v w : State R L) :
    kernel R L (v + w) = kernel R L v + kernel R L w := by
  simp [kernel, add_mul]

@[simp] theorem matrix_add (L : ℕ) (v w : State R L) :
    matrix R L (v + w) = matrix R L v + matrix R L w := by
  ext I J
  simp [matrix, mul_add]

noncomputable def inversePrefix (d M : ℕ) : Polynomial R :=
  ∑ j ∈ Finset.range M, Polynomial.monomial j (((d + j).choose d : ℕ) : R)

@[simp] theorem inversePrefix_coeff (d M n : ℕ) :
    (inversePrefix R d M).coeff n = if n < M then ((d + n).choose d : R) else 0 := by
  classical
  simp [inversePrefix, Polynomial.coeff_monomial, eq_comm]

def UpperBound (p : LaurentPolynomial R) (a : ℤ) : Prop :=
  ∀ i ∈ p.coeff.support, i ≤ a

def LowerBound (p : LaurentPolynomial R) (a : ℤ) : Prop :=
  ∀ i ∈ p.coeff.support, a ≤ i

@[simp] theorem upperBound_zero (a : ℤ) : UpperBound R 0 a := by
  simp [UpperBound]

@[simp] theorem lowerBound_zero (a : ℤ) : LowerBound R 0 a := by
  simp [LowerBound]

noncomputable def forwardMonomial (m n k : ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C ((negativeCoefficient m k * positiveCoefficient n k : ℤ) : R) *
    LaurentPolynomial.T (-2 * ((k : ℤ) + m + 1))

noncomputable def reverseMonomial (m n k : ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C ((negativeCoefficient n k * positiveCoefficient m k : ℤ) : R) *
    LaurentPolynomial.T (2 * ((k : ℤ) - m))

noncomputable def forwardTail (L M m n : ℕ) : LaurentPolynomial R :=
  ∑ k ∈ Finset.Ico L M, forwardMonomial R m n k

noncomputable def reverseTail (L M m n : ℕ) : LaurentPolynomial R :=
  ∑ k ∈ Finset.Ico L M, reverseMonomial R m n k

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_KernelCoevaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

noncomputable def leftParticle : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun i : ℕ => Finsupp.single (2 * i) 1

noncomputable def leftInclusion : Fock R →ₐ[R] Fock R :=
  ExteriorAlgebra.map (leftParticle R)

@[simp] theorem leftInclusion_generator (i : ℕ) :
    leftInclusion R (Fock.generator R i) = TwoColour.left R i := by
  simp [leftInclusion, leftParticle, Fock.generator, TwoColour.left]

noncomputable def pairedWord (I : Finset ℕ) : Fock R :=
  (I.sort.map fun i => TwoColour.left R i * TwoColour.right R i).prod

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_KernelOperators
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

@[simp] theorem leftParticle_single (i : ℕ) (a : R) :
    leftParticle R (Finsupp.single i a) = a • Finsupp.single (2 * i) 1 := by
  simp [leftParticle]

noncomputable def finiteVector (L : ℕ) (a : Fin L → R) : OneParticle R :=
  ∑ i, a i • Finsupp.single (i : ℕ) (1 : R)

@[simp] theorem finiteVector_apply (L : ℕ) (a : Fin L → R) (i : Fin L) :
    finiteVector R L a i = a i := by
  simp [finiteVector, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, Fin.val_inj]

@[simp] theorem leftInclusion_ι (v : OneParticle R) :
    leftInclusion R (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R (leftParticle R v) :=
  ExteriorAlgebra.map_apply_ι _ _

noncomputable def plainList (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) : List (OneParticle R × OneParticle R) :=
  S.map fun a => (finiteVector R L a.1, finiteVector R L a.2)

@[simp] theorem kernel_smul (L : ℕ) (c : R) (v : State R L) :
    kernel R L (c • v) = c • kernel R L v := by
  simp only [kernel, map_smul, smul_mul_assoc]

@[simp] theorem matrix_smul (L : ℕ) (c : R) (v : State R L) :
    matrix R L (c • v) = c • matrix R L v := by
  ext I J
  simp only [matrix, kernel_smul, map_smul, Finsupp.smul_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_KernelRectangle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.KernelRectangle

noncomputable section

variable {R D E M X : Type*} [CommRing R] [Fintype D]
  [AddCommGroup M] [Module R M]

def projection (b : Module.Basis E R M) (index : D → E) : M →ₗ[R] M where
  toFun v := ∑ d, b.repr v (index d) • b (index d)
  map_add' x y := by
    simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem projection_apply (b : Module.Basis E R M) (index : D → E) (v : M) :
    projection b index v = ∑ d, b.repr v (index d) • b (index d) := rfl

@[simp] theorem projection_basis (b : Module.Basis E R M) (index : D → E)
    (hinj : Function.Injective index) (d : D) :
    projection b index (b (index d)) = b (index d) := by
  classical
  simp only [projection_apply, Module.Basis.repr_self_apply, hinj.eq_iff]
  simp

@[simp] theorem repr_projection (b : Module.Basis E R M) (index : D → E)
    (hinj : Function.Injective index) (v : M) (d : D) :
    b.repr (projection b index v) (index d) = b.repr v (index d) := by
  classical
  simp only [projection_apply, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply, hinj.eq_iff]
  simp

def coefficientMatrix (b : Module.Basis E R M) (index : D → E)
    (T : M →ₗ[R] M) (i j : D) : R := b.repr (T (b (index j))) (index i)

end

end Lemmata.FockCircuits.KernelRectangle
end
end

section
-- module Solutions.OAIQ684.FockCircuits_OperatorMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lemmata.FockCircuits.FiniteIdentity

open scoped BigOperators

noncomputable section

variable (R : Type*) [CommRing R]

def finiteProjection (L : ℕ) : Fock R →ₗ[R] Fock R :=
  KernelRectangle.projection (Fock.basis R) (fun I : Index L => I.val)

end

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Duality
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

open scoped BigOperators

noncomputable def rightParticle : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun n : ℕ =>
    if n % 2 = 1 then Finsupp.single (n / 2) (1 : R) else 0

noncomputable def rightProjection : Fock R →ₐ[R] Fock R :=
  ExteriorAlgebra.map (rightParticle R)

@[simp] theorem rightProjection_left (i : ℕ) :
    rightProjection R (TwoColour.left R i) = 0 := by
  have hm : (2 * i) % 2 ≠ 1 := by omega
  simp [rightProjection, TwoColour.left, Fock.generator, rightParticle, hm]

@[simp] theorem rightProjection_right (i : ℕ) :
    rightProjection R (TwoColour.right R i) = Fock.generator R i := by
  have hm : (2 * i + 1) % 2 = 1 := by omega
  have hd : (2 * i + 1) / 2 = i := by omega
  simp [rightProjection, TwoColour.right, Fock.generator, rightParticle, hm, hd]

@[simp] theorem rightProjection_kernel (L : ℕ) :
    rightProjection R (TwoColour.kernel R L) = 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hm (x y : Fock R) : rightProjection R (x * y) =
        rightProjection R x * rightProjection R y := (rightProjection R).map_mul x y
    rw [TwoColour.kernel_succ, hm, ih]
    simp [TwoColour.factor]

@[simp] theorem rightParticle_leftVector (L : ℕ) (a : Fin L → R) :
    rightParticle R (TwoColour.leftVector R L a) = 0 := by
  simp [TwoColour.leftVector, rightParticle]

@[simp] theorem rightParticle_rightVector (L : ℕ) (a : Fin L → R) :
    rightParticle R (TwoColour.rightVector R L a) = finiteVector R L a := by
  have hm (i : Fin L) : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
  have hd (i : Fin L) : (2 * (i : ℕ) + 1) / 2 = i := by omega
  simp [TwoColour.rightVector, rightParticle, finiteVector, hm, hd]

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Matching
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.Fock.basis_empty _root_.Lemmata.FockCircuits.Fock.basis_singleton _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Matching

structure Term (α : Type*) where
  sign : ℤ
  pairs : List (α × α)
  remaining : List α

variable {α : Type*}

def unmatched (a : α) (t : Term α) : Term α :=
  ⟨t.sign, t.pairs, a :: t.remaining⟩

@[simp] theorem unmatched_remaining (a : α) (t : Term α) :
    (unmatched a t).remaining = a :: t.remaining := rfl

def paired (a b : α) (s : ℕ) (t : Term α) : Term α :=
  ⟨(-1) ^ s * t.sign, (a, b) :: t.pairs, t.remaining⟩

@[simp] theorem paired_remaining (a b : α) (s : ℕ) (t : Term α) :
    (paired a b s t).remaining = t.remaining := rfl

def terms : List α → List α → List (Term α)
  | [], B => [⟨1, [], B⟩]
  | a :: A, B =>
    (terms A B).map (unmatched a) ++
      (List.ofFn fun j : Fin B.length =>
        (terms A (B.eraseIdx j)).map (paired a B[j] (A.length + (j : ℕ)))).flatten

def weight (ν : α → ℕ) (A : List α) : ℕ := (A.map fun a => 2 * ν a + 1).sum

def pole (ν : α → ℕ) (t : Term α) : ℕ :=
  (t.pairs.map fun p => ν p.1 + ν p.2 + 1).sum

@[simp] theorem pole_unmatched (ν : α → ℕ) (a : α) (t : Term α) :
    pole ν (unmatched a t) = pole ν t := rfl

@[simp] theorem pole_paired (ν : α → ℕ) (a b : α) (s : ℕ) (t : Term α) :
    pole ν (paired a b s t) = ν a + ν b + 1 + pole ν t := rfl

@[simp] theorem weight_nil (ν : α → ℕ) : weight ν [] = 0 := rfl

@[simp] theorem weight_cons (ν : α → ℕ) (a : α) (A : List α) :
    weight ν (a :: A) = 2 * ν a + 1 + weight ν A := rfl

variable (R : Type*) [CommRing R]

def coefficient (κ : α → α → R) (t : Term α) : R :=
  (t.sign : R) * (t.pairs.map fun p => κ p.1 p.2).prod

@[simp] theorem coefficient_unmatched (κ : α → α → R) (a : α) (t : Term α) :
    coefficient R κ (unmatched a t) = coefficient R κ t := rfl

@[simp] theorem coefficient_paired (κ : α → α → R) (a b : α) (s : ℕ) (t : Term α) :
    coefficient R κ (paired a b s t) =
      ((-1 : R) ^ s * κ a b) * coefficient R κ t := by
  simp [coefficient, paired, mul_assoc, mul_comm, mul_left_comm]

noncomputable def evaluate (κ : α → α → R) (u v : α → OneParticle R)
    (T : List (Term α)) (x : Fock R) : Fock R :=
  (T.map fun t => coefficient R κ t •
    Fock.normalList R (t.remaining.map fun a => (u a, v a)) x).sum

@[simp] theorem evaluate_nil (κ : α → α → R) (u v : α → OneParticle R) (x : Fock R) :
    evaluate R κ u v [] x = 0 := rfl

@[simp] theorem evaluate_cons (κ : α → α → R) (u v : α → OneParticle R)
    (t : Term α) (T : List (Term α)) (x : Fock R) :
    evaluate R κ u v (t :: T) x = coefficient R κ t •
      Fock.normalList R (t.remaining.map fun a => (u a, v a)) x +
        evaluate R κ u v T x := rfl

section ChangeForm

variable {M : Type*} [AddCommGroup M] [Module R M]

def alternatingPart (B : LinearMap.BilinForm R M) : LinearMap.BilinForm R M :=
  B - B.flip

@[simp] theorem alternatingPart_apply (B : LinearMap.BilinForm R M) (x y : M) :
    alternatingPart R B x y = B x y - B y x := rfl

variable {N : Type*} [AddCommGroup N] [Module R N]

def forwardForm (γ : M →ₗ[R] N →ₗ[R] R) : LinearMap.BilinForm R (M × N) :=
  LinearMap.mk₂ R (fun x y => γ x.1 y.2)
    (by intro x x' y; simp)
    (by intro c x y; simp)
    (by intro x y y'; simp)
    (by intro c x y; simp)

def crossForm (γ : M →ₗ[R] N →ₗ[R] R) : LinearMap.BilinForm R (M × N) :=
  alternatingPart R (forwardForm R γ)

@[simp] theorem crossForm_apply (γ : M →ₗ[R] N →ₗ[R] R) (x y : M × N) :
    crossForm R γ x y = γ x.1 y.2 - γ y.1 x.2 := rfl

@[simp] theorem crossForm_left_right (γ : M →ₗ[R] N →ₗ[R] R) (x : M) (y : N) :
    crossForm R γ (x, 0) (0, y) = γ x y := by simp

@[simp] theorem crossForm_right_left (γ : M →ₗ[R] N →ₗ[R] R) (x : M) (y : N) :
    crossForm R γ (0, y) (x, 0) = -γ x y := by simp

@[simp] theorem crossForm_left_left (γ : M →ₗ[R] N →ₗ[R] R) (x y : M) :
    crossForm R γ (x, 0) (y, 0) = 0 := by simp

@[simp] theorem crossForm_right_right (γ : M →ₗ[R] N →ₗ[R] R) (x y : N) :
    crossForm R γ (0, x) (0, y) = 0 := by simp

theorem negative_form_zero (B : LinearMap.BilinForm R M) (hB : B.IsAlt) :
    (-B).toQuadraticMap = (0 : QuadraticForm R M) - 0 := by
  rw [sub_self]
  apply LinearMap.BilinMap.toQuadraticMap_eq_zero.mpr
  intro x
  change -(B x x) = 0
  rw [hB x, neg_zero]

noncomputable def twist (B : LinearMap.BilinForm R M) (hB : B.IsAlt) :
    ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.changeForm (negative_form_zero R B hB)

@[simp] theorem twist_one (B : LinearMap.BilinForm R M) (hB : B.IsAlt) :
    twist R B hB 1 = 1 := by
  unfold twist
  exact CliffordAlgebra.changeForm_one _

@[simp] theorem twist_ι (B : LinearMap.BilinForm R M) (hB : B.IsAlt) (m : M) :
    twist R B hB (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R m := by
  unfold twist
  exact CliffordAlgebra.changeForm_ι _ _

end ChangeForm

end Lemmata.FockCircuits.Matching
end
end

section
-- module Solutions.OAIQ684.FockCircuits_NormalSymbol
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

noncomputable def creationLinear : OneParticle R →ₗ[R] Module.End R (Fock R) :=
  (Algebra.lmul R (Fock R)).toLinearMap.comp (ExteriorAlgebra.ι R)

noncomputable def contractionLinear : OneParticle R →ₗ[R] Module.End R (Fock R) :=
  (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))).comp
    (coordinateDual R)

@[simp] theorem creationLinear_apply (a : OneParticle R) :
    creationLinear R a = createVector R a := rfl

@[simp] theorem contractionLinear_apply (a : OneParticle R) :
    contractionLinear R a = contractVector R a := rfl

abbrev NormalPair := Module.End R (Fock R) × Module.End R (Fock R)

noncomputable def normalStep :
    (OneParticle R × OneParticle R) →ₗ[R] NormalPair R →ₗ[R] NormalPair R :=
  LinearMap.mk₂ R
    (fun a T => ((createVector R a.1).comp T.1 + T.2.comp (contractVector R a.2),
      -(createVector R a.1).comp T.2 - T.1.comp (contractVector R a.2)))
    (by
      intro a b T
      change ((creationLinear R (a.1 + b.1)).comp T.1 +
          T.2.comp (contractionLinear R (a.2 + b.2)),
        -(creationLinear R (a.1 + b.1)).comp T.2 -
          T.1.comp (contractionLinear R (a.2 + b.2))) = _
      simp only [map_add, LinearMap.add_comp, LinearMap.comp_add,
        creationLinear_apply, contractionLinear_apply, Prod.mk_add_mk]
      apply Prod.ext <;> module)
    (by
      intro c a T
      change ((creationLinear R (c • a.1)).comp T.1 +
          T.2.comp (contractionLinear R (c • a.2)),
        -(creationLinear R (c • a.1)).comp T.2 -
          T.1.comp (contractionLinear R (c • a.2))) = _
      simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
        creationLinear_apply, contractionLinear_apply, Prod.smul_mk,
        smul_add, smul_sub, smul_neg])
    (by
      intro a T U
      apply Prod.ext <;>
        simp only [Prod.fst_add, Prod.snd_add, LinearMap.comp_add, LinearMap.add_comp] <;>
        module)
    (by
      intro c a T
      apply Prod.ext <;>
        simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.comp_smul,
          LinearMap.smul_comp, smul_add, smul_sub, smul_neg])

theorem normalStep_square (a : OneParticle R × OneParticle R) (T : NormalPair R) :
    normalStep R a (normalStep R a T) = 0 := by
  apply Prod.ext
  · apply LinearMap.ext
    intro x
    change createVector R a.1
        (createVector R a.1 (T.1 x) + T.2 (contractVector R a.2 x)) +
      (-createVector R a.1 (T.2 (contractVector R a.2 x)) -
        T.1 (contractVector R a.2 (contractVector R a.2 x))) = 0
    rw [map_add, createVector_createVector_self,
      contractVector_contractVector_self, map_zero]
    module
  · apply LinearMap.ext
    intro x
    change -createVector R a.1
        (-createVector R a.1 (T.2 x) - T.1 (contractVector R a.2 x)) -
      (createVector R a.1 (T.1 (contractVector R a.2 x)) +
        T.2 (contractVector R a.2 (contractVector R a.2 x))) = 0
    rw [map_sub, map_neg, createVector_createVector_self,
      contractVector_contractVector_self, map_zero]
    module

noncomputable def normalPair :
    ExteriorAlgebra R (OneParticle R × OneParticle R) →ₗ[R] NormalPair R :=
  CliffordAlgebra.foldr (0 : QuadraticForm R (OneParticle R × OneParticle R))
    (normalStep R) (by intro a T; simpa using normalStep_square R a T)
    (LinearMap.id, LinearMap.id)

noncomputable def normalSymbol :
    ExteriorAlgebra R (OneParticle R × OneParticle R) →ₗ[R] Module.End R (Fock R) :=
  (LinearMap.fst R (Module.End R (Fock R)) (Module.End R (Fock R))).comp (normalPair R)

@[simp] theorem normalPair_one : normalPair R 1 = (LinearMap.id, LinearMap.id) := by
  unfold normalPair
  rw [CliffordAlgebra.foldr_one]

noncomputable def augmentation : Fock R →ₐ[R] R :=
  ExteriorAlgebra.algebraMapInv

@[simp] theorem augmentation_ι (v : OneParticle R) :
    augmentation R (ExteriorAlgebra.ι R v) = 0 := by
  simp only [augmentation, ExteriorAlgebra.algebraMapInv,
    ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply]

@[simp] theorem augmentation_createVector (v : OneParticle R) (x : Fock R) :
    augmentation R (createVector R v x) = 0 := by
  rw [createVector_apply, map_mul, augmentation_ι, zero_mul]

end Lemmata.FockCircuits.Fock
end
end

section
-- module Solutions.OAIQ684.FockCircuits_ExteriorMatching
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Matching

variable (R : Type*) [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {α : Type*}

def word (x : α → M) (A : List α) : ExteriorAlgebra R M :=
  (A.map fun a => ExteriorAlgebra.ι R (x a)).prod

@[simp] theorem word_nil (x : α → M) : word R x [] = 1 := rfl

@[simp] theorem word_cons (x : α → M) (a : α) (A : List α) :
    word R x (a :: A) = ExteriorAlgebra.ι R (x a) * word R x A := rfl

def exteriorEvaluate (κ : α → α → R) (x : α → M) (T : List (Term α)) :
    ExteriorAlgebra R M :=
  (T.map fun t => coefficient R κ t • word R x t.remaining).sum

@[simp] theorem exteriorEvaluate_nil (κ : α → α → R) (x : α → M) :
    exteriorEvaluate R κ x [] = 0 := rfl

@[simp] theorem exteriorEvaluate_cons (κ : α → α → R) (x : α → M)
    (t : Term α) (T : List (Term α)) :
    exteriorEvaluate R κ x (t :: T) = coefficient R κ t • word R x t.remaining +
      exteriorEvaluate R κ x T := rfl

end Lemmata.FockCircuits.Matching
end
end

section
-- module Solutions.OAIQ684.FockCircuits_PartialCancellation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

def poleSum (P : List (ℕ × ℕ)) : ℕ := (P.map fun p => p.1 + p.2 + 1).sum

@[simp] theorem poleSum_cons (p : ℕ × ℕ) (P : List (ℕ × ℕ)) :
    poleSum (p :: P) = p.1 + p.2 + 1 + poleSum P := rfl

noncomputable def pairConstant (p : ℕ × ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C (Fock.contractionCoefficient p.1 p.2 : R)

noncomputable def clearedForward (L : ℕ) (p : ℕ × ℕ) : LaurentPolynomial R :=
  ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (p.1 + p.2 + 1) * forwardTail R 0 L p.1 p.2

noncomputable def clearedReverse (L : ℕ) (p : ℕ × ℕ) : LaurentPolynomial R :=
  ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (p.1 + p.2 + 1) * reverseTail R 0 L p.1 p.2

def pairedLeftWeight (P : List (ℕ × ℕ)) : ℕ := (P.map fun p => 2 * p.1 + 1).sum

def pairedRightWeight (P : List (ℕ × ℕ)) : ℕ := (P.map fun p => 2 * p.2 + 1).sum

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_LaurentExterior
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

def DegreeBound (dir : ℤ) (p : LaurentPolynomial R) (a : ℤ) : Prop :=
  ∀ n ∈ p.coeff.support, dir * n ≤ a

@[simp] theorem degreeBound_zero (dir a : ℤ) : DegreeBound R dir 0 a := by
  simp [DegreeBound]

variable {ι M : Type*} [LinearOrder ι] [AddCommGroup M] [Module (LaurentPolynomial R) M]

def exteriorWeight (ω : ι → ℤ) (I : Finset ι) : ℤ := ∑ i ∈ I, ω i

def ExteriorBound (b : Module.Basis ι (LaurentPolynomial R) M) (dir : ℤ)
    (ω : ι → ℤ) (a : ℤ) (x : ExteriorAlgebra (LaurentPolynomial R) M) : Prop :=
  ∀ I, DegreeBound R dir (b.ExteriorAlgebra.repr x I) (exteriorWeight ω I + a)

@[simp] theorem exteriorBound_zero (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) : ExteriorBound R b dir ω a 0 := by
  intro I
  simp

noncomputable def colourParticleBasis :
    Module.Basis (ℕ ⊕ₗ ℕ) (LaurentPolynomial R) (OneParticle (LaurentPolynomial R)) :=
  (Finsupp.basisSingleOne : Module.Basis ℕ (LaurentPolynomial R)
    (OneParticle (LaurentPolynomial R))).reindex
      (Equiv.natSumNatEquivNat.symm.trans toLex)

def leftGrade (i : ℕ ⊕ₗ ℕ) : ℤ :=
  match ofLex i with
  | Sum.inl n => 2 * (n : ℤ) + 1
  | Sum.inr _ => 0

def rightGrade (i : ℕ ⊕ₗ ℕ) : ℤ :=
  match ofLex i with
  | Sum.inl _ => 0
  | Sum.inr n => 2 * (n : ℤ) + 1

def SourceBound (a : ℤ) (x : Fock (LaurentPolynomial R)) : Prop :=
  ExteriorBound R (colourParticleBasis R) 1 leftGrade (-a) x ∧
    ExteriorBound R (colourParticleBasis R) (-1) rightGrade a x

noncomputable def scaledPositive (m k : ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C (positiveCoefficient m k : R) * LaurentPolynomial.T (2 * ((k : ℤ) - m))

noncomputable def scaledNegative (m k : ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C (negativeCoefficient m k : R) * LaurentPolynomial.T (-2 * ((k : ℤ) + m + 1))

noncomputable def scaledSymbol (L m : ℕ) : Fock (LaurentPolynomial R) :=
  ExteriorAlgebra.ι (LaurentPolynomial R)
      (TwoColour.leftVector (LaurentPolynomial R) L (fun k => scaledPositive R m k)) +
    ExteriorAlgebra.ι (LaurentPolynomial R)
      (TwoColour.rightVector (LaurentPolynomial R) L (fun k => scaledNegative R m k))

noncomputable def unscaledSymbol (L m : ℕ) : Fock (LaurentPolynomial R) :=
  ExteriorAlgebra.ι (LaurentPolynomial R)
      (TwoColour.leftVector (LaurentPolynomial R) L
        (fun k => LaurentPolynomial.C (positiveCoefficient m k : R))) +
    ExteriorAlgebra.ι (LaurentPolynomial R)
      (TwoColour.rightVector (LaurentPolynomial R) L
        (fun k => LaurentPolynomial.C (negativeCoefficient m k : R)))

def sourceWeight (i : ℕ ⊕ ℕ) : ℤ :=
  match i with
  | Sum.inl m => 2 * (m : ℤ) + 1
  | Sum.inr _ => 0

noncomputable def sourceSymbol (L : ℕ) (i : ℕ ⊕ ℕ) : Fock (LaurentPolynomial R) :=
  match i with
  | Sum.inl m => scaledSymbol R L m
  | Sum.inr m => unscaledSymbol R L m

noncomputable def sourceCoefficients (L : ℕ) (i : ℕ ⊕ ℕ) :
    (Fin L → LaurentPolynomial R) × (Fin L → LaurentPolynomial R) :=
  match i with
  | Sum.inl m => (fun k => scaledPositive R m k, fun k => scaledNegative R m k)
  | Sum.inr m => (fun k => LaurentPolynomial.C (positiveCoefficient m k : R),
      fun k => LaurentPolynomial.C (negativeCoefficient m k : R))

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_KernelScaling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

noncomputable def colourParticles : Module.Basis (ℕ ⊕ₗ ℕ) R (OneParticle R) :=
  (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).reindex
    (Equiv.natSumNatEquivNat.symm.trans toLex)

def balanceGrade (i : ℕ ⊕ₗ ℕ) : ℤ := leftGrade i - rightGrade i

noncomputable def dilationParticleBy (ω : (ℕ ⊕ₗ ℕ) → ℤ) :
    OneParticle R →ₗ[R] OneParticle (LaurentPolynomial R) :=
  (colourParticles R).constr R
    (fun i => LaurentPolynomial.T (R := R) (ω i) • colourParticles (LaurentPolynomial R) i)

noncomputable def dilationBy (ω : (ℕ ⊕ₗ ℕ) → ℤ) :
    Fock R →ₐ[R] Fock (LaurentPolynomial R) :=
  ExteriorAlgebra.lift R
    ⟨((ExteriorAlgebra.ι (LaurentPolynomial R)).restrictScalars R).comp (dilationParticleBy R ω),
      fun m => ExteriorAlgebra.ι_sq_zero (R := LaurentPolynomial R) (dilationParticleBy R ω m)⟩

noncomputable abbrev dilation := dilationBy R balanceGrade

noncomputable def plainSymbol (L m : ℕ) : Fock R :=
  ExteriorAlgebra.ι R (TwoColour.leftVector R L (fun k => (positiveCoefficient m k : R))) +
    ExteriorAlgebra.ι R (TwoColour.rightVector R L (fun k => (negativeCoefficient m k : R)))

def wordWeight (A : List ℕ) : ℤ := (A.map fun m : ℕ => 2 * (m : ℤ) + 1).sum

@[simp] theorem wordWeight_cons (m : ℕ) (A : List ℕ) :
    wordWeight (m :: A) = 2 * (m : ℤ) + 1 + wordWeight A := rfl

noncomputable abbrev constantEmbedding := dilationBy R (fun _ => 0)

noncomputable def scaledMatrix (L : ℕ) (A : Index L) :
    Matrix (Index L) (Index L) (LaurentPolynomial R) :=
  fun I J => (dualSign J.val : LaurentPolynomial R) *
    (colourBasis (LaurentPolynomial R)).repr
      ((A.val.sort.map (scaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
      (colourIndex I.val J.val)

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Laplace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits

noncomputable def laplaceSeries (q : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' e : ℕ, q e * Real.exp (-t * (e : ℝ))

noncomputable def cumulativeWeight (q : ℕ → ℝ) (H : ℕ) : ℝ :=
  (Finset.range (H + 1)).sum q

end Lemmata.FockCircuits
end
end

section
-- module Solutions.OAIQ684.FockCircuits_MatchingResidue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators TensorProduct

namespace Lemmata.FockCircuits.Matching

section ExteriorBaseChange

variable (R M A : Type*) [CommRing R] [AddCommGroup M] [Module R M] [CommRing A] [Algebra R A]

theorem exteriorBaseChange_anticomm (x y : A ⊗[R] M) :
    (ExteriorAlgebra.ι R).baseChange A x * (ExteriorAlgebra.ι R).baseChange A y +
      (ExteriorAlgebra.ι R).baseChange A y * (ExteriorAlgebra.ι R).baseChange A x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b n =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm b a, ← TensorProduct.tmul_add, ExteriorAlgebra.ι_add_mul_swap,
        TensorProduct.tmul_zero]
    | add y z hy hz =>
      rw [map_add, mul_add, add_mul, add_add_add_comm, hy, hz, add_zero]
  | add x z hx hz =>
    rw [map_add, mul_add, add_mul, add_add_add_comm, hx, hz, add_zero]

theorem exteriorBaseChange_sq (x : A ⊗[R] M) :
    (ExteriorAlgebra.ι R).baseChange A x * (ExteriorAlgebra.ι R).baseChange A x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      ExteriorAlgebra.ι_sq_zero, TensorProduct.tmul_zero]
  | add x y hx hy =>
    rw [map_add, mul_add, add_mul, add_mul, hx, hy, zero_add, add_zero,
      add_comm, exteriorBaseChange_anticomm]

noncomputable def exteriorBaseChangeHom :
    ExteriorAlgebra A (A ⊗[R] M) →ₐ[A] A ⊗[R] ExteriorAlgebra R M :=
  ExteriorAlgebra.lift A ⟨(ExteriorAlgebra.ι R).baseChange A, exteriorBaseChange_sq R M A⟩

noncomputable def exteriorBaseChangeInvRight :
    ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra A (A ⊗[R] M) :=
  ExteriorAlgebra.lift R
    ⟨(ExteriorAlgebra.ι A).restrictScalars R ∘ₗ TensorProduct.mk R A M 1,
      fun m => by simp [ExteriorAlgebra.ι_sq_zero]⟩

theorem exteriorBaseChangeInvRight_ι (m : M) :
    exteriorBaseChangeInvRight R M A (ExteriorAlgebra.ι R m) =
      ExteriorAlgebra.ι A ((1 : A) ⊗ₜ[R] m) := by
  simp [exteriorBaseChangeInvRight]

noncomputable def exteriorBaseChangeInv :
    A ⊗[R] ExteriorAlgebra R M →ₐ[A] ExteriorAlgebra A (A ⊗[R] M) :=
  Algebra.TensorProduct.lift (Algebra.ofId A _) (exteriorBaseChangeInvRight R M A)
    (fun a x => Algebra.commute_algebraMap_left a (exteriorBaseChangeInvRight R M A x))

theorem exteriorBaseChangeInv_tmul_ι (a : A) (m : M) :
    exteriorBaseChangeInv R M A (a ⊗ₜ[R] ExteriorAlgebra.ι R m) =
      ExteriorAlgebra.ι A (a ⊗ₜ[R] m) := by
  change algebraMap A (ExteriorAlgebra A (A ⊗[R] M)) a *
    exteriorBaseChangeInvRight R M A (ExteriorAlgebra.ι R m) = _
  rw [exteriorBaseChangeInvRight_ι, ← Algebra.smul_def, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one]

theorem exteriorBaseChangeHom_ι (a : A) (m : M) :
    exteriorBaseChangeHom R M A (ExteriorAlgebra.ι A (a ⊗ₜ[R] m)) =
      a ⊗ₜ[R] ExteriorAlgebra.ι R m := by
  simp [exteriorBaseChangeHom]

/-- Local replacement for the base change equivalence of exterior algebras. -/
noncomputable def exteriorBaseChange :
    A ⊗[R] ExteriorAlgebra R M ≃ₐ[A] ExteriorAlgebra A (A ⊗[R] M) :=
  AlgEquiv.symm <| AlgEquiv.ofAlgHom (exteriorBaseChangeHom R M A) (exteriorBaseChangeInv R M A)
    (by
      apply Algebra.TensorProduct.ext
      · apply Algebra.ext_id
      · apply ExteriorAlgebra.hom_ext
        apply LinearMap.ext
        intro m
        change exteriorBaseChangeHom R M A
            (exteriorBaseChangeInv R M A ((1 : A) ⊗ₜ[R] ExteriorAlgebra.ι R m)) =
          (1 : A) ⊗ₜ[R] ExteriorAlgebra.ι R m
        rw [exteriorBaseChangeInv_tmul_ι, exteriorBaseChangeHom_ι])
    (by
      apply ExteriorAlgebra.hom_ext
      apply TensorProduct.AlgebraTensorModule.ext
      intro a m
      change exteriorBaseChangeInv R M A
          (exteriorBaseChangeHom R M A (ExteriorAlgebra.ι A (a ⊗ₜ[R] m))) =
        ExteriorAlgebra.ι A (a ⊗ₜ[R] m)
      rw [exteriorBaseChangeHom_ι, exteriorBaseChangeInv_tmul_ι])

end ExteriorBaseChange

variable (R : Type*) [CommRing R]

noncomputable def poleSelector (s : R) (d : ℕ) : Polynomial R →ₗ[R] R :=
  ∑ j ∈ Finset.range (d + 1), s ^ (d - j) • Polynomial.lcoeff R j

variable {α : Type*}

noncomputable def sourceNormalMap (x : α → OneParticle R × OneParticle R) :
    ExteriorAlgebra R (α →₀ R) →ₗ[R] Module.End R (Fock R) :=
  (Fock.normalSymbol R).comp
    (ExteriorAlgebra.map (Finsupp.linearCombination R x)).toLinearMap

noncomputable def residueMap (s : R) (d : ℕ) (x : α → OneParticle R × OneParticle R) :
    ExteriorAlgebra (Polynomial R) (Polynomial R ⊗[R] (α →₀ R)) →ₗ[R]
      Module.End R (Fock R) :=
  (TensorProduct.lid R (Module.End R (Fock R))).toLinearMap.comp
    ((TensorProduct.map (poleSelector R s d) (sourceNormalMap R x)).comp
      (LinearMap.restrictScalars R
        (exteriorBaseChange R (α →₀ R) (Polynomial R)).symm.toLinearMap))

noncomputable def extendedSource (i : α) : Polynomial R ⊗[R] (α →₀ R) :=
  (1 : Polynomial R) ⊗ₜ[R] Finsupp.single i 1

noncomputable def extendedBasis :
    Module.Basis α (Polynomial R) (Polynomial R ⊗[R] (α →₀ R)) :=
  (Finsupp.basisSingleOne : Module.Basis α R (α →₀ R)).baseChange (Polynomial R)

@[simp] theorem extendedBasis_apply (i : α) :
    extendedBasis R i = extendedSource R i := by
  simp [extendedBasis, Module.Basis.baseChange_apply, extendedSource]

noncomputable def sourceForm (κ : α → α → Polynomial R) :
    LinearMap.BilinForm (Polynomial R) (Polynomial R ⊗[R] (α →₀ R)) :=
  (extendedBasis R).constr (Polynomial R)
    (fun i => (extendedBasis R).constr (Polynomial R) (κ i))

@[simp] theorem sourceForm_apply (κ : α → α → Polynomial R) (i j : α) :
    sourceForm R κ (extendedSource R i) (extendedSource R j) = κ i j := by
  rw [← extendedBasis_apply, ← extendedBasis_apply]
  simp only [sourceForm, Module.Basis.constr_basis]

def crossGamma (γ : ℕ → ℕ → R) (i j : ℕ ⊕ ℕ) : R :=
  match i, j with
  | Sum.inl m, Sum.inr n => γ m n
  | Sum.inr n, Sum.inl m => -γ m n
  | _, _ => 0

def crossPole (i j : ℕ ⊕ ℕ) : ℕ :=
  Sum.elim id id i + Sum.elim id id j + 1

noncomputable def forwardPolynomial (γ : ℕ → ℕ → R) (i j : ℕ ⊕ ℕ) : Polynomial R :=
  match i, j with
  | Sum.inl m, Sum.inr n => Polynomial.monomial (m + n + 1) (γ m n)
  | _, _ => 0

noncomputable def commonForm (γ : ℕ → ℕ → R) :
    LinearMap.BilinForm (Polynomial R) (Polynomial R ⊗[R] ((ℕ ⊕ ℕ) →₀ R)) :=
  alternatingPart (Polynomial R) (sourceForm R (forwardPolynomial R γ))

noncomputable def selectedEvaluate (s : R) (d : ℕ) (γ : α → α → R)
    (p : α → α → ℕ) (x : α → OneParticle R × OneParticle R) (T : List (Term α)) :
    Module.End R (Fock R) :=
  (T.map fun t =>
    (if (t.pairs.map fun q => p q.1 q.2).sum ≤ d then
      s ^ (d - (t.pairs.map fun q => p q.1 q.2).sum) * coefficient R γ t else 0) •
        Fock.normalList R (t.remaining.map x)).sum

end Lemmata.FockCircuits.Matching
end
end

section
-- module Solutions.OAIQ684.FockCircuits_PartitionAnalysis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators Topology

namespace Lemmata.FockCircuits

open Filter MeasureTheory Set

noncomputable def fermionLog (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))

noncomputable def fermionIntegral : ℝ := ∫ x in Ioi (0 : ℝ), fermionLog x

end Lemmata.FockCircuits
end
end

section
-- module Solutions.OAIQ684.FockCircuits_SignedKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

abbrev SourceIndex := ℕ ⊕ ℕ

def derivative (i : SourceIndex) : ℕ := Sum.elim id id i

def leftSourceWeight (i : SourceIndex) : ℕ :=
  match i with
  | Sum.inl m => 2 * m + 1
  | Sum.inr _ => 0

def rightSourceWeight (i : SourceIndex) : ℕ :=
  match i with
  | Sum.inl _ => 0
  | Sum.inr m => 2 * m + 1

def sourceEnergy (A : List ℕ) : ℕ := Matching.weight id A

@[simp] theorem sourceEnergy_nil : sourceEnergy [] = 0 := rfl

@[simp] theorem sourceEnergy_cons (m : ℕ) (A : List ℕ) :
    sourceEnergy (m :: A) = 2 * m + 1 + sourceEnergy A := rfl

def IsCrossPair (p : SourceIndex × SourceIndex) : Prop :=
  (∃ m n, p = (Sum.inl m, Sum.inr n)) ∨ (∃ m n, p = (Sum.inr n, Sum.inl m))

def orientPair (p : SourceIndex × SourceIndex) : ℕ × ℕ :=
  match p.1, p.2 with
  | Sum.inr n, Sum.inl m => (m, n)
  | i, j => (derivative i, derivative j)

def orientedPairs (t : Matching.Term SourceIndex) : List (ℕ × ℕ) := t.pairs.map orientPair

variable (R : Type*) [CommRing R]

noncomputable def normalCoefficient (L : ℕ) (A : List SourceIndex) (I J : Finset ℕ) :
    LaurentPolynomial R :=
  (colourBasis (LaurentPolynomial R)).repr
    (Fock.normalList (LaurentPolynomial R)
      (TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)))
      (TwoColour.kernel (LaurentPolynomial R) L)) (colourIndex I J)

noncomputable def normalSource (L : ℕ) (i : SourceIndex) :
    OneParticle (LaurentPolynomial R) × OneParticle (LaurentPolynomial R) :=
  (TwoColour.leftVector (LaurentPolynomial R) L (sourceCoefficients R L i).1,
    TwoColour.leftVector (LaurentPolynomial R) L (sourceCoefficients R L i).2)

noncomputable def kernelEntry (L : ℕ) (I J : Finset ℕ) :
    Module.End (LaurentPolynomial R) (Fock (LaurentPolynomial R)) →ₗ[LaurentPolynomial R]
      LaurentPolynomial R :=
  (Finsupp.lapply (colourIndex I J)).comp
    ((colourBasis (LaurentPolynomial R)).repr.toLinearMap.comp
      (LinearMap.applyₗ (R := LaurentPolynomial R) (TwoColour.kernel (LaurentPolynomial R) L)))

noncomputable def commonTerm (L d : ℕ) (t : Matching.Term SourceIndex) (I J : Finset ℕ) :
    LaurentPolynomial R :=
  (if poleSum (orientedPairs t) ≤ d then
    (LaurentPolynomial.T (R := R) 2 - 1) ^ (d - poleSum (orientedPairs t)) *
      Matching.coefficient (LaurentPolynomial R)
        (Matching.crossGamma (LaurentPolynomial R)
          (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))) t else 0) *
    normalCoefficient R L t.remaining I J

noncomputable def actualTerm (L d : ℕ) (t : Matching.Term SourceIndex) (I J : Finset ℕ) :
    LaurentPolynomial R :=
  (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    Matching.coefficient (LaurentPolynomial R)
      (fun i j => Fock.coordinateDual (LaurentPolynomial R)
        (normalSource R L i).2 (normalSource R L j).1) t *
    normalCoefficient R L t.remaining I J

noncomputable def reverseScalar (L d : ℕ) (t : Matching.Term SourceIndex) (I J : Finset ℕ) : R :=
  if t.remaining = [] then
    ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
      ((-1 : R) ^ d *
        ((orientedPairs t).map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod)
  else 0

noncomputable def colourEntry (I J : Finset ℕ) :
    Fock (LaurentPolynomial R) →ₗ[LaurentPolynomial R] LaurentPolynomial R :=
  (Finsupp.lapply (colourIndex I J)).comp (colourBasis (LaurentPolynomial R)).repr.toLinearMap

noncomputable def productPolynomial (L d : ℕ) (A B : List SourceIndex) (I J : Finset ℕ) :
    LaurentPolynomial R :=
  (LaurentPolynomial.T (R := R) 2 - 1) ^ d * colourEntry R I J
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
      (Fock.normalList (LaurentPolynomial R) (B.map (normalSource R L))
        (TwoColour.kernel (LaurentPolynomial R) L)))

noncomputable def augmentationEntry : Module.End R (Fock R) →ₗ[R] R :=
  (Fock.augmentation R).toLinearMap.comp (LinearMap.applyₗ (R := R) (1 : Fock R))

noncomputable def fullMatchingSum (γ : SourceIndex → SourceIndex → R)
    (T : List (Matching.Term SourceIndex)) : R :=
  (T.map fun t => if t.remaining = [] then Matching.coefficient R γ t else 0).sum

noncomputable def vacuumSource (L : ℕ) (i : SourceIndex) : OneParticle R × OneParticle R :=
  match i with
  | Sum.inl m =>
    (finiteVector R L (fun k => (positiveCoefficient m k : R)),
      finiteVector R L (fun k => (negativeCoefficient m k : R)))
  | Sum.inr n => (Finsupp.single n 1, 0)

noncomputable def reverseFullSum (A B : List ℕ) : R :=
  ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map fun t =>
    if t.remaining = [] then
      (t.sign : R) *
        ((orientedPairs t).map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod
    else 0).sum

noncomputable def normalMatrix (L : ℕ) (S : List ((Fin L → R) × (Fin L → R))) :
    Matrix (Index L) (Index L) R :=
  fun I J => (Fock.basis R).repr
    (Fock.normalList R (plainList R L S) (Fock.basis R J.val)) I.val

noncomputable def constantMatrix (L : ℕ) (B : Index L) :
    Matrix (Index L) (Index L) (LaurentPolynomial R) :=
  fun I J => LaurentPolynomial.C (matrix R L (Pi.single B 1) I J)

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Strip_Dims
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
namespace Dims
abbrev Tape := List ℕ

def Pin : Tape → Type
| [] => Unit
| n::l => Fin n × Pin l

-- wrapper to enter and exit a lens by heading dimension
abbrev node {n l} : Fin n × Pin l → Pin (n::l) := id
def hinge (n l) : Fin n × Pin l ≃ Pin (n::l) := Equiv.refl _

def room (s:Tape) := s.prod
@[simp] theorem room_nil : room [] = 1 := rfl
@[simp] theorem room_cons (i : ℕ) (s : Tape) : room (i::s)=i*room s := rfl

-- split/join
def Union (s t : Tape) : Pin s × Pin t ≃ Pin (s++t) :=
  match s with
  | [] => {
    toFun := fun i => i.2
    invFun := fun i => ((),i)
    left_inv := by rintro ⟨_,_⟩; rfl
    right_inv := fun _ => rfl }
  | a::s =>
    -- app cons reduces
    ((Equiv.prodAssoc (Fin a) _ _).trans
      ((Equiv.refl (Fin a)).prodCongr (Union s t))).trans (hinge a (s++t))
@[simp] theorem app_cons {a} {s t : Tape} (b : Fin a) (p : Pin s) (q : Pin t) :
    Union (a::s) t (node (b,p),q)=node (b,Union s t (p,q)) := rfl

end Dims
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Adic_Words
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open Strip.Dims

variable {p l : ℕ}

instance power_inst [NeZero p] : NeZero (p^l) := ⟨Nat.ne_of_gt (pow_pos (Nat.pos_of_ne_zero (NeZero.ne _)) _)⟩
end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_TMProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/-- Fixed structured program over stack instructions on (finitely many) named registers.
End of a program is return (a final program ends by halting). `tie a` creates a local
recursion in the *control*: within a, `again 0` means re-enter a. Nested blocks can
refer to an outer block with `again 1`, etc. Unbound references have no successful
execution. The tape implementation will use a stack for return addresses. -/
inductive Prog (A : Type) : Type
  | pass
  | push (i : ℕ) (x : A)
  | pop (i : ℕ)
  | look (i : ℕ) (c : Option A → Prog A)
  | join (c d : Prog A)
  | tie (body : Prog A)
  | again (up : ℕ)

/-- Data register assignment; register numbers will not be computed by the machine. -/
abbrev Reg (A : Type) := ℕ → List A
abbrev Scope (A : Type) := List (Prog A)

namespace Prog
variable {A : Type}

/-- Costs include entry at every program node and the control branch to the second
subprogram of a sequence after the first returns (on tape this pops a return address).
Entry into recursion does not copy data. -/
inductive Run : Scope A → Prog A → Reg A → ℕ → Reg A → Prop
  | pass {Γ r} : Run Γ .pass r 1 r
  | push {Γ i x r} : Run Γ (.push i x) r 1 (Function.update r i (x::r i))
  | pop {Γ i r} : Run Γ (.pop i) r 1 (Function.update r i (r i).tail)
  | look {Γ i c r n r'} : Run Γ (c (r i).head?) r n r' → Run Γ (.look i c) r (1+n) r'
  | join {Γ c d r n₁ s n₂ t} :
    Run Γ c r n₁ s → Run Γ d s n₂ t → Run Γ (.join c d) r (1+n₁+1+n₂) t
  | tie {Γ c r n r'} :
    Run (c::Γ) c r n r' → Run Γ (.tie c) r (1+n) r'
  | again {Γ i c r n r'} :
    Γ[i]? = some c → Run (Γ.drop i) c r n r' → Run Γ (.again i) r (1+n) r'

end Prog

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Tree
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Our tape programming API will use stacks of trees. Root first encoding means we may use
head inspection/construction in O(1) even if there is a long uncharged suffix.
-/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code

inductive Tree
  | atom (b : Bool)
  | fork (x y : Tree)
deriving DecidableEq

inductive Ltr
  | bit (b : Bool)
  | node
  | sep
deriving DecidableEq

abbrev Cmd := Prog Ltr
abbrev Env := Scope Ltr
abbrev Deck := Reg Tree

namespace Tree

def count : Tree → ℕ
  | atom _ => 1
  | fork x y => count x + count y + 1

theorem count_pos (x : Tree) : 0 < count x := by cases x <;> simp [count]

def spell : Tree → List Ltr
  | atom b => [.bit b]
  | fork x y => .node :: spell x ++ spell y

@[simp]
theorem spell_length (x : Tree) : (spell x).length = x.count := by
  induction x <;> simp_all [spell,count]

/-- Consume by reversing the construction, so moved records arrive mirrored. -/
def flip : Tree → Tree
  | atom b => atom b
  | fork x y => fork y.flip x.flip

@[simp]
theorem flip_flip (x : Tree) : x.flip.flip = x := by induction x <;> simp_all [flip]

@[simp]
theorem count_flip (x : Tree) : x.flip.count = x.count := by
  induction x <;> simp_all [flip,count,add_comm]

end Tree

def letters (r : Deck) : Reg Ltr := fun i => (r i).flatMap Tree.spell

def pile (i : ℕ) (z : Tree) (r : Deck) : Deck := Function.update r i (z::r i)

@[simp]
theorem pile_self (i z r) : pile i z r i = z::r i := Function.update_self _ _ _

@[simp]
theorem pile_else (i z r j) (h : j ≠ i) : pile i z r j = r j := Function.update_of_ne h _ _

theorem letters_pile (i z r) :
    letters (pile i z r) = Function.update (letters r) i (Tree.spell z ++ letters r i) := by
  funext j
  by_cases h : j=i
  · subst j; simp [letters]
  · simp [letters,pile_else _ _ _ _ h,Function.update_of_ne h]

theorem pile_comm (i z r j w) (h : i≠j) :
    pile i z (pile j w r) = pile j w (pile i z r) := by
  funext a; by_cases ha : a=i <;> by_cases hb : a=j <;> subst_vars <;> simp_all [ne_eq]

theorem pile_far (i j : ℕ) (h : i ≠ j) (z : Tree) (r : Deck) :
    letters (pile i z r) j = letters r j := by rw [letters_pile, Function.update_of_ne (Ne.symm h)]

@[simp]
theorem letters_here (i z r) : letters (pile i z r) i = Tree.spell z ++ letters r i := by
  rw [letters_pile, Function.update_self]

/-- Budget relation on tree states. n is an upper bound on the successful run cost;
`env` is a static control scope from the low-level language. -/
def Fits (env : Env) (c : Cmd) (r s : Deck) (n : ℕ) : Prop :=
  ∃ t ≤ n, Prog.Run env c (letters r) t (letters s)

namespace Fits

theorem mono {env c r s n} {m : ℕ} (h : Fits env c r s n) (e : n ≤ m) : Fits env c r s m := by
  obtain ⟨t,h,h'⟩ := h
  exact ⟨t,h.trans e,h'⟩

theorem pass {env} (r : Deck) : Fits env .pass r r 1 := ⟨1,le_rfl,.pass⟩

theorem join {env c r s n d u t} (h : Fits env c r s n) (g : Fits env d s u t) :
    Fits env (.join c d) r u (n+t+2) := by
  obtain ⟨w,hw,h'⟩ := h
  obtain ⟨v,hv,g'⟩ := g
  exact ⟨1+w+1+v, by omega, h'.join g'⟩

theorem tie {env c r s n} (h : Fits (c::env) c r s n) :
    Fits env (.tie c) r s (n+1) := by
  obtain ⟨w,hw,h'⟩ := h
  exact ⟨1+w, by omega, h'.tie⟩

theorem again {env i b c r s n} (e : env[i]? = some b) (d : c=Prog.again i)
    (h : Fits (List.drop i env) b r s n) : Fits env c r s (n+1) := by
  obtain ⟨w,hw,h'⟩ := h
  exact ⟨1+w, by omega, d ▸ (.again e h')⟩

theorem again0 {env b r s n} (h : Fits (b::env) b r s n) :
    Fits (b::env) (.again 0) r s (n+1) :=
  again (i := 0) (by simp) rfl h

/-- If the relation is parametric in r, this shares arbitrary parked data without a visit. -/
def value (env : Env) (c : Cmd) (i : ℕ) (z w : Tree) (n : ℕ) :=
  ∀ r, Fits env c (pile i z r) (pile i w r) n

end Fits

/-- Root-level instructions. -/
def give (i : ℕ) (b : Bool) : Cmd := .push i (.bit b)

def pack (i : ℕ) : Cmd := .push i .node

/-- Inspect and remove one constructor from a nonempty stack. The two arms handle
atoms by value, or pairs exposing both subtrees in order. A production of .pass in
the default arm is arbitrary. -/
def splitRoot (i : ℕ) (leaf : Bool → Cmd) (pair : Cmd) : Cmd :=
  .look i (fun top => .join (.pop i) (match top with
    | some (.bit x) => leaf x
    | some .node => pair
    | _ => .pass))

theorem fits_give (b : Bool) (r : Deck) (i : ℕ) (env : Env) :
    Fits env (give i b) r (pile i (.atom b) r) 1 := by
  refine ⟨1,le_rfl,?_⟩
  rw [letters_pile]
  exact .push

theorem fits_pack (x y : Tree) (r : Deck) (i) (env : Env) :
    Fits env (pack i) (pile i x (pile i y r)) (pile i (.fork x y) r) 1 := by
  refine ⟨1,le_rfl,?_⟩
  have h : Function.update (letters (pile i x (pile i y r))) i
      (.node :: (letters (pile i x (pile i y r))) i) = letters (pile i (.fork x y) r) := by
    funext j
    by_cases hj : j=i
    · subst j; simp [Tree.spell, List.append_assoc]
    · simp [pile_far _ _ (Ne.symm hj), Function.update_of_ne hj]
  rw [← h]
  exact .push

theorem lowSplit {r s t : Reg Ltr} {e : Ltr} {i} {l : List Ltr}
    {env : Env} {f : Option Ltr → Cmd} {n}
    (he : r i=e::l)
    (hr : Function.update r i l = s)
    (h : Prog.Run env (f (some e)) s n t) :
    Prog.Run env (.look i fun o => .join (.pop i) (f o)) r (1+(1+1+1+n)) t := by
  rw [← hr] at h
  apply Prog.Run.look
  rw [he, List.head?_cons]
  have hpop : Prog.Run env (Prog.pop i) r 1 (Function.update r i l) := by
    convert Prog.Run.pop (Γ := env) (r := r) (i := i) using 1
    all_goals try with_reducible_and_instances rfl
    simp [he]
  exact hpop.join h

theorem fits_bit {b : Bool} {r s : Deck} {i : ℕ} {c : Bool → Cmd} {d : Cmd} {n env}
    (h : Fits env (c b) r s n) :
    Fits env (splitRoot i c d) (pile i (.atom b) r) s (n+4) := by
  obtain ⟨t,e,g⟩ := h
  unfold Fits splitRoot
  refine ⟨1+(1+1+1+t), by omega, lowSplit (e := .bit b) (l := letters r i) ?_ ?_ g⟩
  · rw [letters_here]; rfl
  · funext j
    by_cases hj : j=i
    · subst j; simp
    · simp [Function.update_of_ne hj, pile_far _ _ (Ne.symm hj)]

theorem fits_pair {x y : Tree} {r s : Deck} {i : ℕ} {c : Bool → Cmd} {d : Cmd} {n env}
    (h : Fits env d (pile i x (pile i y r)) s n) :
    Fits env (splitRoot i c d) (pile i (.fork x y) r) s (n+4) := by
  obtain ⟨t,e,g⟩ := h
  unfold Fits splitRoot
  refine ⟨1+(1+1+1+t), by omega,
    lowSplit (e := .node) (l := letters (pile i x (pile i y r)) i) ?_ ?_ g⟩
  · simp [Tree.spell, List.append_assoc]
  · funext j
    by_cases hj : j=i
    · subst j; simp
    · simp [Function.update_of_ne hj, pile_far _ _ (Ne.symm hj)]

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Move
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code

def scatter (l : List ℕ) (x : Tree) (r : Deck) : Deck :=
  l.foldr (fun i => pile i x) r

theorem scatter_nil (x : Tree) (r : Deck) : scatter [] x r = r := rfl
theorem scatter_cons (i l x r) : scatter (i::l) x r = pile i x (scatter l x r) := rfl

theorem pile_scatter (l : List ℕ) (x : Tree) (r : Deck) (i) (y : Tree) (h : i ∉ l) :
    pile i y (scatter l x r) = scatter l x (pile i y r) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [scatter_cons, pile_comm i y _ j x h.1, ih h.2]

/-- Macros with a fixed list of stack parameters in the program. -/
def flood (l : List ℕ) (c : ℕ → Cmd) : Cmd :=
  match l with
  | [] => .pass
  | i::l => (c i).join (flood l c)

theorem fits_flood_atom (b : Bool) (d : List ℕ) (env : Env) (r : Deck) (hd : d.Nodup) :
    Fits env (flood d (fun i => give i b)) r (scatter d (.atom b) r) (3*d.length+1) := by
  induction d generalizing r with
  | nil => exact Fits.pass _
  | cons i l ih =>
    simp only [List.nodup_cons] at hd
    rw [flood, scatter_cons, pile_scatter l _ r i _ hd.1]
    -- simp didn't know order? x=y
    simp only [List.length_cons]
    exact ((fits_give b r i env).join (ih _ hd.2)).mono (by omega)

theorem fits_flood_pack (x y : Tree) (d : List ℕ) (env : Env) (r : Deck) (hd : d.Nodup) :
    Fits env (flood d pack) (scatter d x (scatter d y r)) (scatter d (.fork x y) r) (3*d.length+1) := by
  induction d generalizing r with
  | nil => simpa [scatter_nil, flood] using Fits.pass (env := env) r
  | cons i l ih =>
    simp only [List.nodup_cons] at hd
    have hw := ih (pile i (.fork x y) r) hd.2
    simp only [scatter_cons, flood]
    have hm := fits_pack x y (scatter l x (scatter l y r)) i env
    -- input pile i x (scatter l x (pile i y ...))
    rw [← pile_scatter l x (scatter l y r) i y hd.1]
    -- ih with packed parked on i
    rw [← pile_scatter l y r i (.fork x y) hd.1,
        ← pile_scatter l x (scatter l y r) i (.fork x y) hd.1,
        ← pile_scatter l (.fork x y) r i (.fork x y) hd.1] at hw
    simp only [List.length_cons]
    exact (hm.join hw).mono (by omega)

/-- Consume the value on i, sending a reflected copy to each of d. -/
def forwardBody (i : ℕ) (d : List ℕ) :=
  splitRoot i (fun b => flood d (fun j => give j b)) <|
    (.join (.again 0) (.join (.again 0) (flood d pack)))

def forward (i : ℕ) (d : List ℕ) : Cmd :=
  Prog.tie (forwardBody i d)

theorem fits_forward_body (i : ℕ) (d : List ℕ) (hd : d.Nodup) (hi : i ∉ d)
    (env : Env) (x : Tree) (r : Deck) :
    Fits (forwardBody i d::env) (forwardBody i d)
      (pile i x r) (scatter d x.flip r) ((16+3*d.length)*x.count) := by
  let g := forwardBody i d :: env
  change Fits g _ _ _ _
  induction x generalizing r with
  | atom b =>
    exact (fits_bit (fits_flood_atom b d _ r hd)).mono (by
      dsimp [Tree.count]; omega)
  | fork x y hx hy =>
    have ha := Fits.again0 (hx (pile i y r))
    rw [← pile_scatter d x.flip r i y hi] at ha
    have hb := Fits.again0 (hy (scatter d x.flip r))
    have hc := fits_flood_pack y.flip x.flip d g r hd
    exact (fits_pair (ha.join (hb.join hc))).mono (by
      simp only [Tree.count, Nat.mul_add, Nat.mul_one]
      omega)

theorem fits_forward (i : ℕ) (d : List ℕ) (hd : d.Nodup) (hi : i ∉ d)
    (env : Env) (x : Tree) (r : Deck) :
    Fits env (forward i d)
      (pile i x r) (scatter d x.flip r) ((17+3*d.length)*x.count) :=
  (Fits.tie (fits_forward_body i d hd hi _ _ _)).mono (by
    let a := d.length
    have h : 17+3*d.length = (16+3*d.length)+1 := by omega
    rw [h]; simp only [Nat.add_mul, Nat.one_mul]
    have := x.count_pos
    omega)

/-- The empty list of destinations discards the value. -/
def discard (i : ℕ) := forward i []

/-- Move using an intermediate stack, restoring it. Make this a third, fresh register,
charged and accessed only for this value. -/
def move (i j u : ℕ) : Cmd :=
  (forward i [u]).join (forward u [j])

/-- Copy using an intermediate stack (j=i also possible? destinations must be distinct,
no use). -/
def clone (i j u : ℕ) : Cmd :=
  (forward i [u]).join (forward u [i,j])

theorem fits_discard (i : ℕ) (x : Tree) (env r) :
    Fits env (discard i) (pile i x r) r (17*x.count) :=
  fits_forward i [] (by simp) (by simp) env x r

theorem fits_move {i j u : ℕ} (h : i≠u) (e : u≠j) (x : Tree) (env r) :
    Fits env (move i j u) (pile i x r) (pile j x r) (42*x.count) := by
  have ha := fits_forward i [u] (by simp) (by simpa using h) env x r
  have hb := fits_forward u [j] (by simp) (by simpa using e) env x.flip r
  change Fits env _ _ (pile u x.flip r) _ at ha
  change Fits env _ _ (pile j _ r) _ at hb
  simp only [Tree.flip_flip,Tree.count_flip,List.length_cons,List.length_nil] at hb
  exact (ha.join hb).mono (by
    simp only [List.length_cons,List.length_nil]
    have := x.count_pos
    omega)

theorem fits_clone {i j u : ℕ} (h : i≠u) (e : u≠j) (f : i≠j) (x : Tree) (env r) :
    Fits env (clone i j u) (pile i x r) (pile i x (pile j x r)) (45*x.count) := by
  have ha := fits_forward i [u] (by simp) (by simpa using h) env x r
  have hb := fits_forward u [i,j] (by simpa using f) (by simp [e,Ne.symm h]) env x.flip r
  change Fits env _ _ (pile u x.flip r) _ at ha
  change Fits env _ _ (pile i _ (pile j _ r)) _ at hb
  simp only [Tree.flip_flip,Tree.count_flip,List.length_cons,List.length_nil] at hb
  exact (ha.join hb).mono (by
    simp only [List.length_cons,List.length_nil]
    have := x.count_pos
    omega)

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Task
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Algorithms on prefix tree encodings

A Task quantifies over a ghost parameter; e.g. at all x in a mathematical specification
domain the program must run taking the tree query(x) to reply(x) with budget ∝ budget(x)+1.
Thus it specifies the procedure directly on encoded inputs; no computable promise
recognition is required. It must work on top of parked data on *all* stacks, and clean
up all auxiliary work. Different algorithms can compose without assumptions about the
number of stacks they privately use. The compile theorem automatically takes care of
finiteness.

A common example (`Easy` below) is when the parameter is the input itself and time is
allowed linear in its encoded size. We use the typeclass `Codec` for most examples;
for example, a pair always costs one more constructor than the concatenation of the
two top-level encodings. We don't need to require that a Codec is injective; we reason
directly about particular encodings and the final theorem will ask for exactly the
output letters. No decoding step is implicit between composing procedures.
-/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
variable {X Y Z : Type*}

def Task (budget : X → ℕ) (query reply : X → Tree) : Prop :=
  ∃ c : Cmd, ∃ C : ℕ, ∀ x env, Fits.value env c 0 (query x) (reply x) (C*(budget x+1))

namespace Task
variable {b b' : X → ℕ} {p q r : X → Tree}

theorem bound (h : Task b p q) (D : ℕ) (x : ∀ x, b x + 1 ≤ D*(b' x+1)) :
    Task b' p q := by
  obtain ⟨c,C,e⟩ := h
  refine ⟨c,C*D,fun i env r => (e i env r).mono ?_⟩
  simpa [Nat.mul_assoc] using Nat.mul_le_mul_left C (x i)

theorem mono (h : Task b p q) (e : ∀ x, b x ≤ b' x) :
    Task b' p q :=
  h.bound 1 fun x => by rw [one_mul]; specialize e x; omega

theorem on (h : Task b p q) (f : Y → X) :
    Task (fun x => b (f x)) (fun x => p (f x)) (fun x => q (f x)) := by
  obtain ⟨c,C,h⟩ := h
  exact ⟨c,C,fun x => h (f x)⟩

theorem self : Task b p p :=
  ⟨.pass,1,fun _ env r => (Fits.pass _).mono (by rw [one_mul]; omega)⟩

theorem bc_p1 (a b x y : ℕ) :
    a*(x+1)+b*(y+1)+2 ≤ (a+b+2)*(x+y+1) := by
  rw [Nat.add_mul, Nat.add_mul a b]
  have hx : a*(x+1) ≤ a*(x+y+1) := Nat.mul_le_mul_left _ (by omega)
  have hy : b*(y+1) ≤ b*(x+y+1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem compose (h : Task b p q) (e : Task b' q r) :
    Task (fun x => b x + b' x) p r := by
  obtain ⟨c,C,hc⟩ := h
  obtain ⟨d,D,hd⟩ := e
  exact ⟨.join c d, C+D+2, fun x env y => ((hc x env y).join (hd x env y)).mono (bc_p1 _ _ _ _)⟩

-- congruence syntax nicety
theorem conform (h : Task b p q) {b' : X → ℕ} {p' q' : X → Tree}
    (hb : ∀ x, b x=b' x) (hp : ∀ x, p x=p' x) (hq : ∀ x, q x=q' x) :
    Task b' p' q' := by
  simp only [funext hb,funext hp,funext hq] at h; exact h

end Task

class Codec (X : Type*) where
  send : X → Tree

export Codec (send)

instance instCodecBool : Codec Bool := ⟨Tree.atom⟩
instance instCodecUnit : Codec Unit := ⟨fun _ => Tree.atom false⟩
instance instCodecProd [Codec X] [Codec Y] : Codec (X × Y) := ⟨fun p => .fork (send p.1) (send p.2)⟩
instance instCodecOption [Codec X] : Codec (Option X) := ⟨fun | none => .atom false | some x => .fork (.atom true) (send x)⟩
instance instCodecSum [Codec X] [Codec Y] : Codec (X ⊕ Y) := ⟨fun
  | .inl x => .fork (.atom false) (send x)
  | .inr y => .fork (.atom true) (send y)⟩

def sendList [Codec X] : List X → Tree
  | [] => .atom false
  | x::s => .fork (send x) (sendList s)

instance instCodecList [Codec X] : Codec (List X) := ⟨sendList⟩

variable [Codec X] [Codec Y] [Codec Z]

@[simp] theorem send_prod (x : X × Y) : send x = .fork (send x.1) (send x.2) := rfl
@[simp] theorem send_none : send (none : Option X) = .atom false := rfl
@[simp] theorem send_some (x : X) : send (some x) = .fork (.atom true) (send x) := rfl
@[simp] theorem send_inl (x : X) : send (Sum.inl (β := Y) x) = .fork (.atom false) (send x) := rfl
@[simp] theorem send_inr (y : Y) : send (Sum.inr (α := X) y) = .fork (.atom true) (send y) := rfl
@[simp] theorem send_nil : send ([] : List X) = .atom false := rfl
@[simp] theorem send_cons (x : X) (s : List X) : send (x::s) = .fork (send x) (send s) := rfl

/-- Symbols in our tree representation -/
def size (x : X) : ℕ := (send x).count

theorem size_pos (x : X) : 0 < size x := (send x).count_pos
@[simp] theorem size_bit (x : Bool) : size x=1 := rfl
@[simp] theorem size_prod (x : X × Y) : size x = size x.1 + size x.2 + 1 := rfl
@[simp] theorem size_some (x : X) : size (some x)=size x+2 := by simp [size, Tree.count]; omega
@[simp] theorem size_none : size (none : Option X)=1 := rfl
@[simp] theorem size_nil : size ([] : List X)=1 := rfl
@[simp] theorem size_cons (x : X) (s : List X) : size (x::s)=size x+size s+1 := rfl
@[simp] theorem size_inl (x : X) : size (Sum.inl (β := Y) x) = size x+2 := by simp [size,Tree.count]; omega
@[simp] theorem size_inr (y : Y) : size (Sum.inr (α := X) y) = size y+2 := by simp [size,Tree.count]; omega

/-- Functional relation with input encoding. -/
abbrev Computes (b : X → ℕ) (f : X → Y) := Task b send fun x => send (f x)

protected theorem Computes.id {b : X → ℕ} : Computes b id := Task.self

protected theorem Computes.comp {b : X → ℕ} {t : Y → ℕ} {f : X → Y} {g : Y → Z}
    (h : Computes t g) (e : Computes b f) :
    Computes (fun i => b i+t (f i)) (g ∘ f) :=
  e.compose (h.on f)

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Product
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Prog

namespace Task
variable {X : Type*} {a d : X → ℕ} {f g h e : X → Tree}

theorem runBound {A} {env c r n s} (hr : Prog.Run (A := A) env c r n s) (j : ℕ) :
    (s j).length ≤ (r j).length + n := by
  induction hr with
  | pass => omega
  | @push Γ i x r =>
    by_cases hj : j=i
    · subst j; simp
    · simp [Function.update_of_ne hj]
  | @pop Γ i r =>
    by_cases hj : j=i
    · subst j
      simp; omega
    · simp [Function.update_of_ne hj]
  | look _ ih => omega
  | join _ _ ih jh => omega
  | tie _ ih => omega
  | again _ _ ih => omega

/-- Every task comes with an automatic bound on output size. -/
theorem sizeBound (ha : Task a f g) :
    ∃ C : ℕ, ∀ x, (g x).count ≤ (f x).count + C*(a x+1) := by
  obtain ⟨c,C,hc⟩ := ha
  refine ⟨C,fun x => ?_⟩
  obtain ⟨t,e,g'⟩ := hc x [] (fun _ => [])
  have hh := runBound g' 0
  simp only [letters_here, List.length_append, Tree.spell_length] at hh
  omega

/-- The left component is first. Wrapping a subcall there requires no scan or
movement of either component. -/
theorem left (ha : Task a f g) (h : X → Tree) :
    Task a (fun x => .fork (f x) (h x)) (fun x => .fork (g x) (h x)) := by
  obtain ⟨c,C,hc⟩ := ha
  refine ⟨splitRoot 0 (fun _ => .pass) (.join c (pack 0)), C+7, fun x env r => ?_⟩
  apply (fits_pair ((hc x env (pile 0 (h x) r)).join (fits_pack _ _ _ _ _))).mono
  rw [Nat.add_mul]
  omega

/-- Crossing to the right component costs a linear scan of the left component only. -/
theorem right (ha : Task a f g) (h : X → Tree) :
    Task (fun x => (h x).count+a x) (fun x => .fork (h x) (f x)) (fun x => .fork (h x) (g x)) := by
  obtain ⟨c,C,hc⟩ := ha
  refine ⟨splitRoot 0 (fun _ => .pass)
    ((move 0 1 2).join (c.join ((move 1 0 2).join (pack 0)))), 91+C, fun x env r => ?_⟩
  have h₁ := fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide) (h x) env (pile 0 (f x) r)
  have h₂ := hc x env (pile 1 (h x) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₁
  have h₃ := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide) (h x) env (pile 0 (g x) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₃
  have h₄ := fits_pack (h x) (g x) r 0 env
  refine (fits_pair (h₁.join (h₂.join (h₃.join h₄)))).mono ?_
  -- 2+2+2+1+4+84 <91*(count+1)
  have H : 11 ≤ 91 := by decide
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

theorem copy (f : X → Tree) :
    Task (fun x => (f x).count) f (fun x => .fork (f x) (f x)) := by
  refine ⟨(clone 0 1 2).join ((move 1 0 2).join (pack 0)), 100, fun x env r => ?_⟩
  have ha := fits_clone (i := 0) (j := 1) (u := 2) (by decide) (by decide) (by decide) (f x) env r
  rw [pile_comm 0 _ r 1 _ (by decide)] at ha
  have hb := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide) (f x) env (pile 0 (f x) r)
  exact (ha.join (hb.join (fits_pack _ _ _ _ _))).mono (by beta_reduce; omega)

/-- Can keep everything following x untouched while discarding x. -/
theorem dropLeft (f g : X → Tree) :
    Task (fun x => (f x).count) (fun x => .fork (f x) (g x)) g := by
  refine ⟨splitRoot 0 (fun _ => .pass) (discard 0),22,fun x env r => ?_⟩
  exact (fits_pair (fits_discard 0 _ env _)).mono (by beta_reduce; omega)

/-- A common, but linear-time on both sides, adapter. -/
theorem exchange (f g : X → Tree) :
    Task (fun x => (f x).count+(g x).count) (fun x => .fork (f x) (g x)) (fun x => .fork (g x) (f x)) := by
  refine ⟨splitRoot 0 (fun _ => .pass)
    ((move 0 1 2).join ((move 0 3 2).join ((move 1 0 2).join ((move 3 0 2).join (pack 0))))),
    90, fun x env r => ?_⟩
  have h₁ := fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide) (f x) env (pile 0 (g x) r)
  have h₂ := fits_move (i := 0) (u := 2) (j := 3) (by decide) (by decide) (g x) env (pile 1 (f x) r)
  have h₃ := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide) (f x) env (pile 3 (g x) r)
  have h₄ := fits_move (i := 3) (u := 2) (j := 0) (by decide) (by decide) (g x) env (pile 0 (f x) r)
  rw [pile_comm 1 _ _ 0 _ (by decide)] at h₁
  rw [pile_comm 3 _ _ 1 _ (by decide)] at h₂
  rw [pile_comm 0 _ _ 3 _ (by decide)] at h₃
  exact (fits_pair (h₁.join (h₂.join (h₃.join (h₄.join (fits_pack _ _ _ _ _)))))).mono (by beta_reduce; omega)

/-- Remove right component. This may cost linear time on the retained component too. -/
theorem dropRight (f g : X → Tree) :
    Task (fun x => (f x).count+(g x).count) (fun x => .fork (f x) (g x)) f :=
  ((exchange f g).compose (dropLeft g f)).bound 2 fun x => by omega

/-- A branch controlled by the root constructor plus its finite atom value. Costs a
constant number of instructions before the selected computation starts. -/
theorem control (b : X → Bool)
    -- tag b physically stored as left child atom
    (ha : Task (fun x : {x // b x=false} => a x) (fun x => f x) (fun x => g x))
    (hb : Task (fun x : {x // b x=true} => a x) (fun x => f x) (fun x => g x)) :
    Task a (fun x => .fork (.atom (b x)) (f x)) g := by
  obtain ⟨c,C,hc⟩ := ha
  obtain ⟨d,D,hd⟩ := hb
  refine ⟨splitRoot 0 (fun _ => .pass) (splitRoot 0 (fun i => bif i then d else c) .pass),
    C+D+8,fun x env r => ?_⟩
  cases e : b x
  · have h := hc ⟨x,e⟩ env r
    simp only [e]
    refine (fits_pair (fits_bit (b := false) (c := fun i => bif i then d else c) h)).mono ?_
    rw [Nat.add_mul,Nat.add_mul]
    dsimp only
    omega
  · have h := hd ⟨x,e⟩ env r
    simp only [e]
    refine (fits_pair (fits_bit (b := true) (c := fun i => bif i then d else c) h)).mono ?_
    rw [Nat.add_mul,Nat.add_mul]
    dsimp only
    omega

theorem tag (b : Bool) (f : X → Tree) :
    Task (fun _ => 0) f (fun x => .fork (.atom b) (f x)) :=
  ⟨.join (give 0 b) (pack 0),4,fun _x _env _r => (fits_give _ _ _ _).join (fits_pack _ _ _ _ _)⟩

/-- Synthesize a fixed tree independent of input. -/
def prepare : ℕ → Tree → Cmd
  | i, .atom b => give i b
  | i, .fork x y => .join (prepare i y) (.join (prepare i x) (pack i))

theorem fits_prepare (i) (x : Tree) (env : Env) (r : Deck) :
    Fits env (prepare i x) r (pile i x r) (5*x.count) := by
  induction x generalizing r with
  | atom => exact (fits_give _ r _ _).mono (by simp [Tree.count])
  | fork x y hx hy =>
    exact ((hy r).join ((hx _).join (fits_pack _ _ _ _ _))).mono (by simp [Tree.count]; omega)

theorem supply (x : Tree) (f : X → Tree) :
    Task (fun _ => 0) f (fun i => .fork x (f i)) := by
  refine ⟨.join (prepare 0 x) (pack 0), 5*x.count+3, fun i env r => ?_⟩
  simpa only [Nat.mul_one, Nat.zero_add, Nat.add_assoc] using
    (fits_prepare _ x env _).join (fits_pack _ _ _ _ _)

theorem const (x : Tree) (f : X → Tree) :
    Task (fun i => (f i).count) f (fun _ => x) := by
  refine ⟨.join (discard 0) (prepare 0 x),20+5*x.count,fun i env r =>
    ((fits_discard _ _ _ _).join (fits_prepare _ x _ _)).mono ?_⟩
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

end Task

section Time
variable {X Y Z : Type*} [Codec X] [Codec Y] [Codec Z]
variable {a : X → ℕ} {b : Y → ℕ} {f : X → Y} {g : Y → Z}

/-- Convenient linear-time procedures. Composition is closed because the result size
of the first call is itself at most linear. -/
def Easy (f : X → Y) := Computes size f

namespace Easy
protected theorem of_bound (h : Computes a f) (C : ℕ) (ha : ∀ x, a x ≤ C*size x) :
    Easy f :=
  h.bound (C+1) fun x => by have hh := ha x; rw [Nat.add_mul,Nat.mul_add]; omega

theorem length (h : Easy f) :
    ∃ C : ℕ, ∀ x, size (f x) ≤ C * size x := by
  obtain ⟨c,hc⟩ := h.sizeBound
  refine ⟨1+2*c, fun x => ?_⟩
  specialize hc x
  have e : size x ≥ 1 := size_pos x
  change size _ ≤ size _ + _ at hc
  have hh : c * (size x + 1) ≤ c * (size x + size x) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_add] at *
  omega

theorem compose (h : Easy f) (e : Easy g) : Easy (fun x => g (f x)) := by
  obtain ⟨c,hc⟩ := h.length
  apply Easy.of_bound (Computes.comp e h) (1+c)
  intro x
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_left (hc x) _

theorem identity : Easy (id (α := X)) := Computes.id

theorem exchange : Easy (Prod.swap (α := X) (β := Y)) :=
  (Task.exchange (fun (x : X × Y) => send x.1) (fun x => send x.2)).mono fun x => by
    change size _+size _ ≤ size x; simp

theorem left (h : Easy f) :
    Easy (fun x : X × Z => (f x.1,x.2)) :=
  (((Task.on h (Prod.fst : X × Z → X)).left (fun (x : X × Z) => send x.2))).mono fun x => by simp; omega

theorem right (h : Easy f) :
    Easy (fun x : Z × X => (x.1,f x.2)) :=
  (((Task.on h (Prod.snd : Z × X → X)).right (fun (x : Z × X) => send x.1))).mono fun x => by
    change size _+size _ ≤ size x; simp

theorem clone : Easy (fun x : X => (x,x)) :=
  Task.copy send

theorem fst : Easy (Prod.fst : X × Y → X) :=
  (Task.dropRight (fun (x : X × Y) => send x.1) (fun x => send x.2)).mono fun x => by
    change size _ + size _ ≤ size x; simp

theorem snd : Easy (Prod.snd : X × Y → Y) :=
  (Task.dropLeft (fun (x : X × Y) => send x.1) (fun x => send x.2)).mono fun x => by
    change size _ ≤ size x; simp; omega

/-- Combine algorithms ignoring variable reuse (linear penalty). -/
theorem pair (h : Easy f) {j : X → Z} (e : Easy j) :
    Easy (fun x : X => (f x,j x)) :=
  (Easy.clone.compose h.left).compose e.right

theorem const (y : Y) : Easy (fun _ : X => y) :=
  Task.const (send y) send

theorem fstCompose {j : Z → X × Y} (h : Easy j) : Easy (fun x => (j x).1) :=
  h.compose fst

theorem sndCompose {j : Z → X × Y} (h : Easy j) : Easy (fun x => (j x).2) :=
  h.compose snd

theorem ifst {f g : X → Y}
    (h : Easy f) (e : Easy g) :
    Easy (fun i : Bool × X => bif i.1 then g i.2 else f i.2) := by
  let r (i : Bool × X) := send (bif i.1 then g i.2 else f i.2)
  change Task size (fun i => .fork (.atom i.1) (send i.2)) r
  refine Task.control (f := fun i => send (i : Bool × X).2) _ ?_ ?_
  · refine Task.conform (p' := fun x => send (x.val : Bool × X).2) (q' := fun x => r x.val)
      ((h.on fun x : {i : Bool × X // i.1=false} => x.val.2).mono (b' := fun x => size x.val) ?_)
      (fun _ => rfl) (fun _ => rfl) (fun x => ?_)
    · intro x; simp; omega
    rcases x with ⟨i,hi⟩
    simp [r,hi]
  · refine Task.conform (p' := fun x => send (x.val : Bool × X).2) (q' := fun x => r x.val)
      ((e.on fun x : {i : Bool × X // i.1=true} => x.val.2).mono (b' := fun x => size x.val) ?_)
      (fun _ => rfl) (fun _ => rfl) (fun x => ?_)
    · intro x; simp; omega
    rcases x with ⟨i,hi⟩
    simp [r,hi]

/-- constructing lists is just pair and atom. -/
theorem cons : Easy (fun i : X × List X => i.1 :: i.2) :=
  Task.self (p := send)

theorem leftSum : Easy (Sum.inl : X → X ⊕ Y) :=
  (Task.tag false send).mono (by simp)

theorem rightSum : Easy (Sum.inr : Y → X ⊕ Y) :=
  (Task.tag true send).mono (by simp)

-- size lemmas for chain automation later.
end Easy
end Time
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Finite
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Constant internal state and finite tables. `parse` is for bounded-depth input and consumes
exactly that value; its continuation, a finite branch tree in the program, can then
operate on any still delimited data.
-/

namespace Code

def parse : ℕ → ℕ → (Tree → Cmd) → Cmd
  | 0, _, _ => .pass
  | n+1,i,c => splitRoot i (fun b => c (.atom b))
    <| parse n i (fun x => parse n i (fun y => c (.fork x y)))

theorem fits_parse (n) (x : Tree) (c : Tree → Cmd) (i : ℕ) (env r r' t)
    (h : Fits env (c x) r r' t) (e : x.count ≤ n) :
    Fits env (parse n i c) (pile i x r) r' (t+4*x.count) := by
  induction x generalizing n c r' r t with
  | atom b =>
    cases n with
    | zero => have h := Tree.count_pos (.atom b); omega
    | succ _ => simpa only [parse,Tree.count] using (fits_bit (c := fun b => c (.atom b)) h)
  | fork x y hx hy =>
    cases n with
    | zero => have h := Tree.count_pos (.fork x y); omega
    | succ n =>
      rw [Tree.count] at e
      have ha := hx n (fun x' => parse n i (fun y => c (.fork x' y))) (pile i y r) _
        (t+4*y.count) (hy n _ r r' t h (by omega)) (by omega)
      rw [Tree.count]
      exact (fits_pair ha).mono (by omega)

/-- `FiniteState` encodings, used for compiling case-based arbitrary continuations.
More general tape transformations use just Codec. -/
class FiniteState (X : Type*) [Codec X] : Prop where
  finite : Finite X := by infer_instance
  identify : Function.Injective (send (X := X))

attribute [instance] FiniteState.finite
instance instFiniteStateBool : FiniteState Bool where
  identify a b := Tree.atom.inj

instance instFiniteStateUnit : FiniteState Unit where
  identify a b _ := Subsingleton.elim a b

variable {X Y Z : Type*} [Codec X] [FiniteState X]

instance instFiniteStateProd [Codec Y] [FiniteState Y] : FiniteState (X × Y) where
  identify a b h := Prod.ext (FiniteState.identify ((Tree.fork.inj h).1))
    (FiniteState.identify ((Tree.fork.inj h).2))

-- use Nat.findGcd or Finite.exists_le_const
theorem uniform (f : X → ℕ) : ∃ n, ∀ x, f x ≤ n :=
  ((Set.finite_range f).bddAbove).imp fun _ hu x => hu (Set.mem_range_self x)

namespace Task

theorem finite_select {W : Type*} (v : W → X)
    {a : W → ℕ} {p q : W → Tree}
    (h : ∀ b : X, Task (fun i : {x : W // v x = b} => a i.val)
      (fun i => p i.val) (fun i => q i.val)) :
    Task a (fun x => .fork (send (v x)) (p x)) q := by
  classical
  choose c C hc using h
  obtain ⟨M,hM⟩ := uniform C
  obtain ⟨K,hK⟩ := uniform (fun x : X => (send x).count)
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨.pass,0,fun x => (IsEmpty.false (v x)).elim⟩
  | inr ne =>
    refine ⟨splitRoot 0 (fun _ => .pass) <|
      parse K 0 (fun w => c (Function.invFun send w)),
      M+4*K+4, fun x env r => ?_⟩
    have he : Function.invFun send (send (v x)) = v x :=
      Function.leftInverse_invFun FiniteState.identify _
    have hs := hc (v x) ⟨x,rfl⟩ env r
    refine (fits_pair (fits_parse _ _ _ _ _ _ _ _ (by rw [he]; exact hs) (hK _))).mono ?_
    simp only [Nat.add_mul, Nat.mul_add,Nat.mul_one]
    have hm : C (v x)*a x ≤ M*a x := Nat.mul_le_mul_right _ (hM _)
    have e₁ := hM (v x)
    have e₂ := hK (v x)
    beta_reduce at e₂
    omega -- specialize more
end Task

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Fold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code

section Sums
variable {X Y : Type*}

/-- No algebra typeclasses. -/
def costSum (t : X → ℕ) (l : List X) : ℕ := (l.map t).sum

@[simp]
theorem costSum_nil (t : X → ℕ) : costSum t [] = 0 := rfl
@[simp]
theorem costSum_cons (t : X → ℕ) (x l) : costSum t (x::l)=t x+costSum t l := rfl
@[simp]
theorem costSum_cat (t : X → ℕ) (l s : List X) :
    costSum t (l++s) = costSum t l+costSum t s := by simp [costSum]

theorem costSum_le_length_size [Codec X] (l : List X) :
    l.length+costSum size l + 1 = size l := by
  induction l with
  | nil => simp
  | cons x l ih => simp; omega

@[simp]
theorem size_append_right [Codec X] (l s : List X) :
    size (l++s) + 1 = size l + size s := by
  simp [← costSum_le_length_size]; omega

end Sums

namespace Task
variable {X Y : Type*}

/-- list extension of encoders (no Codec needed) -/
def forest (f : X → Tree) (s : List X) : Tree :=
  s.foldr (fun x z => .fork (f x) z) (.atom false)

@[simp]
theorem forest_cons (f : X → Tree) (x s) :
    forest f (x::s) = .fork (f x) (forest f s) := rfl
@[simp]
theorem forest_nil (f : X → Tree) : forest f [] = .atom false := rfl
@[simp]
theorem forest_send [Codec X] (s : List X) : forest send s = send s := by
  induction s <;> simp_all

@[simp]
theorem forest_map (f : Y → Tree) (g : X → Y) (s : List X) :
    forest f (s.map g) = forest (fun x => f (g x)) s := by induction s <;> simp_all

@[simp]
theorem forest_count (f : X → Tree) (s : List X) :
    (forest f s).count = s.length + costSum (fun x => (f x).count) s + 1 := by
  induction s with
  | nil => simp [Tree.count]
  | cons x s ih => simp [Tree.count, ih]; omega

/-- Physical implementation of fold-right, general seed argument included. -/
def rightBody (base cmd : Cmd) : Cmd :=
  splitRoot 0 (fun _ => base)
    ((move 0 1 2).join (.join (.again 0) ((move 1 0 2).join ((pack 0).join cmd))))

/-- Budget function; callback depends on the current suffix. Plus transport overhead
on each head, linear in its size. -/
def foldCost (a : X → List X → ℕ) : List X → ℕ
  | [] => 1
  | x::s => a x s + 1 + foldCost a s

theorem foldCost_pos (a : X → List X → ℕ) (s : List X) : foldCost a s ≥ 1 := by cases s <;> simp [foldCost]; omega

-- Extend to *indexed* ghost spec: same seed-linked index can govern all representation
-- and timing of elements (e.g., record width varies). No consistency assumptions encoded.
-- Also allow limited l in a downward-closed set for invariants.
theorem foldRight {p : Y → X → Tree} {f : List X → Y → Tree} {seed : Y → Tree}
    {b : Y → ℕ} {a : X → List X → Y → ℕ} {D : List X → Y → Prop}
    (hclosure : ∀ x l y, D (x::l) y → D l y)
    (h₀ : Task (fun x : {y // D [] y} => b x.val) (fun x => seed x.val)
      (fun x => f [] x.val))
    (h : Task (fun i : {s : X × List X × Y // D (s.1::s.2.1) s.2.2} => a i.val.1 i.val.2.1 i.val.2.2)
      (fun i => .fork (p i.val.2.2 i.val.1) (f i.val.2.1 i.val.2.2))
      (fun i => f (i.val.1::i.val.2.1) i.val.2.2)) :
    Task (fun i : {s : List X × Y // D s.1 s.2} =>
      b i.val.2+foldCost (fun x l => a x l i.val.2+(p i.val.2 x).count) i.val.1)
      (fun i => .fork (forest (p i.val.2) i.val.1) (seed i.val.2))
      (fun i => f i.val.1 i.val.2) := by
  obtain ⟨c,C,hc⟩ := h₀
  obtain ⟨d,E,hd⟩ := h
  let K := C+E+128
  let m := rightBody c d
  refine ⟨splitRoot 0 (fun _ => .pass) (.tie m),K+5,fun ⟨⟨s,y⟩,hs⟩ G r => ?_⟩
  let W := fun x l => a x l y+(p y x).count
  let env := m::G
  suffices hh : ∀ (l : List X) r, D l y →
      Fits env m (pile 0 (forest (p y) l) (pile 0 (seed y) r)) (pile 0 (f l y) r)
        (K*(b y+foldCost W l)) by
    change Fits _ _ (pile 0 (.fork _ _) _) _ ((K+5)*(b y+foldCost W s+1))
    apply (fits_pair (Fits.tie (hh _ _ hs))).mono
    have e := foldCost_pos W s
    -- simp arithmetic products
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega
  intro l r
  induction l generalizing r with
  | nil =>
    intro h
    have hu := hc ⟨y,h⟩ env r
    refine (fits_bit (c := fun _ => c) hu).mono ?_
    dsimp only [foldCost,K]
    simp only [Nat.add_mul]
    omega
  | cons x s ih =>
    intro hxs
    have ha := fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide)
      (p y x) env (pile 0 (forest (p y) s) (pile 0 (seed y) r))
    have hb := Fits.again0 (ih (pile 1 (p y x) r) (hclosure _ _ _ hxs))
    rw [pile_comm 1 _ _ 0 _ (by decide), pile_comm 1 _ _ 0 _ (by decide)] at ha
    have hh := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide)
      (p y x) env (pile 0 (f s y) r)
    rw [pile_comm 1 _ _ 0 _ (by decide)] at hh
    have he := hd ⟨(x,s,y),hxs⟩ env r
    refine (fits_pair (ha.join (hb.join (hh.join ((fits_pack _ _ _ _ _).join he))))).mono ?_
    simp only [foldCost,W,K,Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega

theorem foldCost_add (f : X → Tree) (b : X → ℕ) (s : List X) :
    foldCost (fun x _ => b x+(f x).count) s = costSum b s + (forest f s).count := by
  induction s with
  | nil => rfl
  | cons x l ih =>
    simp only [foldCost, costSum_cons, forest_cons, Tree.count, ih]
    omega

/-- Independent map calls on all elements; linear overhead in input tree. -/
theorem mapTask (Y : Type*) (p q : Y → X → Tree) {a : Y → X → ℕ}
    {B : Y → X → Prop}
    (h : Task (fun x : {x : Y × X // B x.1 x.2} => a x.val.1 x.val.2)
      (fun x => p x.val.1 x.val.2) (fun x => q x.val.1 x.val.2)) :
    Task (fun x : {x : Y × List X // ∀ i∈x.2, B x.1 i} =>
      costSum (a x.val.1) x.val.2 + (forest (p x.val.1) x.val.2).count)
      (fun x => forest (p x.val.1) x.val.2) (fun x => forest (q x.val.1) x.val.2) := by
  let nil : Y → Tree := fun _ => .atom false
  let D (l : List X) (y) := ∀ i∈l, B y i
  let f l y := forest (q y) l
  have hi := foldRight (p := p) (f := f) (seed := nil)
    (a := fun i _ y => a y i) (b := fun _ => 0) (D := D)
    (fun _ _ _ h i e => h i (List.mem_cons_of_mem _ e))
    (show Task (fun _ => _) (fun _ => _) (fun _ => _) from Task.self)
    -- instantation
    ((h.on (fun x : {s : X × List X × Y // D (s.1::s.2.1) s.2.2} =>
      ⟨(x.val.2.2,x.val.1), x.property _ List.mem_cons_self⟩)).left fun x => forest (q x.val.2.2) x.val.2.1)
  let J := {x : Y × List X // ∀ i∈x.2, B x.1 i}
  let sw : J → {x : List X × Y // D x.1 x.2} := fun i => ⟨i.val.swap,i.property⟩
  let u (x : J) := forest (p x.val.1) x.val.2
  have hseed := (Task.supply (.atom false) u).compose (Task.exchange (fun _ => .atom false) u)
  refine (hseed.compose (hi.on sw)).bound 3 ?_
  intro x
  dsimp only [sw,u,Prod.swap,nil]
  simp only [Tree.count, zero_add, foldCost_add]
  omega

end Task

theorem Computes.mapping {X Y : Type*} [Codec X] [Codec Y] {a : X → ℕ} {f : X → Y}
    (h : Computes a f) :
    Computes (fun x : List X => size x + costSum a x) (List.map f) := by
  have hu := Task.mapTask (X := X) Unit (fun _ => send) (fun _ x => send (f x)) (a := fun _ => a)
    (B := fun _ _ => True) (h.on fun i : {x : Unit × X // True} => i.val.2)
  refine (hu.on (fun l : List X => ⟨((),l), by simp⟩)).conform (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · dsimp only [size]
    rw [Task.forest_send,add_comm]
  · exact Task.forest_send _
  · change Task.forest _ x = send (List.map f x)
    rw [← Task.forest_map send f, Task.forest_send]

theorem Easy.mapping {X Y : Type*} [Codec X] [Codec Y] {f : X → Y}
    (h : Easy f) : Easy (List.map f) :=
  Easy.of_bound (Computes.mapping h) 2 fun x => by
    simp only [← costSum_le_length_size]
    omega

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_FoldLeft
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code.Task
variable {X Y Z W : Type*}

/-- Left-to-right fold; for the outer wrapper start with a pair (forest, seed), expose
and move the forest once to stack 1. Then consume from 1, folding into top of stack 0
(seed). -/
def sweepBody (cmd : Cmd) : Cmd :=
  splitRoot 1 (fun _ => .pass)
    ((move 1 0 2).join ((pack 0).join (cmd.join (.again 0))))

theorem sweep {p : Y → X → Tree} {w : List X → Y → Tree}
    {a : X → List X → Y → ℕ} {D : List X → Y → Prop}
    (hclosure : ∀ x l y, D (x::l) y → D l y)
    (h : Task (fun i : {s : X × List X × Y // D (s.1::s.2.1) s.2.2} => a i.val.1 i.val.2.1 i.val.2.2)
      (fun i => .fork (p i.val.2.2 i.val.1) (w (i.val.1::i.val.2.1) i.val.2.2))
      (fun i => w i.val.2.1 i.val.2.2)) :
    Task (fun i : {s : List X × Y // D s.1 s.2} =>
      foldCost (fun x l => a x l i.val.2+(p i.val.2 x).count) i.val.1)
      (fun i => .fork (forest (p i.val.2) i.val.1) (w i.val.1 i.val.2))
      (fun i => w [] i.val.2) := by
  obtain ⟨c,C,h⟩ := h
  let m := sweepBody c
  refine ⟨splitRoot 0 (fun _ => .pass) ((move 0 1 2).join (.tie m)),100+C,fun ⟨⟨s,y⟩,hs⟩ E r => ?_⟩
  let g := fun x l => a x l y+(p y x).count
  let Γ := m::E
  have hm : ∀ l, D l y →
    Fits Γ m (pile 1 (forest (p y) l) (pile 0 (w l y) r)) (pile 0 (w [] y) r)
      ((58+C)*foldCost g l) := by
    intro l e
    induction l with
    | nil => exact (fits_bit (b := false) (c := fun _ => Prog.pass) (Fits.pass _)).mono (by simp [foldCost]; omega)
    | cons x l ih =>
      have h₁ := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide)
        (p y x) Γ (pile 1 (forest (p y) l) (pile 0 (w (x::l) y) r))
      rw [pile_comm 1 (forest (p y) l) r 0 _ (by decide)] at h₁
      have h₂ := h ⟨(x,l,y),e⟩ Γ (pile 1 (forest (p y) l) r)
      have h₃ := Fits.again0 (ih (hclosure _ _ _ e))
      rw [pile_comm 1 _ r 0 _ (by decide)] at h₃
      -- h₁ input also changed to stack0 outer below x at stack1; reorder back
      have ht := h₁.join ((fits_pack _ _ _ _ _).join (h₂.join h₃))
      rw [← pile_comm 1 _ r 0 (w (x::l) y) (by decide)] at ht
      refine (fits_pair ht).mono ?_
      dsimp only [foldCost,g]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
      omega
  change Fits _ _ (pile 0 (.fork _ _) _) _ ((100+C)*(foldCost g s+1))
  refine (fits_pair ((fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide) _ E _).join
    ((hm s hs).tie))).mono ?_
  suffices hh : (forest (p y) s).count ≤ foldCost g s by
    rw [Nat.add_mul 100, Nat.add_mul 58]
    have h : C * foldCost g s ≤ C*(foldCost g s+1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hz : ∀ l : List X, (forest (p y) l).count ≤ foldCost g l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [forest_cons,Tree.count,foldCost,g]
      dsimp only [g] at ih
      omega
  exact hz s

-- Corollary with arbitrary folds. Charge moving each input just once.
theorem foldLeft (p : Y → X → Tree) (u : Y → Z → Tree)
    (next : Y → Z → X → Z) (a : Y → X → ℕ) {D : Y → X → Prop}
    (h : Task (fun i : {s : X × Z × Y // D s.2.2 s.1} => a i.val.2.2 i.val.1)
      (fun i => .fork (p i.val.2.2 i.val.1) (u i.val.2.2 i.val.2.1))
      (fun i => u i.val.2.2 (next i.val.2.2 i.val.2.1 i.val.1))) :
    Task (fun x : {s : List X × Z × Y // ∀ v∈s.1, D s.2.2 v} =>
      costSum (a x.val.2.2) x.val.1+(forest (p x.val.2.2) x.val.1).count)
      (fun i => .fork (forest (p i.val.2.2) i.val.1)
        (u i.val.2.2 i.val.2.1))
      (fun i => u i.val.2.2 (i.val.1.foldl (next i.val.2.2) i.val.2.1)) := by
  -- ghost Y' contains original list and seed.
  let Y' := {s : List X × Z × Y // ∀ v∈s.1, D s.2.2 v}
  let z (s : List X) (i : Y') :=
    (i.val.1.take (i.val.1.length - s.length)).foldl (next i.val.2.2) i.val.2.1
  let w (s) (i : Y') := u i.val.2.2 (z s i)
  let f (i : Y') := p i.val.2.2
  let D' (s) (i : Y') := s <:+ i.val.1
  have hm := sweep (p := f) (w := w) (a := fun x _ y => a y.val.2.2 x) (D := D')
    (fun x l y ⟨q,hq⟩ => ⟨q++[x], by simpa using hq⟩)
    (show Task _ _ _ from ?_)
  refine (hm.on (fun i : Y' => ⟨(i.val.1,i), List.suffix_rfl⟩)).conform
    (fun i => Task.foldCost_add (f i) (a i.val.2.2) _)
    (fun i => by simp [w,z,f]) (fun i => by simp [w,z])
  -- prove the step
  let iso : {s : X × List X × Y' // D' (s.1::s.2.1) s.2.2} → {s : X × Z × Y // D s.2.2 s.1} :=
    fun i => ⟨(i.val.1,z (i.val.1::i.val.2.1) i.val.2.2,i.val.2.2.val.2.2),
      i.val.2.2.property _ (i.property.subset List.mem_cons_self)⟩
  refine (h.on iso).conform (by simp [iso]) (by simp [w,iso,f]) ?_
  intro ⟨⟨x,l,i⟩,hee⟩
  change u _ (next _ (z (x::l) i) x) = u _ (z l i)
  congr 1
  obtain ⟨head,hq⟩ := hee
  dsimp at hq
  simp only [z, ← hq, List.length_append, List.length_cons, Nat.add_sub_cancel]
  rw [show head.length+(l.length+1)-l.length=head.length+1 by omega]
  have hh : (head ++ x::l).take (head.length+1) = head ++ [x] := by
    rw [List.take_append]
    simp
  simp [iso, hh, List.foldl_append]

end Code.Task

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_List
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code

namespace Task
variable {X : Type*}

theorem append_at (p : X → Tree) :
    Task (fun x : List X × List X => (forest p x.1).count)
      (fun x => .fork (forest p x.1) (forest p x.2))
      (fun x => forest p (x.1++x.2)) := by
  let f (x i : List X) := forest p (x++i)
  have h := Task.foldRight (p := fun _ => p) (f := f)
    (b := fun _ => 0) (a := fun _ _ _ => 0)
    (seed := forest p) (D := fun _ _ => True)
    (fun _ _ _ _ => trivial)
    (show Task _ _ _ from Task.self)
    (show Task _ _ _ from Task.self)
  exact ((h.on fun x => ⟨x,trivial⟩).mono fun x => by
    dsimp only
    have e := Task.foldCost_add p (fun _ => 0) x.1
    rw [e]
    have z (s : List X) : costSum (fun (_ : X) => 0) s=0 := by induction s <;> simp_all
    simp [z])

theorem reversal (p : X → Tree) :
    Task (fun x : List X => (forest p x).count) (forest p)
      (fun x => forest p x.reverse) := by
  have h := foldLeft (Y := Unit) (fun _ => p) (fun _ => forest p)
    (fun _ s x => x::s) (fun _ _ => 0) (D := fun _ _ => True)
    (show Task _ _ _ from Task.self)
  have hs := h.on fun x : List X => ⟨(x,[],()),by simp⟩
  have he := (Task.supply (.atom false) (forest p)).compose (Task.exchange (fun _ => .atom false) (forest p))
  have hf : ∀ (x z : List X), x.foldl (fun l a => a::l) z = x.reverse ++ z := by
    intro x; induction x with
    | nil => simp
    | cons x l ih => intro z; simp [ih]
  have z (s : List X) : costSum (fun (_ : X) => 0) s=0 := by induction s <;> simp_all
  simp only [hf, List.append_nil, z, zero_add] at hs -- reduce function apps first
  refine (he.compose hs).bound 2 fun x => ?_
  simp only [Tree.count,zero_add]
  omega

theorem flatten (p : X → Tree) :
    Task (fun l : List (List X) => (forest (forest p) l).count)
      (forest (forest p))
      (fun l => forest p l.flatten) := by
  let f (l : List (List X)) (_ : Unit) := forest p l.flatten
  let pt := fun (_ : Unit) => forest p
  have h := foldRight (p := pt) (f := f) (b := fun _ => 0)
    (a := fun l _ _ => (forest p l).count) (seed := fun _ => .atom false) (D := fun _ _ => True)
    (fun _ _ _ _ => trivial)
    (show Task _ _ _ from Task.self)
    -- appending two forests
    ((append_at p).on (fun x : {s : List X × List (List X) × Unit // True} => (x.val.1,x.val.2.1.flatten)))
  have he := (Task.supply (.atom false) (forest (forest p))).compose (Task.exchange (fun _ => .atom false) (forest (forest p)))
  refine (he.compose (h.on (fun x => ⟨(x,()),trivial⟩))).bound 4 ?_
  intro l
  dsimp only [Tree.count,pt]
  rw [foldCost_add]
  simp only [forest_count]
  omega

end Task

section Easy
variable {X Y : Type*} [Codec X] [Codec Y]
open _root_.OAI.Computability.IntegerMultiplication.Code.Task

protected theorem Easy.reverse : Easy (fun x : List X => x.reverse) := by
  refine (reversal (send (X := X))).conform (by simp [size]) (by simp) (by simp)

-- also for sublinear in pair size:
protected theorem Computes.append :
    Computes (fun x : List X × List X => size x.1) (fun x => x.1 ++ x.2) := by
  refine (append_at (send (X := X))).conform (by simp [size]) (by simp) (by simp)

protected theorem Easy.append :
    Easy (fun x : List X × List X => x.1 ++ x.2) :=
  Computes.append.mono fun x => by simp; omega

protected theorem Easy.flatten :
    Easy (fun x : List (List X) => x.flatten) := by
  have h := Task.flatten (send (X := X))
  -- forest nesting
  have e : Task.forest (X := X) send = send := funext Task.forest_send
  rw [e] at h
  refine h.conform (by simp [size]) (by simp) (by simp)

protected theorem Easy.listCase {f : X × List X → Y} (d : Y) (h : Easy f) :
    Easy (List.casesOn (motive := fun _ : List X => Y) · d (fun a b => f (a,b))) := by
  obtain ⟨c,C,hc⟩ := h
  refine ⟨splitRoot 0 (fun _ => Task.prepare 0 (send d)) (.join (pack 0) c),C+5*(send d).count+7,fun x env r => ?_⟩
  cases x with
  | nil =>
    refine (fits_bit (b := false) (c := fun _ => Task.prepare 0 (send d)) (fits_prepare _ _ _ _)).mono ?_
    simp only [size_nil,Nat.add_mul]
    omega
  | cons a l =>
    have hh := hc (a,l) env r
    refine (fits_pair ((fits_pack _ _ _ _ _).join hh)).mono ?_
    simp only [Nat.add_mul,size_cons,size_prod]
    omega

end Easy
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Auto
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
attribute [fun_prop] Easy
attribute [fun_prop] Easy.compose Easy.const Easy.pair Easy.fstCompose Easy.sndCompose Easy.cons
  Easy.leftSum Easy.rightSum

variable {X Y Z : Type*} [Codec X] [Codec Y] [Codec Z]
@[fun_prop] theorem easy_id : Easy (fun x : X => x) := Easy.identity

@[fun_prop] theorem easy_reverse {g : X → List Y} (h : Easy g) :
    Easy (fun x => (g x).reverse) := h.compose Easy.reverse

@[fun_prop] theorem easy_append {f g : X → List Y} (h : Easy f) (e : Easy g) :
    Easy (fun x => f x ++ g x) := (h.pair e).compose Easy.append

@[fun_prop] theorem easy_flatten {f : X → List (List Y)} (h : Easy f) :
    Easy (fun x => (f x).flatten) := h.compose Easy.flatten

@[fun_prop] theorem easy_map {f : X → List Y} {g : Y → Z} (h : Easy f) (e : Easy g) :
    Easy (fun x => (f x).map g) := h.compose e.mapping

theorem Easy.some : Easy (fun x : X => some x) :=
  (Task.tag true send).mono (by simp)

@[fun_prop] theorem easy_some {f : X → Y} (h : Easy f) :
    Easy (fun x => some (f x)) := h.compose Easy.some

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Zip
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code.Task
variable {X : Type*}

def zipBody : Cmd :=
  splitRoot 1 (fun _ => splitRoot 0 (give 0) .pass) <|
    splitRoot 0 (fun _ => .pass) <|
      .join (move 1 0 2) <| .join (pack 0) <|
        .join (move 0 3 2) <| .join (.again 0) <|
          .join (move 3 0 2) (pack 0)

/-- Align two streams with possibly different shapes of records, but the same count.
Cost is just linear in sum of their volumes. -/
theorem zipTrees (f g : X → Tree) :
    Task (fun l : List X => (forest f l).count+(forest g l).count)
      (fun i => .fork (forest f i) (forest g i))
      (fun i => forest (fun x => .fork (f x) (g x)) i) := by
  let j := fun x => Tree.fork (f x) (g x)
  let b := zipBody
  let H := fun l => 150*((forest f l).count+(forest g l).count)
  refine ⟨splitRoot 0 (fun _ => .pass) ((move 0 1 2).join (.tie b)),200,fun l E r => ?_⟩
  suffices hc : Fits (b::E) b (pile 1 (forest f l) (pile 0 (forest g l) r))
      (pile 0 (forest j l) r) (H l) by
    beta_reduce
    refine (fits_pair ((fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide)
      (forest f l) E _).join hc.tie)).mono ?_
    simp only [H]
    omega
  induction l generalizing r with
  | nil => exact (fits_bit (b:=false) (fits_bit (b:=false) (fits_give false r _ _))).mono (by simp [H])
  | cons x l ih =>
    let env := b::E
    let z := pile 1 (forest f l) (pile 0 (forest g l) r)
    have h₁ := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) (f x) env
      (pile 0 (g x) z)
    have h₂ := fits_pack (f x) (g x) z 0 env
    have h₃ := fits_move (i:=0) (j:=3) (u:=2) (by decide) (by decide) (j x) env z
    have hi := ih (pile 3 (j x) r)
    rw [pile_comm 0 _ r 3 _ (by decide), pile_comm 1 _ _ 3 _ (by decide),
        pile_comm 0 (forest j l) _ _ _ (by decide)] at hi
    have h₄ := fits_move (i:=3) (j:=0) (u:=2) (by decide) (by decide) (j x) env (pile 0 (forest j l) r)
    have he := h₁.join (h₂.join (h₃.join ((Fits.again0 hi).join (h₄.join (fits_pack _ _ _ _ _)))))
    -- peel second list on 0
    dsimp only [z] at he
    rw [pile_comm 1 (f x) _ 0 (g x) (by decide),
        pile_comm 1 _ r 0 (forest g l) (by decide),
        pile_comm 1 _ _ 0 (forest g l) (by decide)] at he
    have he' := fits_pair (c := fun _ => .pass) he
    rw [pile_comm 0 (.fork ..) _ 1 _ (by decide),
        pile_comm 0 (.fork ..) r 1 _ (by decide)] at he'
    refine (fits_pair he').mono ?_
    simp only [H, Tree.count, j, forest_cons]
    omega

end Code.Task

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Slice
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
variable {X Y Z : Type*}

/-- View any list as a unary ruler (ignore item values). -/
abbrev Tally := List Unit
def tally (n : ℕ) : Tally := List.replicate n ()

@[simp] theorem tally_length (n) : (tally n).length=n := by simp [tally]
@[simp] theorem tally_succ (n) : tally (n+1)=()::tally n := by simp [tally,List.replicate_succ]
theorem size_tally (l : Tally) : size l = 2*l.length+1 := by
  induction l with
  | nil => rfl
  | cons h l ih => simp [show size h=1 from rfl,ih]; omega

def ruler (x : List X) : Tally := List.map (fun _ => ()) x
@[simp] theorem ruler_length (x : List X) : (ruler x).length=x.length := by simp [ruler]

variable [Codec X]

@[fun_prop] theorem Easy.ruler {g : Z→List X} [Codec Z] (h : Easy g) :
    Easy (fun x => ruler (g x)) := by unfold IntegerMultiplication.Code.ruler; fun_prop

def cutBody : Cmd :=
  -- ruler on 1, list on 0, outputs prefix :suffix (NO pair tag yet) on 0.
  splitRoot 1
    (fun _ => give 0 false)
    (splitRoot 1 (fun _ =>
      splitRoot 0
        (fun _ => .join (discard 1)
          (.join (give 0 false) (give 0 false)))
        (.join (move 0 3 2)
          (.join (.again 0) (.join (move 3 0 2) (pack 0)))))
      .pass)

def cutLists (i : Tally × List X) : List X × List X :=
  (i.2.take i.1.length, i.2.drop i.1.length)

/-- Split off a prefix in linear time in requested plus consumed size. There is no
charge for processing any elements or visiting the data beyond that prefix. -/
theorem Computes.cut :
    Computes (fun i : Tally × List X => size i.1+size (cutLists i).1) cutLists := by
  let b := cutBody
  refine ⟨splitRoot 0 (fun _ => .pass)
    ((move 0 1 2).join ((Prog.tie b).join (pack 0))), 160,fun i env r => ?_⟩
  rcases i with ⟨c,l⟩
  suffices he : ∀ (c : Tally) (l : List X) r, Fits (b::env) b
      (pile 1 (send c) (pile 0 (send l) r))
      (pile 0 (send (cutLists (c,l)).1) (pile 0 (send (cutLists (c,l)).2) r))
      (110*(size c+size (cutLists (c,l)).1)) by
    refine (fits_pair ((fits_move (i:=0) (u:=2) (j:=1) (by decide) (by decide)
      _ env _).join ((he c l r).tie.join (fits_pack _ _ _ _ _)))).mono ?_
    change 42*size c+_+_+_ ≤ 160*(size c+size (cutLists (c,l)).1+1)
    omega
  intro c' l' r'
  let G := b::env
  induction c' generalizing l' r' with
  | nil =>
    simp only [cutLists,List.length_nil,List.take_zero,List.drop_zero]
    exact (fits_bit (c:=fun _ => give 0 false) (b:=false) (fits_give false _ _ _)).mono (by simp)
  | cons x c ih =>
    cases l' with
    | nil =>
      simp only [cutLists,List.length_cons,List.take_nil,List.drop_nil]
      have h₁ := (fits_discard 1 (send c) G r').join ((fits_give false r' 0 G).join (fits_give false _ 0 G))
      have h := fits_bit (i:=0) (b:=false) (c:= fun _ => _) (d := Prog.join (move 0 3 2) (.join (.again 0) (.join (move 3 0 2) (pack 0)))) h₁ -- unresolved inner
      -- reorder nil for second arm of splitroot on stack1 (its input ruler tail above nil).
      rw [pile_comm 0 _ r' 1 _ (by decide)] at h
      refine (fits_pair (fits_bit (b:=false) (c:= fun _ => _) (d:=Prog.pass) h)).mono ?_
      change 17*size c+_+_+_+_+_ ≤ _
      simp only [size_cons]
      omega
    | cons a l =>
      simp only [cutLists,List.length_cons,List.take_succ_cons,List.drop_succ_cons]
      have h₁ := fits_move (i:=0) (j:=3) (u:=2) (by decide) (by decide) (send a) G
        (pile 1 (send c) (pile 0 (send l) r'))
      rw [pile_comm 3 _ _ 1 _ (by decide), pile_comm 3 (send a) r' 0 _ (by decide)] at h₁ -- stack0 crossing for input?
      have hi := ih l (pile 3 (send a) r')
      have h₂ := fits_move (i:=3) (j:=0) (u:=2) (by decide) (by decide) (send a) G
        (pile 0 (send (cutLists (c,l)).1) (pile 0 (send (cutLists (c,l)).2) r'))
      rw [pile_comm 3 _ _ 0 _ (by decide), pile_comm 3 _ _ 0 _ (by decide)] at h₂
      have hh := h₁.join ((Fits.again0 hi).join (h₂.join (fits_pack (send a) _ _ 0 _)))
      rw [pile_comm 1 (send c) r' 0 (send l) (by decide)] at hh
      have hx := fits_pair (c:= fun _ => (Prog.join (discard 1) (.join (give 0 false) (give 0 false)))) hh
      rw [pile_comm 0 (.fork ..) _ 1 _ (by decide)] at hx
      refine (fits_pair (fits_bit (b:=false) (c:= fun _ => _) (d:=Prog.pass) hx)).mono ?_
      simp only [size_cons,cutLists]
      change 42*size a+ (_ +1+ (42*size a+1+2)+2)+2+4+4+4≤ _
      omega

@[fun_prop] theorem easy_cut [Codec Z] {g : Z → Tally × List X} (h : Easy g) :
    Easy (fun x => cutLists (g x)) := by
  apply h.compose
  apply Easy.of_bound (Computes.cut (X:=X)) 1
  intro i
  rcases i with ⟨k,l⟩
  have he : size (l.take k.length) ≤ size l := by
    have e := size_append_right (l.take k.length) (l.drop k.length)
    rw [List.take_append_drop] at e
    have h := size_pos (l.drop k.length)
    omega
  simp only [size_prod,cutLists]
  omega

/-- pad both lists to a common length, then zip them. c and d are fixed, not supplied.
This traverses inputs and does not require or promise matched original lengths. -/
def zipSafe (c : X) (d : Y) (p : List X × List Y) : List (X × Y) :=
  (p.1 ++ List.replicate p.2.length c).zip (p.2 ++ List.replicate p.1.length d)

def fill (x : X) : Tally → List X := List.map fun _ => x

@[fun_prop]
theorem easy_fill [Codec Z] (c : X) {g : Z → Tally} (h : Easy g) :
    Easy (fun i => fill c (g i)) := by unfold fill; fun_prop

omit [Codec X] in
theorem fill_eq (c : X) (s : Tally) : fill c s=List.replicate s.length c := by
  induction s <;> simp_all [fill,List.replicate_succ]

-- as intermediate, restrictive case where lengths match.
variable [Codec Y]
theorem zip_spec :
    Task (fun x : {i : List X × List Y // i.1.length=i.2.length} => size x.val)
      (fun i => send i.val)
      (fun i => send (i.val.1.zip i.val.2)) := by
  let V := {i : List X × List Y // i.1.length=i.2.length}
  have hw := (Task.zipTrees (fun i : X × Y => send i.1) (fun i => send i.2)).on (fun x : V => x.val.1.zip x.val.2)
  have he (x : V) :
      Task.forest (fun i : X × Y => send i.1) (x.val.1.zip x.val.2) = send x.val.1 ∧
      Task.forest (fun i : X × Y => send i.2) (x.val.1.zip x.val.2) = send x.val.2 := by
    rcases x with ⟨⟨l,s⟩,h⟩
    dsimp at *
    rw [← Task.forest_map send Prod.fst, ← Task.forest_map send Prod.snd]
    have hu : l.length=s.length := h
    simp [List.map_fst_zip,List.map_snd_zip,hu]
  refine (Task.conform (b':=fun x => size x.val.1 + size x.val.2) hw (fun x => ?_) (fun x => ?_) (fun x => ?_)).mono (fun x => by simp)
  · simp only [(he x).1,(he x).2,size]
  · simp only [(he x).1,(he x).2,send_prod]
  · have h : send (X:=X × Y)=(fun i => Tree.fork (send i.1) (send i.2)) := rfl
    rw [← h,Task.forest_send]

theorem Easy.zipSafe (c : X) (d : Y) : Easy (zipSafe c d) := by
  let p (i : List X × List Y) := (i.1++List.replicate i.2.length c, i.2++List.replicate i.1.length d)
  have h : Easy p := by
    have e : p=(fun i : List X × List Y => (i.1++fill c (IntegerMultiplication.Code.ruler i.2),i.2++fill d (IntegerMultiplication.Code.ruler i.1))) :=
      funext (by intro i; simp [p,fill_eq])
    rw [e]
    fun_prop
  obtain ⟨C,hc⟩ := h.length
  refine Easy.of_bound (Task.compose (p:=send) h (zip_spec.on (fun i => ⟨p i,by simp [p,add_comm]⟩))) (C+1) ?_
  intro i
  dsimp only
  specialize hc i
  rw [Nat.add_mul,Nat.one_mul]
  omega

@[fun_prop]
theorem easy_zipSafe (c : X) (d : Y) [Codec Z] {g : Z → List X × List Y} (h : Easy g) :
    Easy (fun x => zipSafe c d (g x)) := h.compose (Easy.zipSafe _ _)

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Bits_Word
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Big naturals as little-endian lists of bits with possible leading zeroes at the *end*. -/

namespace Bits

open Code
abbrev Word := List Bool

def digit : Bool → ℕ
  | false => 0
  | true => 1

@[simp] theorem d0 : digit false=0 := rfl
@[simp] theorem d1 : digit true=1 := rfl
@[simp] theorem digit_le (b) : digit b≤1 := by cases b <;> decide

def value : Word → ℕ
  | [] => 0
  | b::l => digit b+2*value l

@[simp] theorem value_nil : value []=0 := rfl
@[simp] theorem value_cons (b l) : value (b::l)=digit b+2*value l := rfl

theorem carry_mod (b : Bool) (x : ℕ) : (digit b+2*x)%2=digit b := by
  have := digit_le b; omega

@[simp] theorem value_odd (b l) : value (b::l)%2=digit b := carry_mod _ _

@[simp] theorem value_half (b l) : value (b::l)/2=value l := by
  have := digit_le b; simp; omega

theorem value_lt (l : Word) : value l< 2^l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    rw [List.length_cons,value_cons,pow_succ]
    have := digit_le b
    omega

theorem value_append (l s : Word) :
    value (l++s)=value l+2^l.length*value s := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.cons_append,value_cons,ih,List.length_cons,pow_succ,Nat.mul_add]
    -- omega for products assoc via simp mul.left_comm
    rw [Nat.mul_comm (2^l.length) 2,Nat.mul_assoc]
    omega

@[simp] theorem zeroes (n) : value (List.replicate n false) = 0 := by
  induction n <;> simp_all [List.replicate_succ]

def resize (i : Tally × Word) : Word :=
  cutLists (i.1, i.2 ++ fill false i.1) |>.1

@[fun_prop] theorem easy_resize {X : Type*} [Codec X] {f : X → Tally × Word} (h : Easy f) :
    Easy (fun x => resize (f x)) := by
  apply (easy_cut (X := Bool) (g := fun x => ((f x).1,(f x).2 ++ fill false (f x).1)) ?_).compose Easy.fst
  fun_prop

def sized (n : ℕ) (l : Word) : Word := resize (tally n,l)

@[simp] theorem sized_length (n l) : (sized n l).length=n := by
  simp [sized,resize,cutLists,fill,tally_length]

theorem sized_eq (n l) : sized n l = (l ++ List.replicate n false).take n := by
  simp [sized,resize,cutLists,tally,fill]

theorem sized_low (n l) :
    value (sized n l) = value l % 2^n := by
  rw [sized_eq]
  let p := l ++ List.replicate n false
  change value (p.take n)=_
  have hl : (p.take n).length=n := by rw [← sized_eq, sized_length]
  have hv := value_append (p.take n) (p.drop n)
  rw [List.take_append_drop,show value p=value l by simp [p,value_append],hl] at hv
  rw [hv,Nat.add_mul_mod_self_left]
  have he := value_lt (p.take n)
  rw [hl] at he
  exact (Nat.mod_eq_of_lt he).symm

theorem word_inject (l s : Word) (h : l.length=s.length) (e : value l=value s) : l=s := by
  induction l generalizing s with
  | nil => cases s <;> simp_all
  | cons x l ih =>
    cases s with
    | nil => simp at h
    | cons b s =>
      have hb : x=b := by
        have h := congrArg (·%2) e
        simp only [value_odd] at h
        cases x <;> cases b <;> simp_all
      subst x
      have ht := congrArg (·/2) e
      simp only [value_half] at ht
      apply congrArg (_ :: ·)
      apply ih _ _ ht
      simpa using h

theorem size_word (l : Word) : Code.size l=2*l.length+1 := by
  induction l <;> simp_all; omega

/-- Canonical spelling n to exactly m bits. -/
def phrase (m n : ℕ) : Word :=
  match m with
  | 0 => []
  | k+1 => (if n%2=0 then false else true)::phrase k (n/2)

theorem phrase_length (m n) : (phrase m n).length=m := by
  induction m generalizing n <;> simp_all [phrase]

theorem digit_phrase (n : ℕ) : digit (if n%2=0 then false else true) = n%2 := by
  split
  · simp_all
  · next h => simp; omega

theorem value_phrase {m n} (h : n<2^m) : value (phrase m n)=n := by
  induction m generalizing n with
  | zero => simp at h; simp [phrase,h]
  | succ m ih =>
    rw [phrase,value_cons,digit_phrase,ih]
    · omega
    rw [pow_succ] at h
    omega

/-- more general canonical form can use the % version by supplying the reduced n. -/
def short (m n : ℕ) : Word := phrase m (n % 2^m)

@[simp] theorem value_short (m n : ℕ) : value (short m n)=n%2^m :=
  value_phrase (Nat.mod_lt _ (Nat.pow_pos (by decide)))

@[simp] theorem short_length (m n : ℕ) : (short m n).length=m := phrase_length _ _

end Bits

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Automata
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
variable {X Y Z S U : Type*} [Codec X] [Codec Y] [Codec Z] [Codec S]
variable [FiniteState X] [FiniteState S]

/-- Peel two tags x then y of arbitrary finite state types; do not pay for suffix. -/
theorem peel_two (x : U → X) (s : U → S) (p q : U → Tree)
    (h : ∀ b a, Task (fun _ => 1)
        (fun i : {i : {i : U // x i = b} // s i.val = a} => p i.val.val)
        (fun i => q i.val.val)) :
    Task (fun _ => 1) (fun i => .fork (send (x i)) (.fork (send (s i)) (p i))) q :=
  Task.finite_select x fun b => Task.finite_select (fun i : {i : U // x i=b} => s i.val) (h b)

-- constant output fragment based on finite input, preserving growing suffix at unit cost
-- analogous to a Mealy transducer transition.
omit [Codec Y] in
theorem prepend_const (x : List Y) {pY : Y → Tree} (p : U → Tree) :
    -- `p` already the forest-encoded tail of a list (grammar same, even differing leaf codec)
    Task (fun _ => 0) p (fun i => x.foldr (fun y z => Tree.fork (pY y) z) (p i)) := by
  induction x with
  | nil => exact Task.self
  | cons x l ih =>
    exact (ih.compose (Task.supply (pY x) _)).conform (by simp) (by simp) (by simp)

def trans (step : X → S → S × List Y) (s : S × List Y) (x : X) : S × List Y :=
  let j := step x s.1
  (j.1,j.2.reverse ++ s.2)

/-- Any such transition prepending a fixed emission (here reversed, e.g. to push it on
a stack) has constant charge, because it only reads a fixed-size input and state. -/
theorem transition (step : X → S → S × List Y) :
    Computes (fun _ => 1) (fun i : X × S × List Y => trans step i.2 i.1) := by
  apply peel_two (Prod.fst : X × S × List Y → X) (fun i => i.2.1) (fun i => send i.2.2) _
  intro b a
  let T := {i : {i : X × S × List Y // i.1=b} // i.val.2.1=a}
  have ee := prepend_const (pY := send) (step b a).2.reverse (fun i : T => send i.val.val.2.2)
  refine ((ee.compose (Task.supply (send (step b a).1) _)).mono (b' := fun _ => 1) (by simp)).conform (by simp) (by simp) (fun i => ?_)
  rcases i with ⟨⟨⟨j,z,l⟩,hj⟩,hz⟩
  dsimp at hj hz
  subst j z
  simp only [send_prod,trans]
  congr 1
  induction (step b a).2.reverse with
  | nil => rfl
  | cons y y' ih => simp [ih]

/-- Run a single finite-state transducer from left to right over a list of symbols,
producing arbitrary bounded emission words and the final state. Also returns the
output in forward order. -/
def machine (step : X → S → S × List Y) (input : List X × S) : List Y × S :=
  let r := input.1.foldl (trans step) (input.2,[])
  (r.2.reverse,r.1)

@[fun_prop]
theorem Easy.machine {step : X → S → S × List Y} {g : Z → List X × S} (h : Easy g) :
    Easy (fun i => machine step (g i)) := by
  open Classical in
  apply h.compose
  let R := fun i : List X × S × List Y => i.1.foldl (trans step) i.2
  have e : Easy R := by
    have hu := Task.foldLeft (X:=X) (Z:= S × List Y) (Y:=Unit)
      (fun _ => send) (fun _ => send) (fun _ => trans step) (fun _ _ => 1)
      (D := fun _ _ => True)
      ((transition step).on (fun i : {u : X × (S × List Y) × Unit // True} => (i.val.1,i.val.2.1)))
    refine Easy.of_bound (f := R) (a := fun i : List X × S × List Y => i.1.length+size i.1)
      -- actual arg label a
      ?_ 2 ?_
    · refine (hu.on (fun i => ⟨(i.1,i.2,()),by simp⟩)).conform ?_ ?_ (by simp [R])
      · intro x
        have hh (l : List X) : costSum (fun _ => 1) l = l.length := by induction l <;> simp_all [Nat.add_comm]
        dsimp only
        rw [Task.forest_send, size, hh]
      · intro; simp
    intro i
    simp only [size_prod]
    have := costSum_le_length_size i.1
    omega
  have v : Easy (fun i : List X × S => (i.1,i.2,([] : List Y))) := by fun_prop
  exact (v.compose e).compose (show Easy (fun i : S × List Y => (i.2.reverse,i.1)) from by fun_prop)

omit [Codec X] [Codec Y] [Codec S] [FiniteState X] [FiniteState S] in
/-- Useful extensional description. -/
theorem machine_nil (step : X → S → S × List Y) (s : S) :
    machine step ([],s)=([],s) := rfl

omit [Codec X] [Codec Y] [Codec S] [FiniteState X] [FiniteState S] in
theorem machine_acc (step : X → S → S × List Y) (l : List X) (s : S) (initial : List Y) :
    let (a,b) := machine step (l,s)
    l.foldl (trans step) (s,initial) = (b,a.reverse ++ initial) := by
  change l.foldl _ _ = ((machine step (l,s)).2,(machine step (l,s)).1.reverse++_)
  simp only [machine,List.reverse_reverse]
  induction l generalizing s initial with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons,trans]
    -- trans expanded?
    -- use transport of accumulator append
    change List.foldl (trans step) _ l = ((List.foldl (trans step) _ l).1, (List.foldl (trans step) _ l).2 ++ initial)
    rw [ih _ ((step x s).2.reverse++initial), ih _ ((step x s).2.reverse++[])]
    simp

omit [Codec X] [Codec Y] [Codec S] [FiniteState X] [FiniteState S] in
theorem machine_cons (step : X → S → S × List Y) (s : S) (x : X) (l : List X) :
    machine step (x::l,s) =
    let (a,output) := step x s
    let (out,b) := machine step (l,a)
    (output ++ out,b) := by
  obtain ⟨a,o,e⟩ : ∃ a o, step x s=(a,o) := ⟨_,_,rfl⟩
  obtain ⟨outs,b,h⟩ : ∃ outs b, machine step (l,a)=(outs,b) := ⟨_,_,rfl⟩
  have hh := machine_acc step l a o.reverse
  rw [h] at hh
  simp only at hh
  simp only [e,h]
  unfold machine
  simp only [List.foldl_cons,trans]
  change ( (List.foldl (trans step) ((step x s).1,(step x s).2.reverse ++ []) l).2.reverse, _)=_
  rw [e, List.append_nil, hh]
  simp

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Bits_Add
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bits
open Code

def plus (i : Bool × Bool) (c : Bool) : Bool × List Bool :=
  let x := digit i.1+digit i.2+digit c
  (decide (2≤x), [decide (x%2=1)])

def minus (i : Bool × Bool) (b : Bool) : Bool × List Bool :=
  let x := digit i.1+2-digit i.2-digit b
  (decide (x<2), [decide (x%2=1)])

theorem plus_spec (i c) :
    ∃ b d, plus i c=(d,[b]) ∧ digit b + 2*digit d = digit i.1+digit i.2+digit c := by
  rcases i with ⟨_ | _,_ | _⟩ <;> cases c <;> simp [digit,plus]

theorem minus_spec (i c) :
    ∃ b d, minus i c=(d,[b]) ∧ digit b + digit i.2 + digit c =
        digit i.1 + 2*digit d := by
  rcases i with ⟨_ | _,_ | _⟩ <;> cases c <;> simp [digit,minus]

theorem traverse_length (g : Bool × Bool → Bool → Bool × List Bool)
    (hg : ∀ i b, (g i b).2.length = 1) (l : List (Bool × Bool)) (c : Bool) :
    (machine g (l,c)).1.length=l.length := by
  induction l generalizing c with
  | nil => rw [machine_nil]; rfl
  | cons x l ih =>
    obtain ⟨a,u,h⟩ : ∃ a u, g x c=(a,u) := ⟨_,_,rfl⟩
    obtain ⟨v,b,q⟩ : ∃ v b, machine g (l,a)=(v,b) := ⟨_,_,rfl⟩
    specialize ih a
    have hv := hg x c
    rw [q] at ih
    try dsimp only at ih
    rw [h] at hv
    simp only [machine_cons,List.length_cons,h,q,List.length_append]
    dsimp only at ih hv
    omega

theorem add_spec (l : List (Bool × Bool)) (c : Bool) :
    let r := machine plus (l,c)
    value (l.map Prod.fst)+value (l.map Prod.snd)+digit c =
      value r.1+2^l.length*digit r.2 := by
  dsimp only
  induction l generalizing c with
  | nil => simp [machine_nil]
  | cons x l ih =>
    obtain ⟨a,u,h,e⟩ := plus_spec x c
    obtain ⟨v,b,q⟩ : ∃ v b, machine plus (l,u)=(v,b) := ⟨_,_,rfl⟩
    specialize ih u
    rw [q] at ih
    try dsimp only at ih
    simp only [machine_cons,List.map_cons,h,q,List.length_cons,value_cons,pow_succ]
    simp only [value_cons,List.cons_append,List.nil_append]
    rw [Nat.mul_comm (2^l.length) 2, Nat.mul_assoc]
    omega

theorem sub_spec (l : List (Bool × Bool)) (c : Bool) :
    let r := machine minus (l,c)
    value (l.map Prod.fst)+2^l.length*digit r.2 =
      value r.1+value (l.map Prod.snd)+digit c := by
  dsimp only
  induction l generalizing c with
  | nil => simp [machine_nil]
  | cons x l ih =>
    obtain ⟨a,u,h,e⟩ := minus_spec x c
    obtain ⟨v,b,q⟩ : ∃ v b, machine minus (l,u)=(v,b) := ⟨_,_,rfl⟩
    specialize ih u
    rw [q] at ih
    try dsimp only at ih
    simp only [machine_cons,List.map_cons,h,q,List.length_cons,value_cons,pow_succ,List.cons_append,List.nil_append]
    rw [Nat.mul_comm (2^l.length) 2,Nat.mul_assoc]
    omega

/-- Natural addition also providing one extra high bit. choosen width sum not max
because zip padded with both lengths. -/
def add (z : Word × Word) : Word :=
  let r := machine plus (zipSafe false false z,false)
  r.1 ++ [r.2]

def sub (z : Word × Word) : Word × Bool :=
  machine minus (zipSafe false false z,false)

theorem zip_len (z : Word × Word) :
    (zipSafe false false z).length=z.1.length+z.2.length := by
  simp [zipSafe,add_comm]

theorem values_zip (z : Word × Word) :
    value ((zipSafe false false z).map Prod.fst)=value z.1 ∧
    value ((zipSafe false false z).map Prod.snd)=value z.2 := by
  unfold zipSafe
  rw [List.map_fst_zip,List.map_snd_zip]
  · simp [value_append]
  all_goals simp [add_comm]

@[fun_prop] theorem easy_add {X : Type*} [Codec X] {f : X → Word × Word} (h : Easy f) :
    Easy (fun x => add (f x)) := by
  let g := fun x => machine plus (zipSafe false false (f x),false)
  have hg : Easy g := by
    apply Easy.machine
    apply Easy.pair (easy_zipSafe false false h) (Easy.const _)
  change Easy (fun x => (g x).1 ++ [(g x).2])
  fun_prop

@[fun_prop] theorem easy_sub {X : Type*} [Codec X] {f : X → Word × Word} (h : Easy f) :
    Easy (fun x => sub (f x)) :=
  Easy.machine <| Easy.pair (easy_zipSafe false false h) (Easy.const _)

@[simp] theorem add_length (i j : Word) : (add (i,j)).length=i.length+j.length+1 := by
  have h := traverse_length plus (fun i b => by simp [plus]) (zipSafe false false (i,j)) false
  simp [add,h,zip_len]

@[simp] theorem sub_length (i j : Word) : (sub (i,j)).1.length=i.length+j.length :=
  (traverse_length minus (fun i b => by simp [minus]) _ _).trans (zip_len _)

theorem add_val (i j) : value (add (i,j))=value i+value j := by
  have h := add_spec (zipSafe false false (i,j)) false
  rcases values_zip (i,j) with ⟨a,b⟩
  simp only [a,b,zip_len, d0, Nat.add_zero] at h
  unfold add
  rw [value_append,traverse_length plus (fun i b => by simp [plus]),zip_len]
  simpa using h.symm

theorem sub_val (i j) :
    value i + 2^(i.length+j.length)*digit (sub (i,j)).2 =
    value (sub (i,j)).1+value j := by
  have h := sub_spec (zipSafe false false (i,j)) false
  rcases values_zip (i,j) with ⟨a,b⟩
  simpa only [a,b,zip_len,d0,Nat.add_zero,sub] using h

theorem sub_borrow (i j : Word) :
    (sub (i,j)).2 = true ↔ value i < value j := by
  have h := sub_val i j
  have hh := value_lt (sub (i,j)).1
  rw [sub_length i j] at hh
  cases e : (sub (i,j)).2 <;> simp [e] at * <;> omega

theorem sub_val_le (i j : Word) (h : value j ≤ value i) :
    value (sub (i,j)).1=value i-value j := by
  have e := sub_val i j
  cases hb : (sub (i,j)).2
  · simp [hb] at e
    omega
  · have hh := (sub_borrow i j).mp hb
    omega

end Bits

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Bits_Small
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bits

open Code

def more (i : Word × Word) : Bool := (sub (i.2,i.1)).2

@[fun_prop]
theorem easy_more {X : Type*} [Codec X] {f : X → Word × Word} (h : Easy f) :
    Easy (fun x => more (f x)) := by
  apply (easy_sub (f := fun i => ((f i).2,(f i).1)) ?_).sndCompose
  fun_prop

theorem more_lt (i j : Word) : more (i,j)=true ↔ value j<value i :=
  sub_borrow j i

variable {p : ℕ}

instance finCodec : Codec (Fin p) :=
  ⟨fun x => send (tally x.val)⟩

instance instFiniteStateFin : FiniteState (Fin p) where
  identify a b h := by
    apply Fin.ext
    have e := congrArg Tree.count h
    change size (tally a.val) = size (tally b.val) at e
    rw [size_tally,size_tally,tally_length,tally_length] at e
    omega

end Bits

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_CodePolyBasic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code

variable {X Y Z : Type*}

/-- A (pointwise) polynomial budget uniformly over a domain measured by p. -/
def Dom (p t : X → ℕ) : Prop :=
  ∃ k C : ℕ, ∀ x, t x ≤ C*(p x+1)^k

namespace Dom
variable {p a b : X → ℕ} {d : Y → X}

theorem mono (h : Dom p a) (e : ∀ x, b x≤a x) : Dom p b := by
  obtain ⟨k,C,h⟩ := h
  exact ⟨k,C,fun x => (e x).trans (h x)⟩

theorem map (h : Dom p a) (d : Y→X) : Dom (fun y => p (d y)) (fun y => a (d y)) := by
  obtain ⟨k,C,h⟩ := h; exact ⟨k,C,fun x => h _⟩

theorem const (p : X → ℕ) (i : ℕ) : Dom p (fun _ => i) := ⟨0,i,by simp⟩

theorem base (p : X → ℕ) : Dom p p := ⟨1,1,by simp⟩

theorem upper {k j : ℕ} (h : k≤j) (C p : ℕ) :
    C*(p+1)^k ≤ C*(p+1)^j := by gcongr; omega

theorem add (h : Dom p a) (e : Dom p b) : Dom p (fun x => a x+b x) := by
  obtain ⟨k,C,h⟩ := h
  obtain ⟨j,B,e⟩ := e
  refine ⟨k+j,C+B,fun x => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((h _).trans (upper (by omega) ..)) ((e _).trans (upper (by omega) ..))

theorem mul (h : Dom p a) (e : Dom p b) : Dom p (fun x => a x*b x) := by
  obtain ⟨k,C,h⟩ := h
  obtain ⟨j,B,e⟩ := e
  refine ⟨k+j,C*B,fun x => (Nat.mul_le_mul (h _) (e _)).trans (Nat.le_of_eq ?_)⟩
  rw [pow_add]
  ring

theorem pow (h : Dom p a) (n : ℕ) : Dom p (fun x => (a x)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using const p 1
  | succ n ih =>
    simpa only [pow_succ] using ih.mul h

/-- Substitution of the bounding size itself. -/
theorem sub (h : Dom b a) (e : Dom p b) : Dom p a := by
  obtain ⟨k,C,h⟩ := h
  exact ((const p C).mul ((e.add (const p 1)).pow k)).mono h

end Dom

namespace Task
variable {p t : X → ℕ} {v u : X → Tree}

/-- Package claims for which we explicitly provide polynomial time in a parameter. -/
def BT (p : X → ℕ) (x y : X → Tree) : Prop :=
  ∃ t, Dom p t ∧ Task t x y

namespace BT
theorem mono (h : BT t v u) (e : Dom p t) : BT p v u := by
  obtain ⟨a,g,r⟩ := h
  exact ⟨a,g.sub e,r⟩

theorem map (h : BT p v u) (g : Y→X) :
    BT (fun i => p (g i)) (fun i => v (g i)) (fun i => u (g i)) := by
  obtain ⟨t,h,r⟩ := h; exact ⟨_,h.map g,r.on g⟩

theorem compose {s : X → Tree} (h : BT p v u) (e : BT p u s) :
    BT p v s := by
  obtain ⟨a,g,r⟩ := h; obtain ⟨b,j,w⟩ := e
  exact ⟨_,g.add j,r.compose w⟩

theorem length (h : BT p v u) (g : Dom p fun i => (v i).count) :
    Dom p fun i => (u i).count := by
  obtain ⟨a,h,e⟩ := h; obtain ⟨C,e⟩ := e.sizeBound
  exact (g.add ((Dom.const _ _).mul (h.add (Dom.const _ _)))).mono e
end BT
end Task

open _root_.OAI.Computability.IntegerMultiplication.Code.Task (BT)

variable [Codec X] [Codec Y] [Codec Z]

@[fun_prop]
def Poly (f : X → Y) : Prop :=
  BT size send (fun i => send (f i))

theorem Easy.poly {f : X → Y} (h : Easy f) : Poly f :=
  ⟨size,Dom.base _,h⟩

-- if query input size budget p (ghost)
theorem Poly.on {U : Type*} {f : X → Y} {q : U → X} (h : Poly f) {p : U → ℕ}
    (e : Dom p fun i => size (q i)) : BT p (fun i => send (q i)) (fun i => send (f (q i))) :=
  (Task.BT.map h q).mono e

theorem Poly.of_bound {f : X → Y} {p : X → ℕ} (h : Computes p f) (e : Dom size p) : Poly f :=
  ⟨p,e,h⟩

namespace Poly

@[fun_prop]
theorem identity : Poly (fun i : X => i) := Easy.identity.poly

@[fun_prop]
theorem const (y : Y) : Poly (fun _ : X => y) := (Easy.const _).poly

theorem length {f : X → Y} (h : Poly f) : Dom size (fun x => size (f x)) := Task.BT.length h (Dom.base _)

@[fun_prop]
theorem compose {f : X → Y} {g : Y → Z}
    (h : Poly f) (e : Poly g) : Poly (fun x => g (f x)) :=
  Task.BT.compose h (e.on h.length)

@[fun_prop]
theorem fstCompose {f : X → Y × Z} (h : Poly f) : Poly (fun x => (f x).1) :=
  h.compose Easy.fst.poly
@[fun_prop]
theorem sndCompose {f : X → Y × Z} (h : Poly f) : Poly (fun x => (f x).2) :=
  h.compose Easy.snd.poly

theorem onleft {f : X → Y} (h : Poly f) : Poly (fun i : X × Z => (f i.1,i.2)) := by
  obtain ⟨c,e,g⟩ := h
  exact .of_bound ((g.on Prod.fst).left (fun i : X × Z => send i.2)) ((e.map _).sub ((Dom.base _).mono (by simp; omega)))

@[fun_prop]
theorem pair {f : X → Y} {g : X → Z} (h : Poly f) (e : Poly g) :
    Poly (fun x : X => (f x,g x)) :=
  (Easy.clone.poly.compose h.onleft).compose ((Easy.exchange.poly.compose e.onleft).compose Easy.exchange.poly)

@[fun_prop]
theorem cons : Poly (fun i : X × List X => i.1::i.2) := Easy.cons.poly

@[fun_prop]
theorem rev {f : X → List Y} (h : Poly f) : Poly (fun x => (f x).reverse) :=
  h.compose Easy.reverse.poly

@[fun_prop]
theorem app {f g : X → List Y} (h : Poly f) (e : Poly g) : Poly (fun x => f x ++ g x) :=
  (h.pair e).compose Easy.append.poly

-- alternative choice via boolean tags
@[fun_prop]
theorem choose {v : X → Bool} {f g : X → Y} (h : Poly v) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => bif v x then f x else g x) :=
  (h.pair (hf.pair hg)).compose ((Easy.ifst (Y:=Y) (X:=Y×Y) Easy.snd Easy.fst).poly)

end Poly

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Chunk
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Prog
namespace Piecework
variable {X : Type*}
-- tally lengths determine a partition; last may be incomplete/remainder nonempty
def segment (l : List Tally) (x : List X) : List (List X) × List X :=
  match l with
  | [] => ([],x)
  | a::l => let b := cutLists (a,x)
            let c := segment l b.2
            (b.1::c.1,c.2)

def body (c : Cmd) : Cmd :=
  splitRoot 1 (fun _ => give 0 false)
    ((move 1 0 2).join ((pack 0).join (c.join (splitRoot 0 (fun _ => .pass)
      ((move 0 3 2).join ((.again 0 : Cmd).join ((move 3 0 2).join (pack 0))))))))

variable [Codec X]
theorem spend (C : ℕ) (t u v _d a b : ℕ) (h : a+b=t+1) (j : 0<a) (n : 0<u) :
    42*u+(1+(C*(u+a+1)+(42*a+(((2*C+256)*(v+b)+1)+(42*a+1+2)+2)+2+4)+2)+2)+2+4≤
      (2*C+256)*(u+v+1+t) := by
  -- each term C*u fits, C*a charged via consumed t-b=a-1; if a=1 empty data, rely u≥? charged slack and extra +1 consumed outer
  have ha : b≤t := by omega
  have hj : C*b ≤ C*t := Nat.mul_le_mul_left C ha
  have hk : C ≤ C*u := Nat.le_mul_of_pos_right C n
  have hd := congrArg (C * ·) h
  have hv : C*a+C*b=C*t+C := by simpa [Nat.mul_add] using hd
  -- C*(1+overcount) maybe: RHS-LHS coeff in C =2(C(u+v+1+t))-C(u+a+1)-2C(v+b)
  -- = C(u+a-1) nonneg. constants similarly
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  omega

theorem chunk {c C} (hc : ∀ (x : Tally × List X) G r,
    Fits G c (pile 0 (send x) r) (pile 0 (send (cutLists x)) r)
      (C*(size x.1+size (cutLists x).1+1))) (l : List Tally) (x : List X) (env : Env) (r : Deck) :
    Fits (body c::env) (body c)
      (pile 1 (send l) (pile 0 (send x) r))
      (pile 0 (send (segment l x).1) (pile 0 (send (segment l x).2) r))
      ((2*C+256)*(size l+size x)) := by
  induction l generalizing x r with
  | nil =>
    refine (fits_bit (b:=false) (c:=fun _ => give 0 false) (fits_give false ..)).mono ?_
    rw [size_nil,Nat.add_mul,Nat.mul_add 256]
    omega
  | cons u l ih =>
    let G := body c :: env
    let z := pile 1 (send l) r
    obtain ⟨a,b,e⟩ : ∃ a b, cutLists (u,x)=(a,b) := ⟨_,_,rfl⟩
    have g : size a+size b=size x+1 := by
      injection e with d f
      change x.take u.length = a at d
      change x.drop u.length = b at f
      subst a; subst b
      rw [← size_append_right, List.take_append_drop]
    have h₁ := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) (send u) G (pile 0 (send x) z)
    have h₂ := fits_pack (send u) (send x) z 0 G
    have h₃ := hc (u,x) G z
    rw [e, send_prod, send_prod] at h₃
    have h₄ := fits_move (i:=0) (j:=3) (u:=2) (by decide) (by decide) (send a) G (pile 0 (send b) z)
    dsimp only [z] at h₄ h₃ h₂ h₁
    have hi := ih b (pile 3 (send a) r)
    rw [pile_comm 3 _ _ 0 _ (by decide),
        pile_comm 3 _ r 1 _ (by decide),
        pile_comm 0 (send b) (pile 3 (send a) r) 1 _ (by decide)] at h₄
    have h₅ := fits_move (i:=3) (j:=0) (u:=2) (by decide) (by decide) (send a) G
      (pile 0 (send (segment l b).1) (pile 0 (send (segment l b).2) r))
    rw [pile_comm 3 _ _ 0 _ (by decide),pile_comm 3 _ _ 0 _ (by decide)] at h₅
    have he := h₁.join (h₂.join (h₃.join (fits_pair (c:=fun _ => .pass) (h₄.join (hi.again0.join (h₅.join (fits_pack ..)))))))
    rw [pile_comm 0 (send x) r 1 _ (by decide)] at he -- only in input, good
    simp only [segment,e,send_cons,size_cons]
    apply (fits_pair he).mono
    change 42*size u+(1+(C*(size u+size a+1)+(42*size a+(((2*C+256)*(size l+size b)+1)+
        (42*size a+1+2)+2)+2+4)+2)+2)+2+4 ≤ _
    exact spend C (size x) (size u) (size l) 0 (size a) (size b) g (size_pos _) (size_pos _)

theorem easy : Easy (fun i : List Tally × List X => segment i.1 i.2) := by
  obtain ⟨c,C,h⟩ := (Computes.cut (X:=X))
  refine ⟨splitRoot 0 (fun _ => .pass)
    ((move 0 1 2).join ((Prog.tie (body c)).join (pack 0))), 2*C+400, ?_⟩
  rintro ⟨l,x⟩ E r
  have H := fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide) (send l) E (pile 0 (send x) r)
  have e := chunk (C:=C) h l x E r
  apply (fits_pair (H.join (e.tie.join (fits_pack ..)))).mono
  change 42*size l+(((2*C+256)*(size l+size x)+1)+1+2)+2+4 ≤ _
  simp only [size_prod,Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

@[fun_prop]
theorem easySegment {Y} [Codec Y] {g : Y→List Tally} {h : Y→List X} (e : Easy g) (f : Easy h) :
    Easy (fun y => segment (g y) (h y)) := (Easy.pair e f).compose easy
end Piecework
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Padding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open _root_.OAI.Computability.IntegerMultiplication.Code.Task

/-- number of slots to add until length multiple of n+1. -/
def alignment (n : ℕ) (l : Tally) :=
  l.foldr (fun _ s => if s=0 then n else s-1) 0
-- maybe calculate if needed
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Dup
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open _root_.OAI.Computability.IntegerMultiplication.Code.Task
variable {X Y : Type*} [Codec X]

/-- replicate actual arbitrary encoded input (time proportional to output). -/
theorem generate :
    Computes (fun i : Tally × X => (i.1.length+1)*size i.2)
      (fun i => List.replicate i.1.length i.2) := by
  -- fold with carried pair x × result list
  let ans (l : Tally) (x : X) := Tree.fork (send x) (send (List.replicate l.length x))
  let side (x : X) := Tree.fork (send x) (send ([] : List X))
  let D (_ : Tally) (_ : X) := True
  have step : Task (fun i : {s : Unit × Tally × X // D (s.1::s.2.1) s.2.2} => size i.val.2.2)
      (fun i => .fork (send i.val.1) (ans i.val.2.1 i.val.2.2))
      (fun i => ans (i.val.1::i.val.2.1) i.val.2.2) := by
    obtain ⟨c,C,h⟩ := Task.copy (fun x : X => send x)
    refine ⟨splitRoot 0 (fun _ => .pass)
      (splitRoot 0 (fun _ => splitRoot 0 (fun _ => .pass)
        (.join c (splitRoot 0 (fun _ => .pass)
          -- two copies one stack: x,x,l. Need reconstruct x,(x,l); can move x off and back.
          (.join (move 0 1 2) (.join (pack 0) (.join (move 1 0 2) (pack 0))))))) .pass),
      C+115,?_⟩
    intro ⟨⟨_,l,x⟩,_⟩ G r
    let p := send (List.replicate l.length x)
    have h₁ := fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide) (send x) G
      (pile 0 (send x) (pile 0 p r))
    rw [pile_comm 1 _ _ 0 _ (by decide),pile_comm 1 _ _ 0 _ (by decide)] at h₁
    have h₂ := fits_pack (send x) p (pile 1 (send x) r) 0 G
    have h₃ := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) (send x) G
      (pile 0 (.fork (send x) p) r)
    rw [pile_comm 1 _ r 0 _ (by decide)] at h₃
    have d := fits_pair (c:=fun _ => .pass) (h₁.join (h₂.join (h₃.join (fits_pack ..))))
    have g := fits_pair (c:=fun _ => .pass) ((h x G (pile 0 p r)).join d)
    simp only [ans, List.length_cons, List.replicate_succ, send_cons]
    apply (fits_pair (fits_bit (b:=false) (c:= fun _ => _) g)).mono
    beta_reduce
    rw [show (send x).count=size x from rfl] -- rewrites all? rw all exact occurrences first? rw uses all matching
    rw [Nat.add_mul]
    omega
  have f (l : Tally) : ∀ x : X, (foldCost (fun _ _ => size x+(send ()).count) l) =
      l.length*(size x+2)+1 := by
    intro x; induction l with
    | nil => simp [foldCost]
    | cons t l ih => simp only [foldCost,List.length_cons,Nat.add_mul,ih]; change _+1+1+_ = _; omega
  have hs := Task.foldRight (p:=fun _ => send) (f:=ans) (seed:=side)
    (b:=fun _ => 0) (a := fun _ _ x => size x) (D:=D)
    (fun _ _ _ _ => trivial) (Task.self) step
  have as : Easy (fun i : Tally × X => (i.1,i.2,([] : List X))) := by fun_prop
  have hd := Task.dropLeft (fun x : Tally × X => send x.2)
    (fun x => send (List.replicate x.1.length x.2))
  have ht := hs.on (fun i : Tally × X => ⟨(i.1,i.2),trivial⟩)
  simp only [zero_add, Task.forest_send] at ht
  -- defeq
  refine ((Task.compose as ht).compose hd).bound 10 ?_
  intro i
  -- f rewrite foldCost
  have one (x : Unit) : (send x).count = 1 := rfl
  simp_rw [one]
  change _ + foldCost (fun _ _ => size i.2+(send ()).count) i.1+_ +1 ≤ _
  rw [f,size_prod,size_tally]
  have p := size_pos i.2
  have : i.1.length ≤ i.1.length*size i.2 := Nat.le_mul_of_pos_right _ p
  rw [Nat.add_mul, Nat.one_mul,Nat.mul_add i.1.length]
  change _+_+_+(_ + _ + _)+size i.2+1 ≤ _
  omega

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Strip_Room
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip.Dims
open Code Code.Task

def shape (l : Tape) : List Tally := l.map tally
@[simp] theorem shape_cons (n) (l : Tape) : shape (n::l)=tally n::shape l := rfl
@[simp] theorem shape_nil : shape []=[] := rfl

end Strip.Dims

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Match
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Strip
variable {X Y Z K : Type} [Codec X] [Codec Y] [Codec Z]

/-- zipSafe, then clip to first list's length. -/
def zipFair (x : X) (y : Y) (l : List X × List Y) :=
  (cutLists (ruler l.1,zipSafe x y l)).1
theorem easy_zip (x : X) (y : Y) : Easy (zipFair x y) :=
  (easy_cut ((Easy.ruler easy_id.fstCompose).pair ((Easy.zipSafe x y)))).fstCompose

omit [Codec X] [Codec Y] in
theorem pairs_map (v : K→X) (u : K→Y) (l : List K) :
    (l.map v).zip (l.map u)=l.map (fun i => (v i,u i)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

omit [Codec X] [Codec Y] in
theorem fair (l : K→X) (t : K→Y) (k : List K) (x y) :
    zipFair x y (k.map l,k.map t) = k.map (fun i => (l i,t i)) := by
  have len : (k.map l).length=(k.map t).length := by simp
  have j : ∀ (a : List X) (b : List Y), a.length=b.length →
      ∀ (c : List X) (d : List Y), ((a++c).zip (b++d)).take a.length = a.zip b := by
    intro a
    induction a with
    | nil => intro b h c d; simp
    | cons u a ih =>
      intro b h c d
      cases b with
      | nil => simp at h
      | cons v b => simp [ih b (by simpa using h) c d] -- binder order
  unfold zipFair zipSafe cutLists
  rw [ruler_length]
  dsimp only
  rw [j _ _ len,pairs_map]

def lock (f : X × Y→Z) (x : X) (y : Y) (l : List X × List Y) :=
  List.map f (zipFair x y l)
theorem easy_lock (f : X × Y→Z) (q : Easy f) (x y) : Easy (lock f x y) :=
  (easy_zip x y).compose q.mapping
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Decompose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Strip
variable (D : ℕ) (d : 2 ≤ D)

-- math
def volume (l : List Tally) := (l.map fun s => D^s.length).sum
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Spindle_Parcel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Code Strip Strip.Dims Adic
-- Dims not open before?
variable {I J : Type} [Fintype J] {p D : ℕ}
@[simp] theorem plus (a : Tally) (l : List Tally) :
    volume D (a::l)=D^a.length+volume D l := rfl -- List.sum is foldl?
@[simp] theorem nonce : volume D []=0 := rfl
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Packed_Mixture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Dims Adic Code Code.Task
variable {I : Type} {H L i : ℕ}

theorem chamber {X : Type} [Codec X] : Code.Poly (fun i : Tally × X => List.map (fun _ : Unit => i.2) i.1) := by
  simp only [List.map_const']
  apply Poly.of_bound Code.generate
  apply Dom.mul _ _
  · apply (Dom.base _ |>.add (Dom.const _ 1)).mono; intro v; rw [size_prod,size_tally]; omega
  exact (Dom.base _).mono fun v => by rw [show size v = size v.1 + size v.2 + 1 by rcases v with ⟨x,y⟩; simp]; omega

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Pace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
variable {A S T X Y : Type} [Codec T] [Codec X] [Codec Y]

theorem size_bel {l : List X} {x : X} (h : x ∈ l) : size x < size l := by
  induction l with
  | nil=>contradiction
  | cons a l ih=>
    simp only [size_cons]
    rcases List.mem_cons.mp h with e|e
    · subst a; omega
    specialize ih e
    omega
theorem duration (l : List X) : l.length < size l := by have := costSum_le_length_size l; omega

@[fun_prop] theorem Poly.maps (f : X→Y) (h : Poly f) : Poly (List.map f) := by
  obtain ⟨a,⟨k,C,H⟩,T⟩ := h
  let K := fun p : ℕ=> C*(p+1)^k
  have d (l : List X) : costSum a l ≤ l.length*K (size l) := by
    suffices e : ∀ (w : List X), (∀ x∈w, a x ≤ K (size l)) →
        costSum a w ≤ w.length*K (size l) by
      apply e
      intro x h
      refine (H x).trans ?_
      unfold K; gcongr; exact (size_bel h).le
    intro w
    induction w with
    | nil=> simp
    | cons b w ih=>
      intro q
      have i := ih fun x h=> q x (by simp [h])
      have t := q b (by simp)
      simp [Nat.add_mul]; omega
  apply Poly.of_bound (p:=fun x => _) (Computes.mapping T)
  apply ((Dom.base _).add ((Dom.base _).mul ((Dom.const _ C).mul (((Dom.base _).add (Dom.const _ 1)).pow k)))).mono
  intro i
  exact Nat.add_le_add_left ((d _).trans (Nat.mul_le_mul_right _ (duration i).le)) _

section Map
-- Poly closure for mapping with common data
def polyPush (f : A × S→T) (p : A×List S) := p.2.map (fun y=> f (p.1,y))
variable [Codec A] [Codec S]
theorem dup_src (_x : S×A) : Poly (fun g:S×List A=> (g.2.map (fun _=>g.1),g.2)) := by
  have d :
      Poly (fun g : S×List A => (ruler g.2).map (fun _=> g.1)) :=
    ((Easy.pair (by fun_prop) Easy.fst).poly).compose Packed.chamber
  simp only [ruler,List.map_map] at d
  exact d.pair Easy.snd.poly
@[fun_prop] theorem Poly.push (a : A) (b : S) {f : A × S→T} (h : Poly f) :
    Poly (polyPush f) := by
  have d := (dup_src (a,b)).compose (easy_lock id Easy.identity a b).poly |>.compose (Poly.maps f h)
  have q (p : A) (t : List S) :
      lock id a b (t.map (fun _=>p),t)=t.map (fun x=> (p,x)) := by
    have e := IntegerMultiplication.Code.fair (fun _=>p) id t a b
    simp only [List.map_id] at e
    unfold lock
    rw [e,List.map_id]
    rfl
  unfold polyPush
  simpa only [q,List.map_map,Function.comp_def] using d

@[fun_prop] theorem Poly.filter (p : T→Bool) (h : Poly p) : Poly (List.filter p) := by
  have a : Poly (fun t:T=>bif p t then [t] else []) := by fun_prop
  have H := (Poly.maps _ a).compose Easy.flatten.poly
  suffices e : (List.filter p)=(fun t : List T=> (t.map (fun t=>bif p t then [t] else [])).flatten) from e ▸ H
  funext t
  induction t with
  | nil=>rfl
  | cons x t ih=> cases e : p x <;> simp_all
end Map

-- loop over tally, input width grows by fixed additive amount per turn; and stable version.
variable [Codec S]
def ride (f : S→S) (v : Tally×S) :=
  v.1.foldl (fun x _=>f x) v.2

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Iter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

-- unary comparisons, enumeration, index helpers
namespace Code.Iter
variable {X T Y R : Type} [Codec X] [Codec Y] [Codec T] [Codec R]

--- comparisons on lists by length only
def small (p : List X × List Y) : Bool := decide (p.1.length<p.2.length)

end Code.Iter

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Carry_Shrink
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Count a unary tape to minimal binary in linear time. Avoid assumed counters at startup. -/
namespace Carry
open Code Bits

def parity (n:ℕ):Bool:= decide (n%2=1)

def flop (_:Unit) (b:Bool) : Bool × List Unit :=
  bif b then (false,[()]) else (true,[])
end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Grid_Signs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Code Bits Iter
-- allow negative zero.
abbrev Sign := Bool
abbrev S := Sign × Word

end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_LeanCompat
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

universe u v

/-!
Compatibility names for the Lean and Mathlib version used by this repository.
These are direct aliases of renamed library lemmas; they do not change any
definitions or proof obligations in the imported development.
-/

namespace Nat

theorem le_pow_iff_clog_le {b : ℕ} (hb : 1 < b) {x y : ℕ} :
    x ≤ b ^ y ↔ clog b x ≤ y :=
  (clog_le_iff_le_pow hb).symm

end Nat
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SAT
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Concrete finite CNF syntax and semantics for the candidate SAT argument. -/

namespace SubexponentialSAT.SAT

universe u

variable {V : Type u}

def Literal.negate (l : Literal V) : Literal V :=
  ⟨l.variable, !l.positive⟩

@[simp] theorem Literal.eval_eq_true (a : Assignment V) (l : Literal V) :
    l.eval a = true ↔ a l.variable = l.positive := by
  simp [Literal.eval]

@[simp] theorem Literal.negate_negate (l : Literal V) : l.negate.negate = l := by
  cases l with
  | mk v p => cases p <;> rfl

@[simp] theorem Literal.eval_negate (a : Assignment V) (l : Literal V) :
    l.negate.eval a = !(l.eval a) := by
  cases l with
  | mk v p => cases p <;> cases h : a v <;> simp [Literal.eval, Literal.negate, h]

variable [DecidableEq V]

omit [DecidableEq V] in
@[simp] theorem Clause.eval_eq_true (a : Assignment V) (C : Clause V) :
    C.eval a = true ↔ ∃ l ∈ C, l.eval a = true := by
  simp [Clause.eval]

omit [DecidableEq V] in
@[simp] theorem CNF.eval_eq_true (a : Assignment V) (F : CNF V) :
    F.eval a = true ↔ ∀ C ∈ F, C.eval a = true := by
  simp [CNF.eval]

omit [DecidableEq V] in
@[simp] theorem Clause.eval_empty (a : Assignment V) :
    (∅ : Clause V).eval a = false := by simp [Clause.eval]

omit [DecidableEq V] in
@[simp] theorem CNF.eval_empty (a : Assignment V) :
    (∅ : CNF V).eval a = true := by simp [CNF.eval]

section Decidable

@[simp] theorem Clause.eval_insert (a : Assignment V) (l : Literal V) (C : Clause V) :
    (insert l C).eval a = (l.eval a || C.eval a) := by
  apply Bool.eq_iff_iff.mpr
  simp [Clause.eval]

@[simp] theorem CNF.eval_insert (a : Assignment V) (C : Clause V) (F : CNF V) :
    (insert C F).eval a = (C.eval a && F.eval a) := by
  apply Bool.eq_iff_iff.mpr
  simp [CNF.eval]

def occurrences (v : V) (F : CNF V) : ℕ :=
  (F.filter fun C => ∃ l ∈ C, l.variable = v).card

def OccurrenceAtMost (B : ℕ) (F : CNF V) : Prop := ∀ v, occurrences v F ≤ B

/-- A clause containing both polarities of a literal. -/
abbrev Clause.IsTautology (C : Clause V) : Prop := ∃ l ∈ C, l.negate ∈ C

def removeTautologies (F : CNF V) : CNF V :=
  F.filter fun C => ¬ C.IsTautology

/-- Keep exactly the clauses having no strict subset among the clauses of `F`. -/
def absorb (F : CNF V) : CNF V :=
  F.filter fun C => ¬ ∃ D ∈ F, D ⊂ C

theorem absorb_subset (F : CNF V) : absorb F ⊆ F := Finset.filter_subset _ _

theorem absorb_antichain {F : CNF V} {C D : Clause V}
    (hC : C ∈ absorb F) (hD : D ∈ absorb F) (hDC : D ⊆ C) : D = C := by
  by_contra hne
  exact (Finset.mem_filter.mp hC).2
    ⟨D, (Finset.mem_filter.mp hD).1, Finset.ssubset_iff_subset_ne.mpr ⟨hDC, hne⟩⟩

def normalize (F : CNF V) : CNF V := absorb (removeTautologies F)

section Finite

variable [Fintype V]

@[simp] theorem mem_satisfyingAssignments (a : Assignment V) (F : CNF V) :
    a ∈ satisfyingAssignments F ↔ F.eval a = true := by
  simp [satisfyingAssignments]

end Finite
end Decidable
end SubexponentialSAT.SAT

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_Encoding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# An explicit binary encoding of finite CNF formulas

Numeric fields are unary on the binary alphabet: `n` is `n` true bits and
one false bit. Lists use an explicit escape frame, and both levels of finite
sets are sorted before encoding. No enumeration of semantic truth values or
noncomputable choice participates in the encoding.
-/

namespace SubexponentialSAT.Encoding

/-- Read a unary field and return the unconsumed suffix. -/
def readNat : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => do
      let (n, tail) ← readNat rest
      pure (n + 1, tail)

@[simp] theorem readNat_encodeNat_append (n : ℕ) (rest : List Bool) :
    readNat (encodeNat n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [encodeNat, readNat]
  | succ n ih =>
      change (do
        let (v, tail) ← readNat (encodeNat n ++ rest)
        pure (v + 1, tail)) = some (n + 1, rest)
      rw [ih]
      rfl

@[simp] theorem readNat_encodeNat (n : ℕ) : readNat (encodeNat n) = some (n, []) := by
  simpa using readNat_encodeNat_append n []

@[simp] theorem length_encodeNat (n : ℕ) : (encodeNat n).length = n + 1 := by
  simp [encodeNat]

@[simp] theorem frame_nil : frame [] = [false] := rfl

@[simp] theorem frame_cons (b : Bool) (bits : List Bool) :
    frame (b :: bits) = true :: b :: frame bits := rfl

/-- Decode one escape frame and return its unconsumed suffix. -/
def readFrame : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: rest => some ([], rest)
  | true :: [] => none
  | true :: b :: rest => do
      let (bs, tail) ← readFrame rest
      pure (b :: bs, tail)

@[simp] theorem readFrame_frame_append (bits rest : List Bool) :
    readFrame (frame bits ++ rest) = some (bits, rest) := by
  induction bits with
  | nil => simp [readFrame]
  | cons b bits ih => simp [readFrame, ih]

@[simp] theorem length_frame (bits : List Bool) :
    (frame bits).length = 2 * bits.length + 1 := by
  induction bits with
  | nil => simp
  | cons b bits ih => simp only [frame_cons, List.length_cons, ih]; omega

@[simp] theorem length_encodeList_nil {α : Type*} (enc : α → List Bool) :
    (encodeList enc []).length = 1 := rfl

@[simp] theorem length_encodeList_cons {α : Type*} (enc : α → List Bool)
    (a : α) (as : List α) :
    (encodeList enc (a :: as)).length =
      2 * (enc a).length + 2 + (encodeList enc as).length := by
  simp only [encodeList, List.length_cons, List.length_append, length_frame]
  omega

theorem literalCode_injective {n : ℕ} :
    Function.Injective (literalCode (n := n)) := by
  intro a b h
  rcases a with ⟨av, ap⟩
  rcases b with ⟨bv, bp⟩
  cases ap <;> cases bp <;> simp [literalCode] at h
  · have hv : av = bv := Fin.ext (by omega)
    cases hv
    rfl
  · omega
  · omega
  · have hv : av = bv := Fin.ext (by omega)
    cases hv
    rfl

@[simp] theorem length_clauseNumbers {n : ℕ} (C : SAT.Clause (Fin n)) :
    (clauseNumbers C).length = C.card := by
  simp [clauseNumbers, Finset.card_image_of_injective _ literalCode_injective]

theorem clauseNumbers_injective {n : ℕ} :
    Function.Injective (clauseNumbers (n := n)) := by
  intro C D h
  apply Finset.image_injective literalCode_injective
  have hs := congrArg List.toFinset h
  simpa [clauseNumbers] using hs

@[simp] theorem length_cnfNumbers {n : ℕ} (F : SAT.CNF (Fin n)) :
    (cnfNumbers F).length = F.card := by
  simp [cnfNumbers, Finset.card_image_of_injective _ clauseNumbers_injective]

@[simp] theorem readNat_encodeCNF {n : ℕ} (F : SAT.CNF (Fin n)) :
    readNat (encodeCNF F) = some (n, encodeCNFBody F) := by
  simp [encodeCNF]

/-- The encoding also distinguishes formulas with different variable-coordinate types. -/
def encodeFormula (F : (n : ℕ) × SAT.CNF (Fin n)) : List Bool := encodeCNF F.2

@[simp] theorem formulaBitLength_eq {n : ℕ} (F : SAT.CNF (Fin n)) :
    formulaBitLength F = n + 1 + (encodeCNFBody F).length := by
  simp [formulaBitLength, encodeCNF]

end SubexponentialSAT.Encoding

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_Computation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Measured machine execution for the candidate SAT theorem

The definitions here use the transition semantics of mathlib's finite TM2 machines.
A bound is accompanied by an actual execution certificate; no cost is assigned to
an arbitrary mathematical function. TM2 counts executions of finite statements.
Each fixed statement contains finitely many primitive stack operations.
-/

namespace SubexponentialSAT.Computation

universe u v w

/-- A runtime bound means that a transition trace within that bound exists. -/
def RunsIn {α : Type u} (step : α → Option α) (bound : ℕ) (a b : α) : Prop :=
  ∃ n ≤ bound, Trace step n a b

end SubexponentialSAT.Computation

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_FixedParameters
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed finite programs and measured expansion of TM2 statements

This module expands TM2's finite statement blocks into actual one-constructor
stack transitions.  The execution theorem counts those transitions.  It does
not identify a stack operation with a primitive binary tape operation; that
additional encoding is a separate compiler layer.
-/

namespace SubexponentialSAT.FixedParameters

open SubexponentialSAT.Computation
open Turing.TM2

instance labelFintype (tm : Turing.FinTM2) : Fintype tm.Λ := tm.ΛFin
instance variableFintype (tm : Turing.FinTM2) : Fintype tm.σ := tm.σFin


open SubexponentialSAT.Computation
open Turing


open SubexponentialSAT.Computation Turing


open SubexponentialSAT.Computation Turing

end SubexponentialSAT.FixedParameters

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_BinaryArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Arithmetic on explicit little-endian bit lists

Natural numbers occur in the specification and in theorems about trace lengths.
The data routines inspect Boolean values and list constructors only.
-/

namespace SubexponentialSAT.BinaryArithmetic

@[simp] theorem bitVal_false : bitVal false = 0 := rfl
@[simp] theorem bitVal_true : bitVal true = 1 := rfl
@[simp] theorem toNat_nil : toNat [] = 0 := rfl
@[simp] theorem toNat_cons (b : Bool) (bs : List Bool) :
    toNat (b :: bs) = bitVal b + 2 * toNat bs := rfl

def sumBit (a b c : Bool) : Bool := (a.xor b).xor c
def carryBit (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def carryAdd (c : Bool) : List Bool → List Bool
  | [] => if c then [true] else []
  | b :: bs => sumBit false b c :: carryAdd (carryBit false b c) bs

def addCarry (c : Bool) : List Bool → List Bool → List Bool
  | [], ys => carryAdd c ys
  | a :: xs, [] => sumBit a false c :: addCarry (carryBit a false c) xs []
  | a :: xs, b :: ys => sumBit a b c :: addCarry (carryBit a b c) xs ys

def add (xs ys : List Bool) : List Bool := addCarry false xs ys

open SubexponentialSAT.Computation

/-! A fixed finite TM2 program implementing exactly those adder blocks. -/

/-! Source-level bit-event traces for the recursive multiplication routine.
The lists below record inspections, Boolean gates, and constructed list cells.
They are not asserted to be PrimitiveMachine execution traces. -/

end SubexponentialSAT.BinaryArithmetic

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_BitProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! A first-order finite program language. Unbounded data lives only in Boolean
stacks; every register is one bit and all control labels are fixed finite data. -/

namespace SubexponentialSAT.BitProgram

inductive Instr (r s l : ℕ) where
  | halt
  | goto (next : Fin l)
  | set (dst : Fin r) (value : Bool) (next : Fin l)
  | copy (dst src : Fin r) (next : Fin l)
  | bnot (dst src : Fin r) (next : Fin l)
  | band (dst left right : Fin r) (next : Fin l)
  | bor (dst left right : Fin r) (next : Fin l)
  | bxor (dst left right : Fin r) (next : Fin l)
  | branch (test : Fin r) (yes no : Fin l)
  | push (stack : Fin s) (src : Fin r) (next : Fin l)
  | peek (stack : Fin s) (value present : Fin r) (next : Fin l)
  | pop (stack : Fin s) (value present : Fin r) (next : Fin l)
  deriving DecidableEq, Fintype

structure Program (r s l : ℕ) where
  inputStack : Fin s
  outputStack : Fin s
  entry : Fin l
  code : Fin l → Instr r s l

structure Cfg (r s l : ℕ) where
  pc : Option (Fin l)
  regs : Fin r → Bool
  «stacks» : Fin s → List Bool

def readRegs {r : ℕ} (regs : Fin r → Bool) (value present : Fin r)
    (top : Option Bool) : Fin r → Bool :=
  Function.update (Function.update regs value (top.getD false)) present top.isSome

/-- One source instruction performs at most one stack operation. -/
def execInstr {r s l : ℕ} (instr : Instr r s l) (c : Cfg r s l) : Cfg r s l :=
  match instr with
  | .halt => { c with pc := none }
  | .goto next => { c with pc := some next }
  | .set dst value next =>
      { c with pc := some next, regs := Function.update c.regs dst value }
  | .copy dst src next =>
      { c with pc := some next, regs := Function.update c.regs dst (c.regs src) }
  | .bnot dst src next =>
      { c with pc := some next, regs := Function.update c.regs dst (!(c.regs src)) }
  | .band dst a b next =>
      { c with pc := some next, regs := Function.update c.regs dst (c.regs a && c.regs b) }
  | .bor dst a b next =>
      { c with pc := some next, regs := Function.update c.regs dst (c.regs a || c.regs b) }
  | .bxor dst a b next =>
      { c with pc := some next, regs := Function.update c.regs dst (c.regs a ^^ c.regs b) }
  | .branch test yes no => { c with pc := some (if c.regs test then yes else no) }
  | .push stack src next =>
      { c with pc := some next, «stacks» := Function.update c.stacks stack (c.regs src :: c.stacks stack) }
  | .peek stack value present next =>
      { c with pc := some next, regs := readRegs c.regs value present (c.stacks stack).head? }
  | .pop stack value present next =>
      { pc := some next, regs := readRegs c.regs value present (c.stacks stack).head?, «stacks» := Function.update c.stacks stack (c.stacks stack).tail }

abbrev step {r s l : ℕ} (p : Program r s l) (c : Cfg r s l) : Option (Cfg r s l) :=
  c.pc.map fun label => execInstr (p.code label) c

abbrev initial {r s l : ℕ} (p : Program r s l) (input : List Bool) : Cfg r s l :=
  ⟨some p.entry, fun _ => false, fun stack => if stack = p.inputStack then input else []⟩

/-- A canonical output boundary, for the strong TM2 input/output convention. -/
abbrev terminal {r s l : ℕ} (p : Program r s l) (output : List Bool) : Cfg r s l :=
  ⟨none, fun _ => false, fun stack => if stack = p.outputStack then output else []⟩

abbrev Trace {r s l : ℕ} (p : Program r s l) := SubexponentialSAT.Computation.Trace (step p)
abbrev RunsIn {r s l : ℕ} (p : Program r s l) := SubexponentialSAT.Computation.RunsIn (step p)

@[simp] theorem step_none {r s l : ℕ} (p : Program r s l) (c : Cfg r s l)
    (h : c.pc = none) : step p c = none := by simp [step, h]

@[simp] theorem readRegs_present {r : ℕ} (regs : Fin r → Bool)
    (value present : Fin r) (top : Option Bool) :
    readRegs regs value present top present = top.isSome := by
  simp [readRegs]

end SubexponentialSAT.BitProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramLinking
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Finite program relocation and linking

Every linked block is an instruction table inside one finite program.  A block's
halt can be replaced by a jump to a caller-specified continuation.  The proofs
below transfer actual instruction traces, including that final instruction, and
preserve all ambient registers and stacks outside the block's assigned ports.

The finite sizes and maps are fixed when the linked program is constructed; they
do not inspect the unbounded input stacks.
-/

namespace SubexponentialSAT.ProgramLinking

open BitProgram

variable {r s l R S L : ℕ}

/-- Relocate all finite references, optionally replacing halt by a return jump. -/
def relocateInstr (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) :
    Instr r s l → Instr R S L
  | .halt => match returnPc with | none => .halt | some pc => .goto pc
  | .goto next => .goto (label next)
  | .set dst value next => .set (register dst) value (label next)
  | .copy dst src next => .copy (register dst) (register src) (label next)
  | .bnot dst src next => .bnot (register dst) (register src) (label next)
  | .band dst left right next =>
      .band (register dst) (register left) (register right) (label next)
  | .bor dst left right next =>
      .bor (register dst) (register left) (register right) (label next)
  | .bxor dst left right next =>
      .bxor (register dst) (register left) (register right) (label next)
  | .branch test yes no => .branch (register test) (label yes) (label no)
  | .push port src next => .push (stack port) (register src) (label next)
  | .peek port value present next =>
      .peek (stack port) (register value) (register present) (label next)
  | .pop port value present next =>
      .pop (stack port) (register value) (register present) (label next)

def relocatePc (label : Fin l → Fin L) (returnPc : Option (Fin L)) :
    Option (Fin l) → Option (Fin L)
  | none => returnPc
  | some pc => some (label pc)

/-- A mathematical embedding into the caller's frame.  The executable program
does not evaluate this function: it uses the finite relocated instruction table. -/
noncomputable def embedCfg (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (c : Cfg r s l) : Cfg R S L where
  pc := relocatePc label returnPc c.pc
  regs := Function.extend register c.regs frame.regs
  «stacks» := Function.extend stack c.stacks frame.stacks

@[simp] theorem extend_id {α γ : Type*} (g base : α → γ) :
    Function.extend id g base = g := by
  funext a
  exact Function.injective_id.extend_apply g base a

@[simp] theorem embedCfg_register (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (label : Fin l → Fin L)
    (returnPc : Option (Fin L)) (frame : Cfg R S L) (c : Cfg r s l)
    (hinj : Function.Injective register) (a : Fin r) :
    (embedCfg register stack label returnPc frame c).regs (register a) = c.regs a :=
  hinj.extend_apply _ _ _

@[simp] theorem embedCfg_stack (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (label : Fin l → Fin L)
    (returnPc : Option (Fin L)) (frame : Cfg R S L) (c : Cfg r s l)
    (hinj : Function.Injective stack) (a : Fin s) :
    (embedCfg register stack label returnPc frame c).stacks (stack a) = c.stacks a :=
  hinj.extend_apply _ _ _

/-- Code agreement is an ordinary equality of actual finite table entries. -/
abbrev CodeEmbedding (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) : Prop :=
  ∀ pc, q.code (label pc) = relocateInstr register stack label returnPc (p.code pc)

/-- Install a standalone program on a larger port set, keeping its labels. -/
abbrev liftProgram (p : Program r s l) (register : Fin r → Fin R)
    (stack : Fin s → Fin S) : Program R S l where
  inputStack := stack p.inputStack
  outputStack := stack p.outputStack
  entry := p.entry
  code := fun pc => relocateInstr register stack id none (p.code pc)

/-! ## Concrete disjoint linking -/

/-- Install two finite tables in disjoint label ranges.  The first block's halts
jump to the second block's entry; the second block's halts stop the program.
Register and stack assignments can share ports between the two blocks. -/
abbrev linkInto {r' s' m : ℕ} (p : Program r s l) (q : Program r' s' m)
    (registerP : Fin r → Fin R) (stackP : Fin s → Fin S)
    (registerQ : Fin r' → Fin R) (stackQ : Fin s' → Fin S) :
    Program R S (l + m) where
  inputStack := stackP p.inputStack
  outputStack := stackQ q.outputStack
  entry := Fin.castAdd m p.entry
  code := Fin.addCases
    (fun pc => relocateInstr registerP stackP (Fin.castAdd m)
      (some (Fin.natAdd l q.entry)) (p.code pc))
    (fun pc => relocateInstr registerQ stackQ (Fin.natAdd l) none (q.code pc))

/-- Only change the finite program counter, keeping all data verbatim. -/
abbrev relabelCfg (label : Fin l → Fin L) (returnPc : Option (Fin L))
    (c : Cfg r s l) : Cfg r s L where
  pc := relocatePc label returnPc c.pc
  regs := c.regs
  «stacks» := c.stacks

@[simp] theorem embedCfg_id (label : Fin l → Fin L) (returnPc : Option (Fin L))
    (frame : Cfg r s L) (c : Cfg r s l) :
    embedCfg id id label returnPc frame c = relabelCfg label returnPc c := by
  simp [embedCfg, relabelCfg]

/-- Start another finite table with the current register and stack contents. -/
abbrev enter {m : ℕ} (q : Program r s m) (c : Cfg r s l) : Cfg r s m where
  pc := some q.entry
  regs := c.regs
  «stacks» := c.stacks

/-- Sequential composition when both blocks already use the same port set. -/
abbrev link {m : ℕ} (p : Program r s l) (q : Program r s m) : Program r s (l + m) :=
  linkInto p q id id id id

@[simp] theorem link_initial {m : ℕ} (p : Program r s l) (q : Program r s m)
    (input : List Bool) :
    relabelCfg (Fin.castAdd m) (some (Fin.natAdd l q.entry)) (initial p input) =
      initial (link p q) input := rfl

@[simp] theorem link_terminal {m : ℕ} (p : Program r s l) (q : Program r s m)
    (output : List Bool) :
    relabelCfg (Fin.natAdd l) none (terminal q output) =
      terminal (link p q) output := rfl

end SubexponentialSAT.ProgramLinking

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StackRoutines
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed-alphabet stack routines

This module records stack-state transformations and proves instruction traces
for concrete programs over Boolean stacks. The number of symbols in a stack is
runtime data; no growing alphabet is used.
-/

namespace SubexponentialSAT.StackRoutines

universe u

abbrev Stacks (S : Type u) := S → List Bool

/-- Specification of emptying one stack. -/
abbrev clearStacks {S : Type u} [DecidableEq S] (src : S) (stk : Stacks S) : Stacks S :=
  Function.update stk src []

/-- Specification of popping a source onto a destination. -/
abbrev transferStacks {S : Type u} [DecidableEq S] (src dst : S)
    (stk : Stacks S) : Stacks S :=
  Function.update (Function.update stk src []) dst
    ((stk src).reverse ++ stk dst)

/-- Specification of popping a source onto each of two destinations. -/
def fanoutStacks {S : Type u} [DecidableEq S] (src dst₁ dst₂ : S)
    (stk : Stacks S) : Stacks S :=
  Function.update
    (Function.update (Function.update stk src []) dst₁
      ((stk src).reverse ++ stk dst₁))
    dst₂ ((stk src).reverse ++ stk dst₂)

/-- Specification of a preserving copy, with the copied word prefixed to `dst`. -/
abbrev copyStacks {S : Type u} [DecidableEq S] (src dst : S)
    (stk : Stacks S) : Stacks S :=
  Function.update stk dst (stk src ++ stk dst)

@[simp] theorem clearStacks_src {S : Type u} [DecidableEq S] (src : S) (stk : Stacks S) :
    clearStacks src stk src = [] := by simp [clearStacks]

@[simp] theorem transferStacks_src {S : Type u} [DecidableEq S] (src dst : S)
    (stk : Stacks S) (h : src ≠ dst) : transferStacks src dst stk src = [] := by
  simp [transferStacks, h]

@[simp] theorem transferStacks_dst {S : Type u} [DecidableEq S] (src dst : S)
    (stk : Stacks S) :
    transferStacks src dst stk dst = (stk src).reverse ++ stk dst := by
  simp [transferStacks]

@[simp] theorem copyStacks_dst {S : Type u} [DecidableEq S] (src dst : S)
    (stk : Stacks S) : copyStacks src dst stk dst = stk src ++ stk dst := by
  simp [copyStacks]

open BitProgram

/-- The exit state of the clear loop; only its read registers are clobbered. -/
def clearResult {r s l : ℕ} (exit : Fin l) (src : Fin s) (value present : Fin r)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) : Cfg r s l :=
  ⟨some exit, readRegs regs value present none, clearStacks src stk⟩

/-- A complete concrete three-label clear program. Label `2` is its halt. -/
abbrev clearProgram {r s : ℕ} (src : Fin s) (value present : Fin r) : Program r s 3 where
  inputStack := src
  outputStack := src
  entry := 0
  code := ![.pop src value present 1, .branch present 0 2, .halt]

def transferResult {r s l : ℕ} (exit : Fin l) (src dst : Fin s)
    (value present : Fin r) (regs : Fin r → Bool) (stk : Stacks (Fin s)) : Cfg r s l :=
  ⟨some exit, readRegs regs value present none, transferStacks src dst stk⟩

/-- A complete four-label transfer program; label `3` is its halt. -/
abbrev transferProgram {r s : ℕ} (src dst : Fin s) (value present : Fin r) : Program r s 4 where
  inputStack := src
  outputStack := dst
  entry := 0
  code := ![.pop src value present 1, .branch present 2 3, .push dst value 0, .halt]

def fanoutResult {r s l : ℕ} (exit : Fin l) (src dst₁ dst₂ : Fin s)
    (value present : Fin r) (regs : Fin r → Bool) (stk : Stacks (Fin s)) : Cfg r s l :=
  ⟨some exit, readRegs regs value present none, fanoutStacks src dst₁ dst₂ stk⟩

def copyResult {r s l : ℕ} (exit : Fin l) (src dst : Fin s)
    (value present : Fin r) (regs : Fin r → Bool) (stk : Stacks (Fin s)) : Cfg r s l :=
  ⟨some exit, readRegs regs value present none, copyStacks src dst stk⟩

/-- An eight-label program implementing preserving copy. Label `7` halts. -/
abbrev copyProgram {r s : ℕ} (src dst tmp : Fin s) (value present : Fin r) : Program r s 8 where
  inputStack := src
  outputStack := dst
  entry := 0
  code := ![.pop src value present 1, .branch present 2 3, .push tmp value 0,
    .pop tmp value present 4, .branch present 5 7, .push src value 6, .push dst value 3, .halt]

def reverseStacks {S : Type u} [DecidableEq S] (src : S) (stk : Stacks S) : Stacks S :=
  Function.update stk src (stk src).reverse

def reverseResult {r s l : ℕ} (exit : Fin l) (src : Fin s) (value present : Fin r)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) : Cfg r s l :=
  ⟨some exit, readRegs regs value present none, reverseStacks src stk⟩

/-- In-place reversal through two initially empty temporary stacks. The
program has ten fixed labels independently of the word length. -/
abbrev reverseProgram {r s : ℕ} (src tmp₁ tmp₂ : Fin s)
    (value present : Fin r) : Program r s 10 where
  inputStack := src
  outputStack := src
  entry := 0
  code := ![.pop src value present 1, .branch present 2 3, .push tmp₁ value 0,
    .pop tmp₁ value present 4, .branch present 5 6, .push tmp₂ value 3,
    .pop tmp₂ value present 7, .branch present 8 9, .push src value 6, .halt]

end SubexponentialSAT.StackRoutines

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_BinaryPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed-control programs for binary arithmetic

Operands, their widths, and moduli are data. None of the programs in this file
have a control-state set depending on an operand length or numeric parameter.
-/

namespace SubexponentialSAT.BinaryPrograms

open SubexponentialSAT.BinaryArithmetic
open SubexponentialSAT.Computation

/-- Carry generation using three gates after the shared input XOR. -/
def fastCarry (a b c : Bool) : Bool :=
  (a && b).xor ((a.xor b) && c)

namespace Add

abbrev Regs := Fin 8 → Bool
abbrev Config := SubexponentialSAT.BitProgram.Cfg 8 3 13

/-- A constant finite program: it never inspects the numeric value or length
of an operand. Registers 0..7 are carry,a,b,present-a,present-b,t,u,v. -/
def program : SubexponentialSAT.BitProgram.Program 8 3 13 where
  inputStack := 0
  outputStack := 2
  entry := 0
  code q := match q.val with
    | 0 => .pop 0 1 3 1
    | 1 => .pop 1 2 4 2
    | 2 => .branch 3 4 3
    | 3 => .branch 4 4 10
    | 4 => .bxor 5 1 2 5
    | 5 => .band 6 1 2 6
    | 6 => .band 7 5 0 7
    | 7 => .bxor 1 5 0 8
    | 8 => .bxor 0 6 7 9
    | 9 => .push 2 1 0
    | 10 => .branch 0 11 12
    | 11 => .push 2 0 12
    | _ => .halt

def stackState (xs ys out : List Bool) : Fin 3 → List Bool :=
  fun k => if k = 0 then xs else if k = 1 then ys else out

def cfg (pc : Option (Fin 13)) (r : Regs) (xs ys out : List Bool) : Config :=
  ⟨pc, r, stackState xs ys out⟩

@[simp] theorem stacks_zero (xs ys out : List Bool) : stackState xs ys out 0 = xs := rfl
@[simp] theorem stacks_one (xs ys out : List Bool) : stackState xs ys out 1 = ys := rfl
@[simp] theorem stacks_two (xs ys out : List Bool) : stackState xs ys out 2 = out := rfl

@[simp] theorem update_left (xs ys out next : List Bool) :
    Function.update (stackState xs ys out) 0 next = stackState next ys out := by
  funext k
  fin_cases k <;> simp [stackState]

@[simp] theorem update_right (xs ys out next : List Bool) :
    Function.update (stackState xs ys out) 1 next = stackState xs next out := by
  funext k
  fin_cases k <;> simp [stackState]

@[simp] theorem update_output (xs ys out next : List Bool) :
    Function.update (stackState xs ys out) 2 next = stackState xs ys next := by
  funext k
  fin_cases k <;> simp [stackState]

def readRegisters (r : Regs) (a b : Option Bool) : Regs :=
  SubexponentialSAT.BitProgram.readRegs (SubexponentialSAT.BitProgram.readRegs r 1 3 a) 2 4 b

def roundRegisters (r : Regs) (a b : Option Bool) : Regs :=
  let ra := readRegisters r a b
  let rt := Function.update ra 5 (ra 1 ^^ ra 2)
  let ru := Function.update rt 6 (rt 1 && rt 2)
  let rv := Function.update ru 7 (ru 5 && ru 0)
  let rs := Function.update rv 1 (rv 5 ^^ rv 0)
  Function.update rs 0 (rs 6 ^^ rs 7)

@[simp] theorem roundRegisters_carry (r : Regs) (a b : Option Bool) :
    roundRegisters r a b 0 = fastCarry (a.getD false) (b.getD false) (r 0) := by
  simp [roundRegisters, readRegisters, SubexponentialSAT.BitProgram.readRegs, fastCarry]

@[simp] theorem roundRegisters_sum (r : Regs) (a b : Option Bool) :
    roundRegisters r a b 1 = sumBit (a.getD false) (b.getD false) (r 0) := by
  simp [roundRegisters, readRegisters, SubexponentialSAT.BitProgram.readRegs, sumBit]

/-- The complete adder followed by an actual stack-transfer loop.  Its output
has the same little-endian orientation as its inputs. -/
def littleEndianProgram : SubexponentialSAT.BitProgram.Program 8 3 17 :=
  SubexponentialSAT.ProgramLinking.link program
    (SubexponentialSAT.StackRoutines.transferProgram (2 : Fin 3) 0 (1 : Fin 8) 3)

end Add

namespace Mul

/-- The accumulator specification matched by the fixed-control multiplier. -/
def accumulate : List Bool → List Bool → List Bool → List Bool
  | [], _, acc => acc
  | b :: bs, ys, acc =>
      accumulate bs (false :: ys) (if b then add acc ys else acc)

abbrev Regs := Fin 8 → Bool
abbrev Config := SubexponentialSAT.BitProgram.Cfg 8 6 32

/-- The six ports are multiplier, shifted multiplicand, accumulator, copy,
copy scratch, and reversed sum. Every instruction acts on Boolean data only. -/
def program : SubexponentialSAT.BitProgram.Program 8 6 32 where
  inputStack := 0
  outputStack := 2
  entry := 0
  code q := match q.val with
    | 0 => .pop 0 1 3 1
    | 1 => .branch 3 2 29
    | 2 => .branch 1 3 27
    | 3 => .pop 1 1 3 4
    | 4 => .branch 3 5 6
    | 5 => .push 4 1 3
    | 6 => .pop 4 1 3 7
    | 7 => .branch 3 8 10
    | 8 => .push 1 1 9
    | 9 => .push 3 1 6
    | 10 => .set 0 false 11
    | 11 => .pop 2 1 3 12
    | 12 => .pop 3 2 4 13
    | 13 => .branch 3 15 14
    | 14 => .branch 4 15 21
    | 15 => .bxor 5 1 2 16
    | 16 => .band 6 1 2 17
    | 17 => .band 7 5 0 18
    | 18 => .bxor 1 5 0 19
    | 19 => .bxor 0 6 7 20
    | 20 => .push 5 1 11
    | 21 => .branch 0 22 23
    | 22 => .push 5 0 23
    | 23 => .goto 24
    | 24 => .pop 5 1 3 25
    | 25 => .branch 3 26 27
    | 26 => .push 2 1 24
    | 27 => .set 1 false 28
    | 28 => .push 1 1 0
    | 29 => .pop 1 1 3 30
    | 30 => .branch 3 29 31
    | _ => .halt

def stackState (xs ys acc cp tmp rev : List Bool) : Fin 6 → List Bool :=
  ![xs, ys, acc, cp, tmp, rev]

@[simp] theorem stack_0 (xs ys acc cp tmp rev : List Bool) :
    stackState xs ys acc cp tmp rev 0 = xs := rfl
@[simp] theorem stack_1 (xs ys acc cp tmp rev : List Bool) :
    stackState xs ys acc cp tmp rev 1 = ys := rfl
@[simp] theorem stack_2 (xs ys acc cp tmp rev : List Bool) :
    stackState xs ys acc cp tmp rev 2 = acc := rfl
@[simp] theorem stack_3 (xs ys acc cp tmp rev : List Bool) :
    stackState xs ys acc cp tmp rev 3 = cp := rfl
@[simp] theorem stack_4 (xs ys acc cp tmp rev : List Bool) :
    stackState xs ys acc cp tmp rev 4 = tmp := rfl
@[simp] theorem stack_5 (xs ys acc cp tmp rev : List Bool) :
    stackState xs ys acc cp tmp rev 5 = rev := rfl

def cfg (pc : Option (Fin 32)) (r : Regs) (xs ys acc cp tmp rev : List Bool) : Config :=
  ⟨pc, r, stackState xs ys acc cp tmp rev⟩

def loopCfg (r : Regs) (xs ys acc : List Bool) : Config :=
  cfg (some 0) r xs ys acc [] [] []

@[simp] theorem update_0 (xs ys acc cp tmp rev next : List Bool) :
    Function.update (stackState xs ys acc cp tmp rev) 0 next =
      stackState next ys acc cp tmp rev := by
  funext k; fin_cases k <;> simp [stackState]

@[simp] theorem update_1 (xs ys acc cp tmp rev next : List Bool) :
    Function.update (stackState xs ys acc cp tmp rev) 1 next =
      stackState xs next acc cp tmp rev := by
  funext k; fin_cases k <;> simp [stackState]

@[simp] theorem update_2 (xs ys acc cp tmp rev next : List Bool) :
    Function.update (stackState xs ys acc cp tmp rev) 2 next =
      stackState xs ys next cp tmp rev := by
  funext k; fin_cases k <;> simp [stackState]

@[simp] theorem update_3 (xs ys acc cp tmp rev next : List Bool) :
    Function.update (stackState xs ys acc cp tmp rev) 3 next =
      stackState xs ys acc next tmp rev := by
  funext k; fin_cases k <;> simp [stackState]

@[simp] theorem update_4 (xs ys acc cp tmp rev next : List Bool) :
    Function.update (stackState xs ys acc cp tmp rev) 4 next =
      stackState xs ys acc cp next rev := by
  funext k; fin_cases k <;> simp [stackState]

@[simp] theorem update_5 (xs ys acc cp tmp rev next : List Bool) :
    Function.update (stackState xs ys acc cp tmp rev) 5 next =
      stackState xs ys acc cp tmp next := by
  funext k; fin_cases k <;> simp [stackState]

def addStack (k : Fin 3) : Fin 6 := ![2, 3, 5] k
def addLabel (k : Fin 13) : Fin 32 := ⟨k.val + 11, by omega⟩

end Mul

end SubexponentialSAT.BinaryPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StructuredProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Structured programs compiled to finite bit instruction tables

The syntax has no unbounded natural-number registers or semantic-function
instructions. All data operations are the concrete Boolean-register and stack
instructions of BitProgram. Loops inspect a Boolean register, and changing data
never changes the finite generated instruction table.
-/

namespace SubexponentialSAT.StructuredProgram

open SubexponentialSAT.BitProgram

/-- Data separate from the finite program counter. -/
structure State (r s : ℕ) where
  regs : Fin r → Bool
  «stacks» : Fin s → List Bool

namespace State

abbrev withPC {r s l : ℕ} (d : State r s) (pc : Option (Fin l)) : Cfg r s l :=
  ⟨pc, d.regs, d.stacks⟩

def ofCfg {r s l : ℕ} (c : Cfg r s l) : State r s := ⟨c.regs, c.stacks⟩

@[simp] theorem ofCfg_withPC {r s l : ℕ} (d : State r s) (pc : Option (Fin l)) :
    ofCfg (d.withPC pc) = d := rfl

end State

/-- Every atom is a single existing instruction with its continuation omitted. -/
inductive Atom (r s : ℕ) where
  | set (dst : Fin r) (value : Bool)
  | copy (dst src : Fin r)
  | bnot (dst src : Fin r)
  | band (dst left right : Fin r)
  | bor (dst left right : Fin r)
  | bxor (dst left right : Fin r)
  | push (stack : Fin s) (src : Fin r)
  | peek (stack : Fin s) (value present : Fin r)
  | pop (stack : Fin s) (value present : Fin r)
  deriving DecidableEq, Fintype

namespace Atom

def instr {r s l : ℕ} (a : Atom r s) (next : Fin l) : Instr r s l :=
  match a with
  | .set dst value => .set dst value next
  | .copy dst src => .copy dst src next
  | .bnot dst src => .bnot dst src next
  | .band dst left right => .band dst left right next
  | .bor dst left right => .bor dst left right next
  | .bxor dst left right => .bxor dst left right next
  | .push stack src => .push stack src next
  | .peek stack value present => .peek stack value present next
  | .pop stack value present => .pop stack value present next

/-- Atom evaluation uses the existing instruction evaluator itself. -/
def eval {r s : ℕ} (a : Atom r s) (d : State r s) : State r s :=
  State.ofCfg (execInstr (a.instr (0 : Fin 1)) (d.withPC none))

end Atom

inductive Cmd (r s : ℕ) where
  | skip
  | atom (a : Atom r s)
  | seq (first second : Cmd r s)
  | ite (test : Fin r) (yes no : Cmd r s)
  | while (test : Fin r) (body : Cmd r s)

/-- Finite executions count exactly the atom and Boolean-test instructions. -/
inductive Eval {r s : ℕ} : Cmd r s → ℕ → State r s → State r s → Prop
  | skip (d) : Eval .skip 0 d d
  | atom (a) (d) : Eval (.atom a) 1 d (a.eval d)
  | seq {first second n m a b c} : Eval first n a b → Eval second m b c →
      Eval (.seq first second) (n + m) a c
  | ite_true {test yes no n a b} : a.regs test = true → Eval yes n a b →
      Eval (.ite test yes no) (n + 1) a b
  | ite_false {test yes no n a b} : a.regs test = false → Eval no n a b →
      Eval (.ite test yes no) (n + 1) a b
  | while_false {test body a} : a.regs test = false → Eval (.while test body) 1 a a
  | while_true {test body n m a b c} : a.regs test = true → Eval body n a b →
      Eval (.while test body) m b c → Eval (.while test body) (n + m + 1) a c

/-- One static site per atom or guard; sequencing introduces no instruction. -/
abbrev Site {r s : ℕ} : Cmd r s → Type
  | .skip => Empty
  | .atom _ => Unit
  | .seq first second => Site first ⊕ Site second
  | .ite _ yes no => Option (Site yes ⊕ Site no)
  | .while _ body => Option (Site body)

instance siteFintype {r s : ℕ} : (c : Cmd r s) → Fintype (Site c)
  | .skip => inferInstanceAs (Fintype Empty)
  | .atom _ => inferInstanceAs (Fintype Unit)
  | .seq first second => by
      letI := siteFintype first
      letI := siteFintype second
      exact inferInstanceAs (Fintype (Site first ⊕ Site second))
  | .ite _ yes no => by
      letI := siteFintype yes
      letI := siteFintype no
      exact inferInstanceAs (Fintype (Option (Site yes ⊕ Site no)))
  | .while _ body => by
      letI := siteFintype body
      exact inferInstanceAs (Fintype (Option (Site body)))

/-- Entry address when the command's continuation is a given address. -/
abbrev entry {r s l : ℕ} (c : Cmd r s) (embed : Site c → Fin l) (exit : Fin l) : Fin l :=
  match c with
  | .skip => exit
  | .atom _ => embed ()
  | .seq first second =>
      entry first (embed ∘ Sum.inl) (entry second (embed ∘ Sum.inr) exit)
  | .ite _ _ _ => embed none
  | .while _ _ => embed none

/-- Actual instruction at each static site. While bodies return to their guard. -/
abbrev code {r s l : ℕ} (c : Cmd r s) (embed : Site c → Fin l) (exit : Fin l) :
    Site c → Instr r s l :=
  match c with
  | .skip => fun q => nomatch q
  | .atom a => fun _ => a.instr exit
  | .seq first second => fun q => match q with
      | .inl x => code first (embed ∘ Sum.inl) (entry second (embed ∘ Sum.inr) exit) x
      | .inr x => code second (embed ∘ Sum.inr) exit x
  | .ite test yes no => fun q => match q with
      | none => .branch test (entry yes (fun x => embed (some (.inl x))) exit)
          (entry no (fun x => embed (some (.inr x))) exit)
      | some (.inl x) => code yes (fun x => embed (some (.inl x))) exit x
      | some (.inr x) => code no (fun x => embed (some (.inr x))) exit x
  | .while test body => fun q => match q with
      | none => .branch test (entry body (embed ∘ some) (embed none)) exit
      | some x => code body (embed ∘ some) (embed none) x

/-- Syntactic control size, independent of all runtime stack lengths. -/
abbrev size {r s : ℕ} : Cmd r s → ℕ
  | .skip => 0
  | .atom _ => 1
  | .seq first second => size first + size second
  | .ite _ yes no => size yes + size no + 1
  | .while _ body => size body + 1

/-- An explicit computable enumeration of control sites; no finite-choice
oracle is used to construct the generated instruction table. -/
abbrev siteEquiv {r s : ℕ} : (c : Cmd r s) → Site c ≃ Fin (size c)
  | .skip => finZeroEquiv.symm
  | .atom _ => finOneEquiv.symm
  | .seq first second =>
      ((siteEquiv first).sumCongr (siteEquiv second)).trans finSumFinEquiv
  | .ite _ yes no =>
      (((siteEquiv yes).sumCongr (siteEquiv no)).trans finSumFinEquiv).optionCongr.trans
        (finSuccEquiv _).symm
  | .while _ body => (siteEquiv body).optionCongr.trans (finSuccEquiv _).symm

/-- Canonical stack input/output data, including all cleared work registers. -/
abbrev ioState {r s : ℕ} (stack : Fin s) (word : List Bool) : State r s :=
  ⟨fun _ => false, fun i => if i = stack then word else []⟩

end SubexponentialSAT.StructuredProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StructuredCalls
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Structured invocation of existing finite bit programs

A call contains a fixed finite instruction table. Its execution premise is an
actual trace of that table, rather than a semantic or cost oracle. Compilation
relocates all its instructions and replaces each halt by a return jump. Thus
arbitrary cyclic subroutines can occur inside structured loops without manually
assigning global labels.
-/

namespace SubexponentialSAT.StructuredCalls

open SubexponentialSAT.BitProgram

abbrev State := StructuredProgram.State

inductive Cmd (r s : ℕ) where
  | base (c : StructuredProgram.Cmd r s)
  | call {labels : ℕ} (program : Program r s labels)
  | seq (first second : Cmd r s)
  | ite (test : Fin r) (yes no : Cmd r s)
  | while (test : Fin r) (body : Cmd r s)

/-- A call's cost is its actual instruction-trace length, including the source
halt which becomes the compiled return jump. -/
inductive Eval {r s : ℕ} : Cmd r s → ℕ → State r s → State r s → Prop
  | base {c n a b} : StructuredProgram.Eval c n a b → Eval (.base c) n a b
  | call {labels} (p : Program r s labels) {n a b} :
      Trace p n (a.withPC (some p.entry)) (b.withPC none) → Eval (.call p) n a b
  | seq {first second n m a b c} : Eval first n a b → Eval second m b c →
      Eval (.seq first second) (n + m) a c
  | ite_true {test yes no n a b} : a.regs test = true → Eval yes n a b →
      Eval (.ite test yes no) (n + 1) a b
  | ite_false {test yes no n a b} : a.regs test = false → Eval no n a b →
      Eval (.ite test yes no) (n + 1) a b
  | while_false {test body a} : a.regs test = false → Eval (.while test body) 1 a a
  | while_true {test body n m a b c} : a.regs test = true → Eval body n a b →
      Eval (.while test body) m b c → Eval (.while test body) (n + m + 1) a c

abbrev Site {r s : ℕ} : Cmd r s → Type
  | .base c => StructuredProgram.Site c
  | @Cmd.call _ _ labels _ => Fin labels
  | .seq first second => Site first ⊕ Site second
  | .ite _ yes no => Option (Site yes ⊕ Site no)
  | .while _ body => Option (Site body)

abbrev size {r s : ℕ} : Cmd r s → ℕ
  | .base c => StructuredProgram.size c
  | @Cmd.call _ _ labels _ => labels
  | .seq first second => size first + size second
  | .ite _ yes no => size yes + size no + 1
  | .while _ body => size body + 1

/-- Finite control enumeration is computed directly from the fixed syntax. -/
abbrev siteEquiv {r s : ℕ} : (c : Cmd r s) → Site c ≃ Fin (size c)
  | .base c => StructuredProgram.siteEquiv c
  | .call _ => Equiv.refl _
  | .seq first second =>
      ((siteEquiv first).sumCongr (siteEquiv second)).trans finSumFinEquiv
  | .ite _ yes no =>
      (((siteEquiv yes).sumCongr (siteEquiv no)).trans finSumFinEquiv).optionCongr.trans
        (finSuccEquiv _).symm
  | .while _ body => (siteEquiv body).optionCongr.trans (finSuccEquiv _).symm

abbrev entry {r s l : ℕ} (c : Cmd r s) (embed : Site c → Fin l) (exit : Fin l) : Fin l :=
  match c with
  | .base c => StructuredProgram.entry c embed exit
  | .call p => embed p.entry
  | .seq first second =>
      entry first (embed ∘ Sum.inl) (entry second (embed ∘ Sum.inr) exit)
  | .ite _ _ _ => embed none
  | .while _ _ => embed none

/-- Calls use the proved concrete instruction relocation, including every
internal branch and each return instruction. -/
abbrev code {r s l : ℕ} (c : Cmd r s) (embed : Site c → Fin l) (exit : Fin l) :
    Site c → Instr r s l :=
  match c with
  | .base c => StructuredProgram.code c embed exit
  | .call p => fun q => ProgramLinking.relocateInstr id id embed (some exit) (p.code q)
  | .seq first second => fun q => match q with
      | .inl x => code first (embed ∘ Sum.inl) (entry second (embed ∘ Sum.inr) exit) x
      | .inr x => code second (embed ∘ Sum.inr) exit x
  | .ite test yes no => fun q => match q with
      | none => .branch test (entry yes (fun x => embed (some (.inl x))) exit)
          (entry no (fun x => embed (some (.inr x))) exit)
      | some (.inl x) => code yes (fun x => embed (some (.inl x))) exit x
      | some (.inr x) => code no (fun x => embed (some (.inr x))) exit x
  | .while test body => fun q => match q with
      | none => .branch test (entry body (embed ∘ some) (embed none)) exit
      | some x => code body (embed ∘ some) (embed none) x

abbrev labelEquiv {r s : ℕ} (c : Cmd r s) : Option (Site c) ≃ Fin (size c + 1) :=
  (siteEquiv c).optionCongr.trans (finSuccEquiv _).symm

abbrev siteAddress {r s : ℕ} (c : Cmd r s) (q : Site c) : Fin (size c + 1) :=
  labelEquiv c (some q)

abbrev exitAddress {r s : ℕ} (c : Cmd r s) : Fin (size c + 1) := labelEquiv c none

/-- The full finite instruction table is computably generated from the fixed
syntax and finite subroutine tables. No runtime stack data is inspected. -/
def compiled {r s : ℕ} (c : Cmd r s) (inputStack outputStack : Fin s) :
    Program r s (size c + 1) where
  inputStack := inputStack
  outputStack := outputStack
  entry := entry c (siteAddress c) (exitAddress c)
  code label := match (labelEquiv c).symm label with
    | none => .halt
    | some q => code c (siteAddress c) (exitAddress c) q

@[simp] theorem compiled_site {r s : ℕ} (c : Cmd r s)
    (inputStack outputStack : Fin s) (q : Site c) :
    (compiled c inputStack outputStack).code (siteAddress c q) =
      code c (siteAddress c) (exitAddress c) q := by
  change (match ((siteEquiv c).optionCongr).symm
      (((siteEquiv c).optionCongr) (some q)) with
    | none => Instr.halt
    | some q => code c (siteAddress c) (exitAddress c) q) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem compiled_exit {r s : ℕ} (c : Cmd r s)
    (inputStack outputStack : Fin s) :
    (compiled c inputStack outputStack).code (exitAddress c) = Instr.halt := by
  change (match ((siteEquiv c).optionCongr).symm
      (((siteEquiv c).optionCongr) none) with
    | none => Instr.halt
    | some q => code c (siteAddress c) (exitAddress c) q) = _
  rw [Equiv.symm_apply_apply]

/-- Mathematical data embedding for a subroutine's assigned ports. The finite
compiled instructions use the port maps directly; they never execute this
Function.extend expression. -/
noncomputable def embedState {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s) : State R S :=
  ⟨Function.extend register d.regs frame.regs, Function.extend stack d.stacks frame.stacks⟩

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ListRegisterProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Unbounded Boolean-list registers implemented by finite programs

Logical words are Boolean stacks.  Three fixed scratch stacks suffice for
alias-safe word assignment, prefixing, and appending; all are restored empty.
The programs below contain only the existing finite Boolean/stack instructions.
Every stated cost is proved by an actual execution trace.
-/

namespace SubexponentialSAT.ListRegisterProgram

open BitProgram StackRoutines ProgramLinking

/-- A complete execution retaining an arbitrary surrounding data store. -/
abbrev Run {r s l : ℕ} (p : Program r s l) (n : ℕ)
    (regs : Fin r → Bool) (stk : Stacks (Fin s))
    (regs' : Fin r → Bool) (stk' : Stacks (Fin s)) : Prop :=
  Trace p n ⟨some p.entry, regs, stk⟩ ⟨none, regs', stk'⟩

end SubexponentialSAT.ListRegisterProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ArithmeticCalls
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Source-preserving arithmetic calls on fixed Boolean-stack ports

Operands are copied into distinct work ports before the actual finite adder or
multiplier runs. The source ports may coincide. The only final stack change is
the output word; every work port is restored to its incoming empty state.
-/

namespace SubexponentialSAT.ArithmeticCalls

open BitProgram StructuredCalls

structure Ports (S : ℕ) where
  left : Fin S
  right : Fin S
  out : Fin S
  work : Fin 5 ↪ Fin S
  out_ne_left : out ≠ left
  out_ne_right : out ≠ right
  work_ne_left : ∀ i, work i ≠ left
  work_ne_right : ∀ i, work i ≠ right
  work_ne_out : ∀ i, work i ≠ out

abbrev Data (S : ℕ) := StructuredProgram.State 8 S

def Valid {S : ℕ} (p : Ports S) (d : Data S) : Prop :=
  d.stacks p.out = [] ∧ ∀ i, d.stacks (p.work i) = []

@[simp] theorem left_ne_work {S : ℕ} (p : Ports S) (i : Fin 5) :
    p.left ≠ p.work i := (p.work_ne_left i).symm
@[simp] theorem right_ne_work {S : ℕ} (p : Ports S) (i : Fin 5) :
    p.right ≠ p.work i := (p.work_ne_right i).symm
@[simp] theorem out_ne_work {S : ℕ} (p : Ports S) (i : Fin 5) :
    p.out ≠ p.work i := (p.work_ne_out i).symm

abbrev copyAt {S : ℕ} (source target scratch : Fin S) : Cmd 8 S :=
  .call (StackRoutines.copyProgram source target scratch 0 1)

def afterCopy {S : ℕ} (source target : Fin S) (d : Data S) : Data S :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks target (d.stacks source)⟩

def mulPorts {S : ℕ} (p : Ports S) : Fin 6 → Fin S :=
  ![p.work 0, p.work 1, p.out, p.work 2, p.work 3, p.work 4]

def addPorts {S : ℕ} (p : Ports S) : Fin 3 → Fin S :=
  ![p.out, p.work 1, p.work 2]

abbrev multiplyRaw {S : ℕ} (p : Ports S) : Cmd 8 S :=
  .call (ProgramLinking.liftProgram BinaryPrograms.Mul.program id (mulPorts p))

abbrev addRaw {S : ℕ} (p : Ports S) : Cmd 8 S :=
  .call (ProgramLinking.liftProgram BinaryPrograms.Add.littleEndianProgram id (addPorts p))

abbrev multiplyAt {S : ℕ} (p : Ports S) : Cmd 8 S :=
  .seq (copyAt p.left (p.work 0) (p.work 3))
    (.seq (copyAt p.right (p.work 1) (p.work 3)) (multiplyRaw p))

abbrev addAt {S : ℕ} (p : Ports S) : Cmd 8 S :=
  .seq (copyAt p.left p.out (p.work 3))
    (.seq (copyAt p.right (p.work 1) (p.work 3))
      (.seq (.base (.atom (.set 0 false))) (addRaw p)))

def mulReady {S : ℕ} (p : Ports S) (d : Data S) : Data S :=
  ⟨readRegs d.regs 0 1 none,
    Function.update (Function.update d.stacks (p.work 0) (d.stacks p.left))
      (p.work 1) (d.stacks p.right)⟩

def addReady {S : ℕ} (p : Ports S) (d : Data S) : Data S :=
  ⟨readRegs d.regs 0 1 none,
    Function.update (Function.update d.stacks p.out (d.stacks p.left))
      (p.work 1) (d.stacks p.right)⟩

end SubexponentialSAT.ArithmeticCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ArithmeticExpressionSupport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

namespace SubexponentialSAT.ArithmeticExpressionSupport

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

abbrev Data (S : ℕ) := State 8 S

abbrev atom {S : ℕ} (a : StructuredProgram.Atom 8 S) : Cmd 8 S := .base (.atom a)

abbrev clearCmd {S : ℕ} (port : Fin S) : Cmd 8 S :=
  .call (StackRoutines.clearProgram port 0 1)

/-- The word is part of the fixed program, rather than a runtime arithmetic operation. -/
def pushWord {S : ℕ} (dst : Fin S) : List Bool → Cmd 8 S
  | [] => .base .skip
  | b :: bs => .seq (pushWord dst bs) (.seq (atom (.set 0 b)) (atom (.push dst 0)))

end SubexponentialSAT.ArithmeticExpressionSupport

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_BitProgramSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Data-size bounds for the concrete Boolean-stack machine. A single
instruction can allocate at most one new bit. These bounds concern the actual
configurations on measured traces, not an auxiliary cost annotation. -/

namespace SubexponentialSAT.BitProgram

open scoped BigOperators

def stackBits {s : ℕ} (stk : Fin s → List Bool) : ℕ :=
  ∑ k, (stk k).length

def dataBits {r s l : ℕ} (c : Cfg r s l) : ℕ := stackBits c.stacks

@[simp] theorem initial_dataBits {r s l : ℕ} (p : Program r s l) (input : List Bool) :
    dataBits (initial p input) = input.length := by
  simp only [dataBits, stackBits ]
  have lengths (k : Fin s) : (if k = p.inputStack then input else []).length =
      if k = p.inputStack then input.length else 0 := by split_ifs <;> rfl
  simp_rw [lengths]
  simp

end SubexponentialSAT.BitProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_BranchTree
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Counting binary branch-tree paths

False labels an A edge and true labels a B edge. A word is encoded injectively
by its length and the finite set of positions occupied by B. This proves the
finite counting step in Appendix A.3 without any analytic hypotheses.
-/

namespace SubexponentialSAT.BranchTree

open Finset
open scoped BigOperators

/-- The zero-based positions of B edges in an actual binary path. -/
def bPositions (p : List Bool) : Finset ℕ :=
  (range p.length).filter fun i => p[i]? = some true

@[simp] theorem mem_bPositions (p : List Bool) (i : ℕ) :
    i ∈ bPositions p ↔ i < p.length ∧ p[i]? = some true := by
  simp [bPositions]

/-- The concrete code used in the manuscript. -/
def pathCode (p : List Bool) : ℕ × Finset ℕ := (p.length, bPositions p)

/-- All possible B-position sets of size at most R in a D-position ambient set. -/
def positionSets (D R : ℕ) : Finset (Finset ℕ) :=
  (range (R + 1)).biUnion fun r => (range D).powersetCard r

/-- A finite rooted binary tree, with A as its left edge and B as its right edge. -/
inductive Tree where
  | leaf : Tree
  | branch : Tree → Tree → Tree

/-- All root-to-node paths, including the empty path to the root. -/
def Tree.paths : Tree → Finset (List Bool)
  | .leaf => {[]}
  | .branch A B => insert []
      ((A.paths.image (List.cons false)) ∪ (B.paths.image (List.cons true)))

/-- The number of actual nodes of this finite tree. -/
def Tree.nodeCount : Tree → ℕ
  | .leaf => 1
  | .branch A B => 1 + A.nodeCount + B.nodeCount

@[simp] theorem Tree.card_paths (t : Tree) : t.paths.card = t.nodeCount := by
  induction t with
  | leaf => simp [Tree.paths, Tree.nodeCount]
  | branch A B ihA ihB =>
    have hd : Disjoint (A.paths.image (List.cons false))
        (B.paths.image (List.cons true)) := by
      apply disjoint_left.mpr
      intro p hpA hpB
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hpA
      obtain ⟨b, hb, he⟩ := mem_image.mp hpB
      cases he
    have hAinj : Function.Injective (List.cons false : List Bool → List Bool) := by
      intro a b h
      exact List.cons.inj h |>.2
    have hBinj : Function.Injective (List.cons true : List Bool → List Bool) := by
      intro a b h
      exact List.cons.inj h |>.2
    simp only [Tree.paths, Tree.nodeCount]
    rw [Finset.card_insert_of_notMem (by simp), card_union_of_disjoint hd,
      card_image_of_injective _ hAinj, card_image_of_injective _ hBinj, ihA, ihB]
    omega

end SubexponentialSAT.BranchTree

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramEncoding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Shared record representation for executable programs

A scalar is stored as a Boolean payload (little-endian bits for natural
numbers; the scalar module specifies any fixed padding). A record list uses
the existing `Encoding.encodeList id`: false terminates the list; true starts
an escaped frame. Matrices and other fixed-depth schemas nest this same
representation. These are executable decoders and exact size identities,
not assertions that a machine has run them.
-/

namespace SubexponentialSAT.ProgramEncoding

abbrev Records := List (List Bool)

abbrev encodeRecords (records : Records) : List Bool :=
  Encoding.encodeList id records

/-- Explicitly bounded recursive decoder. Every record consumes a leading
tag, so input length plus one is sufficient fuel. -/
def readRecordsAux : ℕ → List Bool → Option (Records × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest => do
      let (payload, afterPayload) ← Encoding.readFrame rest
      let (records, tail) ← readRecordsAux fuel afterPayload
      pure (payload :: records, tail)

def readRecords (input : List Bool) : Option (Records × List Bool) :=
  readRecordsAux (input.length + 1) input

theorem readRecordsAux_encodeList_append (records : Records) (rest : List Bool)
    (fuel : ℕ) (hfuel : records.length < fuel) :
    readRecordsAux fuel (encodeRecords records ++ rest) = some (records, rest) := by
  induction records generalizing fuel with
  | nil =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel => rfl
  | cons payload records ih =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have htail : records.length < fuel := by simp only [List.length_cons] at hfuel; omega
          simp only [encodeRecords, Encoding.encodeList, List.cons_append,
            List.append_assoc, readRecordsAux, Encoding.readFrame_frame_append, id_eq]
          change (readRecordsAux fuel (encodeRecords records ++ rest)).bind
            (fun result => some (payload :: result.1, result.2)) =
              some (payload :: records, rest)
          rw [ih fuel htail]
          rfl

theorem encodeRecords_length (records : Records) :
    (encodeRecords records).length =
      2 * (records.map List.length).sum + 2 * records.length + 1 := by
  induction records with
  | nil => rfl
  | cons payload records ih =>
      change (Encoding.encodeList id (payload :: records)).length = _
      rw [Encoding.length_encodeList_cons]
      change 2 * payload.length + 2 + (encodeRecords records).length = _
      rw [ih]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem readRecords_encodeList_append (records : Records) (rest : List Bool) :
    readRecords (encodeRecords records ++ rest) = some (records, rest) := by
  apply readRecordsAux_encodeList_append
  rw [List.length_append, encodeRecords_length]
  omega

@[simp] theorem readRecords_encodeRecords (records : Records) :
    readRecords (encodeRecords records) = some (records, []) := by
  simpa using readRecords_encodeList_append records []

theorem frame_input_shape : (input payload rest : List Bool) →
    Encoding.readFrame input = some (payload, rest) →
      input = Encoding.frame payload ++ rest
  | [], payload, rest, h => by simp [Encoding.readFrame] at h
  | false :: input, payload, rest, h => by
      have hp : ([], input) = (payload, rest) := Option.some.inj (by
        simpa [Encoding.readFrame] using h)
      obtain ⟨hb, hr⟩ := Prod.mk.inj hp
      subst payload
      subst rest
      rfl
  | true :: [], payload, rest, h => by simp [Encoding.readFrame] at h
  | true :: bit :: input, payload, rest, h => by
      cases hr : Encoding.readFrame input with
      | none => simp [Encoding.readFrame, hr] at h
      | some result =>
          rcases result with ⟨more, tail⟩
          have hp : (bit :: more, tail) = (payload, rest) := Option.some.inj (by
            simpa [Encoding.readFrame, hr] using h)
          obtain ⟨hb, ht⟩ := Prod.mk.inj hp
          subst payload
          subst rest
          have hi := frame_input_shape input more tail hr
          simpa [Encoding.frame] using congrArg (fun xs => true :: bit :: xs) hi

/-- Successful decoding determines exactly the consumed prefix. -/
theorem readRecordsAux_sound {fuel : ℕ} {input rest : List Bool} {records : Records}
    (h : readRecordsAux fuel input = some (records, rest)) :
    input = encodeRecords records ++ rest := by
  induction fuel generalizing input rest records with
  | zero => simp [readRecordsAux] at h
  | succ fuel ih =>
      cases input with
      | nil => simp [readRecordsAux] at h
      | cons tag input =>
          cases tag with
          | false =>
              have hp : ([], input) = (records, rest) := Option.some.inj h
              obtain ⟨hr, ht⟩ := Prod.mk.inj hp
              subst records
              subst rest
              rfl
          | true =>
              cases hp : Encoding.readFrame input with
              | none => simp [readRecordsAux, hp] at h
              | some result =>
                  rcases result with ⟨payload, afterPayload⟩
                  cases hm : readRecordsAux fuel afterPayload with
                  | none => simp [readRecordsAux, hp, hm] at h
                  | some result =>
                      rcases result with ⟨more, tail⟩
                      have hr' : (payload :: more, tail) = (records, rest) :=
                        Option.some.inj (by simpa [readRecordsAux, hp, hm] using h)
                      obtain ⟨heq, hrest⟩ := Prod.mk.inj hr'
                      subst records
                      subst rest
                      have hframe := frame_input_shape input payload afterPayload hp
                      have htail := ih hm
                      simp [hframe, htail, encodeRecords, Encoding.encodeList, List.append_assoc]

theorem readRecords_sound {input rest : List Bool} {records : Records}
    (h : readRecords input = some (records, rest)) :
    input = encodeRecords records ++ rest :=
  readRecordsAux_sound h

end SubexponentialSAT.ProgramEncoding

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_CoreMaskProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Applying a runtime mask to an encoded clause

The mask and clause occupy separate Boolean stacks.  Selection consumes one
mask bit per literal, treating a missing bit as false and leaving excess mask
bits unread.  Payloads are copied as framed bit strings without interpreting
their contents.
-/

namespace SubexponentialSAT.CoreMaskProgram

open SubexponentialSAT.BitProgram
open SubexponentialSAT.StructuredProgram

abbrev Data := StructuredProgram.State 4 4
abbrev Code := StructuredCalls.Cmd 4 4

def select : List Bool → List (List Bool) → List (List Bool)
  | _, [] => []
  | mask, item :: rest =>
      if mask.headD false then item :: select mask.tail rest else select mask.tail rest

def framePrefix : List Bool → List Bool
  | [] => []
  | b :: bs => true :: b :: framePrefix bs

def recordPrefix : List (List Bool) → List Bool
  | [] => []
  | item :: rest => true :: (Encoding.frame item ++ recordPrefix rest)

def regs (tag present keep bit : Bool) : Fin 4 → Bool := ![tag, present, keep, bit]
def stackData (source mask accum output : List Bool) : Fin 4 → List Bool :=
  ![source, mask, accum, output]
def state (tag present keep bit : Bool) (source mask accum output : List Bool) : Data :=
  ⟨regs tag present keep bit, stackData source mask accum output⟩

@[simp] theorem stackData_zero (s m a o : List Bool) : stackData s m a o 0 = s := rfl
@[simp] theorem stackData_one (s m a o : List Bool) : stackData s m a o 1 = m := rfl
@[simp] theorem stackData_two (s m a o : List Bool) : stackData s m a o 2 = a := rfl
@[simp] theorem stackData_three (s m a o : List Bool) : stackData s m a o 3 = o := rfl

@[simp] theorem update_regs_zero (t p k b x : Bool) :
    Function.update (regs t p k b) 0 x = regs x p k b := by
  funext j; fin_cases j <;> simp [regs]
@[simp] theorem update_regs_one (t p k b x : Bool) :
    Function.update (regs t p k b) 1 x = regs t x k b := by
  funext j; fin_cases j <;> simp [regs]
@[simp] theorem update_regs_two (t p k b x : Bool) :
    Function.update (regs t p k b) 2 x = regs t p x b := by
  funext j; fin_cases j <;> simp [regs]
@[simp] theorem update_regs_three (t p k b x : Bool) :
    Function.update (regs t p k b) 3 x = regs t p k x := by
  funext j; fin_cases j <;> simp [regs]

@[simp] theorem update_stacks_zero (s m a o x : List Bool) :
    Function.update (stackData s m a o) 0 x = stackData x m a o := by
  funext j; fin_cases j <;> simp [stackData]
@[simp] theorem update_stacks_one (s m a o x : List Bool) :
    Function.update (stackData s m a o) 1 x = stackData s x a o := by
  funext j; fin_cases j <;> simp [stackData]
@[simp] theorem update_stacks_two (s m a o x : List Bool) :
    Function.update (stackData s m a o) 2 x = stackData s m x o := by
  funext j; fin_cases j <;> simp [stackData]
@[simp] theorem update_stacks_three (s m a o x : List Bool) :
    Function.update (stackData s m a o) 3 x = stackData s m a x := by
  funext j; fin_cases j <;> simp [stackData]

def atom (a : StructuredProgram.Atom 4 4) : Code := .base (.atom a)
def popTag : Code := atom (.pop 0 0 1)
def popBit : Code := atom (.pop 0 3 1)
def popMask : Code := atom (.pop 1 2 1)
def emit (r : Fin 4) : Code := .ite 2 (atom (.push 2 r)) (.base .skip)
def emitCost (keep : Bool) : ℕ := if keep then 2 else 1

def frameBody : Code := .seq (emit 0) (.seq popBit (.seq (emit 3) popTag))
def frameLoop : Code := .while 0 frameBody
def scanFrame : Code := .seq popTag (.seq frameLoop (emit 0))

def frameReady (bits tail mask accum output : List Bool) (keep bit : Bool) : Data :=
  match bits with
  | [] => state false true keep bit tail mask accum output
  | b :: bs => state true true keep bit (b :: (Encoding.frame bs ++ tail)) mask accum output

def recordBody : Code := .seq popMask (.seq (emit 0) (.seq scanFrame popTag))
def recordLoop : Code := .while 0 recordBody
def scanRecords : Code := .seq popTag recordLoop

def recordReady (records : List (List Bool)) (suffix mask accum output : List Bool)
    (keep bit : Bool) : Data :=
  match records with
  | [] => state false true keep bit suffix mask accum output
  | item :: rest => state true true keep bit
      (Encoding.frame item ++ (Encoding.encodeList id rest ++ suffix)) mask accum output

def recordCost (records : List (List Bool)) : ℕ :=
  7 * (records.map List.length).sum + 9 * records.length + 1

def reverseAccum : Code := .call (StackRoutines.transferProgram 2 3 3 1)
def resetKeep : Code := atom (.set 2 false)

def command : Code :=
  .seq scanRecords (.seq (atom (.push 2 0)) (.seq reverseAccum resetKeep))

def runtimeBound (records : List (List Bool)) : ℕ :=
  10 * (Encoding.encodeList id records).length + 10

def program := StructuredCalls.compiled command (0 : Fin 4) 3

end SubexponentialSAT.CoreMaskProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_CounterPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Executable binary counters on Boolean stacks

The head of a stack is the least-significant bit.  Leading zeroes are allowed:
there is no hidden normalization precondition, and zero testing scans the bits.
The arithmetic functions below specify the results of finite instruction-table
programs; the machine execution theorems appear after the specifications.
-/

namespace SubexponentialSAT.CounterPrograms

/-- The unsigned value of a little-endian Boolean stack. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * value bs

@[simp] theorem value_nil : value [] = 0 := rfl
@[simp] theorem value_false_cons (bs : List Bool) : value (false :: bs) = 2 * value bs := by
  simp [value]
@[simp] theorem value_true_cons (bs : List Bool) : value (true :: bs) = 1 + 2 * value bs := rfl

/-- The same finite carry/borrow control works in both directions.  `true` is
increment; `false` is decrement, whose value contract requires positive input. -/
def ripple (carry : Bool) : List Bool → List Bool
  | [] => [carry]
  | b :: bs => if b = carry then (!carry) :: ripple carry bs else carry :: bs

@[simp] theorem ripple_nil (carry : Bool) : ripple carry [] = [carry] := rfl

/-- A direct finite Boolean zero test, valid even for noncanonical encodings. -/
def isZero : List Bool → Bool
  | [] => true
  | b :: bs => (!b) && isZero bs

@[simp] theorem isZero_eq_true_iff (bs : List Bool) : isZero bs = true ↔ value bs = 0 := by
  induction bs with
  | nil => simp [isZero]
  | cons b bs ih => cases b <;> simp [isZero, value, ih]


open SubexponentialSAT.BitProgram

/-- Three fixed Boolean registers: current bit, presence bit, and an accumulator. -/
def counterRegs (b p z : Bool) : Fin 3 → Bool :=
  fun i => if i = 0 then b else if i = 1 then p else z

/-- The value stack and one scratch stack; neither stack is part of finite control. -/
def counterStacks (xs ys : List Bool) : Fin 2 → List Bool :=
  fun i => if i = 0 then xs else ys

@[simp] theorem counterRegs_zero (b p z : Bool) : counterRegs b p z 0 = b := rfl
@[simp] theorem counterRegs_one (b p z : Bool) : counterRegs b p z 1 = p := rfl
@[simp] theorem counterRegs_two (b p z : Bool) : counterRegs b p z 2 = z := rfl
@[simp] theorem counterStacks_zero (xs ys : List Bool) : counterStacks xs ys 0 = xs := rfl
@[simp] theorem counterStacks_one (xs ys : List Bool) : counterStacks xs ys 1 = ys := rfl

@[simp] theorem update_counterRegs_zero (b p z v : Bool) :
    Function.update (counterRegs b p z) 0 v = counterRegs v p z := by
  funext i
  fin_cases i <;> simp [counterRegs]

@[simp] theorem update_counterRegs_one (b p z v : Bool) :
    Function.update (counterRegs b p z) 1 v = counterRegs b v z := by
  funext i
  fin_cases i <;> simp [counterRegs]

@[simp] theorem update_counterRegs_two (b p z v : Bool) :
    Function.update (counterRegs b p z) 2 v = counterRegs b p v := by
  funext i
  fin_cases i <;> simp [counterRegs]

@[simp] theorem update_counterStacks_zero (xs ys vs : List Bool) :
    Function.update (counterStacks xs ys) 0 vs = counterStacks vs ys := by
  funext i
  fin_cases i <;> simp [counterStacks]

@[simp] theorem update_counterStacks_one (xs ys vs : List Bool) :
    Function.update (counterStacks xs ys) 1 vs = counterStacks xs vs := by
  funext i
  fin_cases i <;> simp [counterStacks]

def counterCfg {l : ℕ} (q : Fin l) (b p z : Bool) (xs ys : List Bool) : Cfg 3 2 l :=
  ⟨some q, counterRegs b p z, counterStacks xs ys⟩

/-- Eleven fixed labels implement carry/borrow and scratch restoration.
The `carry` parameter is a fixed program bit, not an unbounded control value. -/
abbrev rippleProgram (carry : Bool) : Program 3 2 11 where
  inputStack := 0
  outputStack := 0
  entry := 0
  code q := match q.val with
    | 0 => .pop 0 0 1 1
    | 1 => .branch 1 2 5
    | 2 => if carry then .branch 0 3 5 else .branch 0 5 3
    | 3 => .bnot 0 0 4
    | 4 => .push 1 0 0
    | 5 => .set 0 carry 6
    | 6 => .push 0 0 7
    | 7 => .pop 1 0 1 8
    | 8 => .branch 1 9 10
    | 9 => .push 0 0 7
    | _ => .halt

@[simp] theorem ripple_step0_nil (c b p z : Bool) (ys : List Bool) :
    step (rippleProgram c) (counterCfg 0 b p z [] ys) =
      some (counterCfg 1 false false z [] ys) := by
  simp [step, counterCfg, execInstr, readRegs]

@[simp] theorem ripple_step0_cons (c b p z a : Bool) (xs ys : List Bool) :
    step (rippleProgram c) (counterCfg 0 b p z (a :: xs) ys) =
      some (counterCfg 1 a true z xs ys) := by
  simp [step, counterCfg, execInstr, readRegs]

@[simp] theorem ripple_step1 (c b p z : Bool) (xs ys : List Bool) :
    step (rippleProgram c) (counterCfg 1 b p z xs ys) =
      some (counterCfg (if p then 2 else 5) b p z xs ys) := by
  simp [step, counterCfg, execInstr]
  rfl

@[simp] theorem ripple_step2 (c b p z : Bool) (xs ys : List Bool) :
    step (rippleProgram c) (counterCfg 2 b p z xs ys) =
      some (counterCfg (if b = c then 3 else 5) b p z xs ys) := by
  cases c <;> cases b <;> simp [step, counterCfg, execInstr]

@[simp] theorem ripple_step3 (c b p z : Bool) (xs ys : List Bool) :
    step (rippleProgram c) (counterCfg 3 b p z xs ys) =
      some (counterCfg 4 (!b) p z xs ys) := by
  simp [step, counterCfg, execInstr]

@[simp] theorem ripple_step4 (c b p z : Bool) (xs ys : List Bool) :
    step (rippleProgram c) (counterCfg 4 b p z xs ys) =
      some (counterCfg 0 b p z xs (b :: ys)) := by
  simp [step, counterCfg, execInstr]

@[simp] theorem ripple_step5 (c b p z : Bool) (xs ys : List Bool) :
    step (rippleProgram c) (counterCfg 5 b p z xs ys) =
      some (counterCfg 6 c p z xs ys) := by
  simp [step, counterCfg, execInstr]

@[simp] theorem ripple_step6 (c b p z : Bool) (xs ys : List Bool) :
    step (rippleProgram c) (counterCfg 6 b p z xs ys) =
      some (counterCfg 7 b p z (b :: xs) ys) := by
  simp [step, counterCfg, execInstr]

@[simp] theorem ripple_step7_nil (c b p z : Bool) (xs : List Bool) :
    step (rippleProgram c) (counterCfg 7 b p z xs []) =
      some (counterCfg 8 false false z xs []) := by
  simp [step, counterCfg, execInstr, readRegs]

@[simp] theorem ripple_step7_cons (c b p z a : Bool) (xs ys : List Bool) :
    step (rippleProgram c) (counterCfg 7 b p z xs (a :: ys)) =
      some (counterCfg 8 a true z xs ys) := by
  simp [step, counterCfg, execInstr, readRegs]

@[simp] theorem ripple_step8 (c b p z : Bool) (xs ys : List Bool) :
    step (rippleProgram c) (counterCfg 8 b p z xs ys) =
      some (counterCfg (if p then 9 else 10) b p z xs ys) := by
  simp [step, counterCfg, execInstr]
  rfl

@[simp] theorem ripple_step9 (c b p z : Bool) (xs ys : List Bool) :
    step (rippleProgram c) (counterCfg 9 b p z xs ys) =
      some (counterCfg 7 b p z (b :: xs) ys) := by
  simp [step, counterCfg, execInstr]

/-- Exact instruction count, ending at the halt label before executing halt. -/
def rippleCost (c : Bool) : List Bool → ℕ
  | [] => 6
  | b :: bs => if b = c then rippleCost c bs + 8 else 7


@[simp] theorem initial_ripple_eq (c : Bool) (xs : List Bool) :
    initial (rippleProgram c) xs = counterCfg 0 false false false xs [] := by
  simp [initial, counterCfg ]
  constructor
  · funext i
    simp [counterRegs]
  · rfl

/-- A ten-label zero test. It preserves the data stack, clears scratch, and
returns its answer in Boolean register 2. -/
abbrev zeroProgram : Program 3 2 10 where
  inputStack := 0
  outputStack := 0
  entry := 0
  code q := match q.val with
    | 0 => .set 2 true 1
    | 1 => .pop 0 0 1 2
    | 2 => .branch 1 3 6
    | 3 => .push 1 0 4
    | 4 => .bnot 0 0 5
    | 5 => .band 2 2 0 1
    | 6 => .pop 1 0 1 7
    | 7 => .branch 1 8 9
    | 8 => .push 0 0 6
    | _ => .halt

@[simp] theorem zero_step0 (b p z : Bool) (xs ys : List Bool) :
    step zeroProgram (counterCfg 0 b p z xs ys) =
      some (counterCfg 1 b p true xs ys) := by
  simp [step, counterCfg, execInstr]

@[simp] theorem zero_step1_nil (b p z : Bool) (ys : List Bool) :
    step zeroProgram (counterCfg 1 b p z [] ys) =
      some (counterCfg 2 false false z [] ys) := by
  simp [step, counterCfg, execInstr, readRegs]

@[simp] theorem zero_step1_cons (b p z a : Bool) (xs ys : List Bool) :
    step zeroProgram (counterCfg 1 b p z (a :: xs) ys) =
      some (counterCfg 2 a true z xs ys) := by
  simp [step, counterCfg, execInstr, readRegs]

@[simp] theorem zero_step2 (b p z : Bool) (xs ys : List Bool) :
    step zeroProgram (counterCfg 2 b p z xs ys) =
      some (counterCfg (if p then 3 else 6) b p z xs ys) := by
  simp [step, counterCfg, execInstr]
  rfl

@[simp] theorem zero_step3 (b p z : Bool) (xs ys : List Bool) :
    step zeroProgram (counterCfg 3 b p z xs ys) =
      some (counterCfg 4 b p z xs (b :: ys)) := by
  simp [step, counterCfg, execInstr]

@[simp] theorem zero_step4 (b p z : Bool) (xs ys : List Bool) :
    step zeroProgram (counterCfg 4 b p z xs ys) =
      some (counterCfg 5 (!b) p z xs ys) := by
  simp [step, counterCfg, execInstr]

@[simp] theorem zero_step5 (b p z : Bool) (xs ys : List Bool) :
    step zeroProgram (counterCfg 5 b p z xs ys) =
      some (counterCfg 1 b p (z && b) xs ys) := by
  simp [step, counterCfg, execInstr]

@[simp] theorem zero_step6_nil (b p z : Bool) (xs : List Bool) :
    step zeroProgram (counterCfg 6 b p z xs []) =
      some (counterCfg 7 false false z xs []) := by
  simp [step, counterCfg, execInstr, readRegs]

@[simp] theorem zero_step6_cons (b p z a : Bool) (xs ys : List Bool) :
    step zeroProgram (counterCfg 6 b p z xs (a :: ys)) =
      some (counterCfg 7 a true z xs ys) := by
  simp [step, counterCfg, execInstr, readRegs]

@[simp] theorem zero_step7 (b p z : Bool) (xs ys : List Bool) :
    step zeroProgram (counterCfg 7 b p z xs ys) =
      some (counterCfg (if p then 8 else 9) b p z xs ys) := by
  simp [step, counterCfg, execInstr]
  rfl

@[simp] theorem zero_step8 (b p z : Bool) (xs ys : List Bool) :
    step zeroProgram (counterCfg 8 b p z xs ys) =
      some (counterCfg 6 b p z (b :: xs) ys) := by
  simp [step, counterCfg, execInstr]


@[simp] theorem initial_zero_eq (xs : List Bool) :
    initial zeroProgram xs = counterCfg 0 false false false xs [] := by
  simp [initial, counterCfg ]
  constructor
  · funext i
    simp [counterRegs]
  · rfl


/-! ## Deriving a binary counter from an input list -/

/-- Input data, binary count, and increment scratch, all on Boolean stacks. -/
def lengthStacks (data count scratch : List Bool) : Fin 3 → List Bool :=
  fun i => if i = 0 then data else if i = 1 then count else scratch

@[simp] theorem lengthStacks_zero (a b c : List Bool) : lengthStacks a b c 0 = a := rfl
@[simp] theorem lengthStacks_one (a b c : List Bool) : lengthStacks a b c 1 = b := rfl
@[simp] theorem lengthStacks_two (a b c : List Bool) : lengthStacks a b c 2 = c := rfl

@[simp] theorem update_lengthStacks_zero (a b c d : List Bool) :
    Function.update (lengthStacks a b c) 0 d = lengthStacks d b c := by
  funext i
  fin_cases i <;> simp [lengthStacks]

def lengthCfg (q : Fin 14) (b p z : Bool) (data count scratch : List Bool) : Cfg 3 3 14 :=
  ⟨some q, counterRegs b p z, lengthStacks data count scratch⟩

/-- Count a list by consuming one bit and incrementing a binary stack counter.
The program has fourteen fixed labels; the input length is never in control. -/
abbrev lengthProgram : Program 3 3 14 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code q := match q.val with
    | 0 => .pop 0 0 1 1
    | 1 => .branch 1 2 13
    | 2 => .pop 1 0 1 3
    | 3 => .branch 1 4 7
    | 4 => .branch 0 5 7
    | 5 => .bnot 0 0 6
    | 6 => .push 2 0 2
    | 7 => .set 0 true 8
    | 8 => .push 1 0 9
    | 9 => .pop 2 0 1 10
    | 10 => .branch 1 11 12
    | 11 => .push 1 0 9
    | 12 => .goto 0
    | _ => .halt

def lengthLabel (i : Fin 11) : Fin 14 := ⟨2 + i.val, by omega⟩

@[simp] theorem length_step0_nil (b p : Bool) (count : List Bool) :
    step lengthProgram (lengthCfg 0 b p false [] count []) =
      some (lengthCfg 1 false false false [] count []) := by
  simp [step, lengthCfg, execInstr, readRegs]

@[simp] theorem length_step0_cons (b p a : Bool) (data count : List Bool) :
    step lengthProgram (lengthCfg 0 b p false (a :: data) count []) =
      some (lengthCfg 1 a true false data count []) := by
  simp [step, lengthCfg, execInstr, readRegs]

@[simp] theorem length_step1 (b p : Bool) (data count : List Bool) :
    step lengthProgram (lengthCfg 1 b p false data count []) =
      some (lengthCfg (if p then 2 else 13) b p false data count []) := by
  simp [step, lengthCfg, execInstr]
  rfl

@[simp] theorem length_step12 (data count : List Bool) :
    step lengthProgram (lengthCfg 12 false false false data count []) =
      some (lengthCfg 0 false false false data count []) := by
  simp [step, lengthCfg, execInstr]

@[simp] theorem initial_length_eq (data : List Bool) :
    initial lengthProgram data = lengthCfg 0 false false false data [] [] := by
  simp [initial, lengthCfg]
  constructor
  · funext i
    simp [counterRegs]
  · funext i
    fin_cases i <;> simp [lengthStacks]

end SubexponentialSAT.CounterPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_CounterForPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# A finite binary-counted callback loop

The loop bound lives on a little-endian Boolean stack.  Fixed finite subroutines
perform zero testing and decrement, and an arbitrary fixed command is the loop
body.  The body may overwrite every register.  All measured evaluations below
compile to traces of a finite instruction table; proof-level state embeddings
are never used as executable instructions.
-/

namespace SubexponentialSAT.CounterForPrograms

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredProgram SubexponentialSAT.CounterPrograms

abbrev Data := StructuredProgram.State

/-- Fixed ports, independent of the represented counter value. -/
structure Ports (R S : ℕ) where
  register : Fin 3 ↪ Fin R
  counter : Fin S
  scratch : Fin S
  counter_ne_scratch : counter ≠ scratch

variable {R S : ℕ}

@[ext] theorem data_ext {a b : Data R S} (hr : a.regs = b.regs)
    (hs : a.stacks = b.stacks) : a = b := by
  cases a
  cases b
  cases hr
  cases hs
  rfl

def stackPorts (p : Ports R S) : Fin 2 ↪ Fin S where
  toFun i := if i = 0 then p.counter else p.scratch
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [p.counter_ne_scratch, Ne.symm p.counter_ne_scratch]

@[simp] theorem stackPorts_zero (p : Ports R S) : stackPorts p 0 = p.counter := rfl
@[simp] theorem stackPorts_one (p : Ports R S) : stackPorts p 1 = p.scratch := rfl

def localData (b present flag : Bool) (xs ys : List Bool) : Data 3 2 :=
  ⟨counterRegs b present flag, counterStacks xs ys⟩

noncomputable def install (p : Ports R S) (d : Data R S)
    (b present flag : Bool) (xs ys : List Bool) : Data R S :=
  StructuredCalls.embedState p.register (stackPorts p) d (localData b present flag xs ys)

abbrev decrementCmd (p : Ports R S) : StructuredCalls.Cmd R S :=
  .call (ProgramLinking.liftProgram (rippleProgram false) p.register (stackPorts p))

abbrev zeroCmd (p : Ports R S) : StructuredCalls.Cmd R S :=
  .call (ProgramLinking.liftProgram zeroProgram p.register (stackPorts p))

noncomputable def decrementResult (p : Ports R S) (d : Data R S) : Data R S :=
  install p d false false (d.regs (p.register 2)) (ripple false (d.stacks p.counter)) []

noncomputable def zeroResult (p : Ports R S) (d : Data R S) : Data R S :=
  install p d false false (isZero (d.stacks p.counter)) (d.stacks p.counter) []

abbrev testCmd (p : Ports R S) : StructuredCalls.Cmd R S :=
  .seq (zeroCmd p) (.base (.atom (.bnot (p.register 2) (p.register 2))))

noncomputable def testResult (p : Ports R S) (d : Data R S) : Data R S :=
  (StructuredProgram.Atom.bnot (p.register 2) (p.register 2)).eval (zeroResult p d)

abbrev advanceCmd (p : Ports R S) : StructuredCalls.Cmd R S :=
  .seq (decrementCmd p) (testCmd p)

noncomputable def nextState (p : Ports R S) (d : Data R S) : Data R S :=
  testResult p (decrementResult p d)

def advanceCost (p : Ports R S) (d : Data R S) : ℕ :=
  (rippleCost false (d.stacks p.counter) + 1) +
    (8 * (ripple false (d.stacks p.counter)).length + 7)

/-- State invariants may ignore every register and both controller stacks. -/
def OutsideEq (p : Ports R S) (a b : Data R S) : Prop :=
  ∀ j : Fin S, j ≠ p.counter → j ≠ p.scratch → a.stacks j = b.stacks j

def FrameStable (p : Ports R S) (I : ℕ → Data R S → Prop) : Prop :=
  ∀ i a b, OutsideEq p a b → I i a → I i b

/-- The syntax is independent of the counter word and its value. -/
abbrev loopCmd (p : Ports R S) (body : StructuredCalls.Cmd R S) : StructuredCalls.Cmd R S :=
  .while (p.register 2) (.seq body (advanceCmd p))

abbrev forCmd (p : Ports R S) (body : StructuredCalls.Cmd R S) : StructuredCalls.Cmd R S :=
  .seq (testCmd p) (loopCmd p body)

/-- Each recorded cost comes from a real execution of the fixed callback. -/
inductive Visits (p : Ports R S) (body : StructuredCalls.Cmd R S) :
    List ℕ → ℕ → Data R S → Data R S → Prop
  | done (d : Data R S) (hflag : d.regs (p.register 2) = false)
      (hzero : value (d.stacks p.counter) = 0) : Visits p body [] 1 d d
  | step {d e f : Data R S} {nb nt : ℕ} {costs : List ℕ}
      (hflag : d.regs (p.register 2) = true)
      (hpositive : 0 < value (d.stacks p.counter))
      (hbody : StructuredCalls.Eval body nb d e)
      (hcounter : e.stacks p.counter = d.stacks p.counter)
      (hscratch : e.stacks p.scratch = [])
      (tail : Visits p body costs nt (nextState p e) f) :
      Visits p body (nb :: costs) ((nb + advanceCost p e) + nt + 1) d f

/-- A bound on callback costs, indexed by the number of preceding calls. -/
abbrev BodySpec (p : Ports R S) (body : StructuredCalls.Cmd R S)
    (I : ℕ → Data R S → Prop) (cost : ℕ → ℕ) : Prop :=
  ∀ i d, I i d → d.stacks p.scratch = [] → 0 < value (d.stacks p.counter) →
    ∃ nb e, nb ≤ cost i ∧ StructuredCalls.Eval body nb d e ∧
      e.stacks p.counter = d.stacks p.counter ∧ e.stacks p.scratch = [] ∧ I (i + 1) e

/-- Sum of the successive callback budgets; a specification, not program data. -/
abbrev budgetSum (cost : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | start, fuel + 1 => cost start + budgetSum cost (start + 1) fuel


/-- The control table grows only with the fixed callback program. -/
@[simp] theorem size_forCmd (p : Ports R S) (body : StructuredCalls.Cmd R S) :
    StructuredCalls.size (forCmd p body) = StructuredCalls.size body + 34 := by
  simp [
    StructuredCalls.size, StructuredProgram.size]
  omega

end SubexponentialSAT.CounterForPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ParserProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed-control parsers for the canonical formula encoding

These programs operate on two Boolean stacks and two Boolean registers.
Stack 0 is input; stack 1 accumulates output. Register 0 holds the last data
bit and register 1 records whether the last pop succeeded. Thus register 1
is true on successful delimiter termination and false on malformed input.
All stated running times count actual `BitProgram.step` transitions.
-/

namespace SubexponentialSAT.ParserProgram

open SubexponentialSAT.BitProgram

def pair {α : Type*} (a b : α) : Fin 2 → α := fun i => if i = 0 then a else b

@[simp] theorem pair_zero {α : Type*} (a b : α) : pair a b 0 = a := rfl
@[simp] theorem pair_one {α : Type*} (a b : α) : pair a b 1 = b := rfl

@[simp] theorem update_pair_zero {α : Type*} (a b c : α) :
    Function.update (pair a b) 0 c = pair c b := by
  funext i
  fin_cases i <;> simp [pair]

@[simp] theorem update_pair_one {α : Type*} (a b c : α) :
    Function.update (pair a b) 1 c = pair a c := by
  funext i
  fin_cases i <;> simp [pair]

def cfg {l : ℕ} (pc : Option (Fin l)) (value present : Bool)
    (input output : List Bool) : Cfg 2 2 l :=
  ⟨pc, pair value present, pair input output⟩

/-- Five fixed labels suffice to decode an arbitrary unary natural field. -/
abbrev natProgram : Program 2 2 5 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code q := match q.val with
    | 0 => .pop 0 0 1 1
    | 1 => .branch 1 2 4
    | 2 => .branch 0 3 4
    | 3 => .push 1 0 0
    | _ => .halt

/-- Seven fixed labels read escaped frames of arbitrary length. The payload
is reversed on the destination stack; a stack-transfer routine restores order. -/
abbrev frameProgram : Program 2 2 7 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code q := match q.val with
    | 0 => .pop 0 0 1 1
    | 1 => .branch 1 2 6
    | 2 => .branch 0 3 6
    | 3 => .pop 0 0 1 4
    | 4 => .branch 1 5 6
    | 5 => .push 1 0 0
    | _ => .halt

/-! ## In-place removal of one escape frame -/

/-! The compiler turns the preceding actual instruction traces into actual
primitive tape executions. Each overhead below belongs to one fixed program. -/

end SubexponentialSAT.ParserProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFRecords
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed-control skipping of framed CNF records

The program below has three Boolean registers, one Boolean stack, and eleven
fixed labels. It consumes an escaped frame or one tagged list item without
materializing the payload. The payload may itself encode a list of literals,
a clause, or a more deeply nested record. Every bound is proved for actual
`BitProgram.step` traces, rather than assigned to a semantic list operation.
-/

namespace SubexponentialSAT.ExecCNFRecords

open SubexponentialSAT.BitProgram

/-- Registers 0, 1, 2 hold the last bit, presence flag, and item-found flag. -/
def regs (value present found : Bool) : Fin 3 → Bool :=
  fun i => if i = 0 then value else if i = 1 then present else found

@[simp] theorem regs_zero (v p f : Bool) : regs v p f 0 = v := rfl
@[simp] theorem regs_one (v p f : Bool) : regs v p f 1 = p := rfl
@[simp] theorem regs_two (v p f : Bool) : regs v p f 2 = f := rfl

@[simp] theorem update_regs_zero (v p f b : Bool) :
    Function.update (regs v p f) 0 b = regs b p f := by
  funext i
  fin_cases i <;> simp [regs]

@[simp] theorem update_regs_one (v p f b : Bool) :
    Function.update (regs v p f) 1 b = regs v b f := by
  funext i
  fin_cases i <;> simp [regs]

@[simp] theorem update_regs_two (v p f b : Bool) :
    Function.update (regs v p f) 2 b = regs v p b := by
  funext i
  fin_cases i <;> simp [regs]

@[simp] theorem update_stack (input output : List Bool) :
    Function.update (fun _ : Fin 1 => input) 0 output = fun _ : Fin 1 => output := by
  funext i
  fin_cases i
  simp

end SubexponentialSAT.ExecCNFRecords

namespace SubexponentialSAT.ExecCNFRecords
open SubexponentialSAT.BitProgram

/-- Source, destination and scratch are fixed ports 0, 1 and 2. -/
def ports {α : Type*} (source destination scratch : α) : Fin 3 → α :=
  fun i => if i = 0 then source else if i = 1 then destination else scratch

@[simp] theorem ports_zero {α : Type*} (a b c : α) : ports a b c 0 = a := rfl
@[simp] theorem ports_one {α : Type*} (a b c : α) : ports a b c 1 = b := rfl
@[simp] theorem ports_two {α : Type*} (a b c : α) : ports a b c 2 = c := rfl

@[simp] theorem update_ports_zero {α : Type*} (a b c d : α) :
    Function.update (ports a b c) 0 d = ports d b c := by
  funext i
  fin_cases i <;> simp [ports]
@[simp] theorem update_ports_one {α : Type*} (a b c d : α) :
    Function.update (ports a b c) 1 d = ports a d c := by
  funext i
  fin_cases i <;> simp [ports]
@[simp] theorem update_ports_two {α : Type*} (a b c d : α) :
    Function.update (ports a b c) 2 d = ports a b d := by
  funext i
  fin_cases i <;> simp [ports]

def copyCfg {l : ℕ} (pc : Option (Fin l)) (v p : Bool)
    (source destination scratch : List Bool) : Cfg 2 3 l :=
  ⟨pc, ParserProgram.pair v p, ports source destination scratch⟩

/-- Capture the raw bits of one frame or tagged record in reverse on scratch.
Destination port 1 is untouched. -/
abbrev captureProgram : Program 2 3 12 where
  inputStack := 0
  outputStack := 2
  entry := 0
  code q := match q.val with
    | 0 => .pop 0 0 1 1
    | 1 => .branch 1 2 11
    | 2 => .branch 0 3 11
    | 3 => .push 2 0 4
    | 4 => .pop 0 0 1 5
    | 5 => .branch 1 6 11
    | 6 => .push 2 0 7
    | 7 => .branch 0 8 11
    | 8 => .pop 0 0 1 9
    | 9 => .branch 1 10 11
    | 10 => .push 2 0 4
    | _ => .halt

/-- Restore the captured word to forward order on the destination port. -/
abbrev restoreCapturedProgram : Program 2 3 4 := StackRoutines.transferProgram 2 1 0 1

/-- Sixteen fixed labels copy a whole raw record while consuming only that
record at the source. Its source suffix and old destination are preserved. -/
abbrev copyProgram : Program 2 3 16 := ProgramLinking.link captureProgram restoreCapturedProgram

end SubexponentialSAT.ExecCNFRecords

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SunflowerBranch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.Encoding.formulaBitLength_eq _root_.OAI.Algorithms.SubexponentialSAT.Encoding.length_clauseNumbers _root_.OAI.Algorithms.SubexponentialSAT.Encoding.length_cnfNumbers _root_.OAI.Algorithms.SubexponentialSAT.Encoding.readNat_encodeCNF _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Literal-set sunflower branching

Concrete CNF children and their semantic union, together with the absorption
invariants used by the cumulative-insertion argument. Opposite polarities are
distinct literals; no variable-disjointness premise is used.
-/

namespace SubexponentialSAT.SunflowerBranch

open SubexponentialSAT.SAT

universe u
variable {V : Type u} [DecidableEq V]

/-- The antichain convention at each normalized node. -/
def Antichain (F : CNF V) : Prop :=
  ∀ C ∈ F, ∀ D ∈ F, C ⊆ D → C = D

theorem antichain_absorb (F : CNF V) : Antichain (absorb F) := by
  intro C hC D hD hCD
  exact absorb_antichain hD hC hCD

/-- Add a common literal-set core to each petal. -/
def clauses (H : Clause V) (P : CNF V) : CNF V := P.image fun p => H ∪ p

end SubexponentialSAT.SunflowerBranch

namespace SubexponentialSAT.SunflowerBranch

open SubexponentialSAT.SAT
universe u
variable {V : Type u} [DecidableEq V]

/-- A uniform literal-set sunflower with a nonempty core and at least two
petals. Nonemptiness of each petal is a theorem, not a field. -/
structure Sunflower (V : Type u) [DecidableEq V] (d : ℕ) where
  core : Clause V
  petals : CNF V
  core_nonempty : core.Nonempty
  two_le : 2 ≤ petals.card
  disjoint_core : ∀ p ∈ petals, Disjoint core p
  pairwise_disjoint : ∀ p ∈ petals, ∀ q ∈ petals, p ≠ q → Disjoint p q
  uniform : ∀ p ∈ petals, (core ∪ p).card = d

end SubexponentialSAT.SunflowerBranch

namespace SubexponentialSAT.SunflowerBranch

open SubexponentialSAT.SAT
universe u
variable {V : Type u} [DecidableEq V]

/-- Extract the petals by removing a known common core. -/
def petalFamily (F : CNF V) (H : Clause V) : CNF V :=
  F.image fun C => C \ H

theorem sdiff_injective_on {F : CNF V} {H : Clause V}
    (hcore : ∀ C ∈ F, H ⊆ C) : Set.InjOn (fun C => C \ H) F := by
  intro C hC D hD heq
  change C \ H = D \ H at heq
  calc
    C = H ∪ (C \ H) := (Finset.union_sdiff_of_subset (hcore C hC)).symm
    _ = H ∪ (D \ H) := congrArg (fun P => H ∪ P) heq
    _ = D := Finset.union_sdiff_of_subset (hcore D hD)

theorem petalFamily_card {F : CNF V} {H : Clause V} (hcore : ∀ C ∈ F, H ⊆ C) :
    (petalFamily F H).card = F.card :=
  Finset.card_image_iff.mpr (sdiff_injective_on hcore)

theorem clauses_petalFamily {F : CNF V} {H : Clause V} (hcore : ∀ C ∈ F, H ⊆ C) :
    clauses H (petalFamily F H) = F := by
  ext C
  constructor
  · intro hC
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hC
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hp
    have hDC : D = C := (Finset.union_sdiff_of_subset (hcore D hD)).symm.trans heq
    exact hDC ▸ hD
  · intro hC
    exact Finset.mem_image.mpr ⟨C \ H, Finset.mem_image.mpr ⟨C, hC, rfl⟩,
      Finset.union_sdiff_of_subset (hcore C hC)⟩

/-- Construct the branching data from the usual common-intersection definition
of a uniform sunflower. The pairwise hypothesis is exactly the second conjunct
of `SubexponentialSAT.Sunflower.IsSunflowerWithCore`. -/
def Sunflower.ofClauses (F : CNF V) (H : Clause V) (d : ℕ)
    (hH : H.Nonempty) (hcard : 2 ≤ F.card) (hcore : ∀ C ∈ F, H ⊆ C)
    (hpair : ∀ C ∈ F, ∀ D ∈ F, C ≠ D → C ∩ D = H)
    (hwidth : ∀ C ∈ F, C.card = d) : Sunflower V d where
  core := H
  petals := petalFamily F H
  core_nonempty := hH
  two_le := (petalFamily_card hcore).symm ▸ hcard
  disjoint_core := by
    intro p hp
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hp
    apply Finset.disjoint_left.mpr
    intro l hlH hl
    exact (Finset.mem_sdiff.mp hl).2 hlH
  pairwise_disjoint := by
    intro p hp q hq hpq
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hq
    have hCD : C ≠ D := fun heq => hpq (congrArg (fun E => E \ H) heq)
    apply Finset.disjoint_left.mpr
    intro l hlC hlD
    have hinter : l ∈ C ∩ D :=
      Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hlC).1, (Finset.mem_sdiff.mp hlD).1⟩
    have hlH : l ∈ H := hpair C hC D hD hCD ▸ hinter
    exact (Finset.mem_sdiff.mp hlC).2 hlH
  uniform := by
    intro p hp
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.union_sdiff_of_subset (hcore C hC)]
    exact hwidth C hC

@[simp] theorem Sunflower.ofClauses_selected (F : CNF V) (H : Clause V) (d : ℕ)
    (hH : H.Nonempty) (hcard : 2 ≤ F.card) (hcore : ∀ C ∈ F, H ⊆ C)
    (hpair : ∀ C ∈ F, ∀ D ∈ F, C ≠ D → C ∩ D = H)
    (hwidth : ∀ C ∈ F, C.card = d) :
    clauses (Sunflower.ofClauses F H d hH hcard hcore hpair hwidth).core
      (Sunflower.ofClauses F H d hH hcard hcore hpair hwidth).petals = F :=
  clauses_petalFamily hcore

omit [DecidableEq V] in
/-- Tautology-freeness is inherited by every subclause. -/
theorem not_tautology_of_subset {C D : Clause V} (hCD : C ⊆ D)
    (hD : ¬ D.IsTautology) : ¬ C.IsTautology := by
  rintro ⟨l, hl, hn⟩
  exact hD ⟨l, hCD hl, hCD hn⟩

end SubexponentialSAT.SunflowerBranch

namespace SubexponentialSAT.SunflowerBranch

open SubexponentialSAT.SAT
open scoped BigOperators
universe u
variable {V : Type u} [DecidableEq V]

/-- A finite structural measure for recursive branching; no runtime assertion. -/
def literalMass (F : CNF V) : ℕ := ∑ C ∈ F, C.card

omit [DecidableEq V] in
@[simp] theorem literalMass_singleton (C : Clause V) : literalMass ({C} : CNF V) = C.card := by
  simp [literalMass]

end SubexponentialSAT.SunflowerBranch

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNF
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Executable list operations for CNF formulas

These definitions use explicit finite lists and decidable literal comparisons.
The structural bounds count list elements or comparison invocations; they make
no assumption that an arbitrary `DecidableEq` comparison has unit bit cost.
-/

namespace SubexponentialSAT.ExecCNF

universe u
abbrev Clause (α : Type u) := List α
abbrev Formula (α : Type u) := List (Clause α)

variable {α : Type u} [DecidableEq α]

def clauseSet (C : Clause α) : Finset α := C.toFinset

def formulaSet (F : Formula α) : Finset (Finset α) := (F.map clauseSet).toFinset

@[simp] theorem mem_clauseSet {x : α} {C : Clause α} : x ∈ clauseSet C ↔ x ∈ C := by
  simp [clauseSet]

@[simp] theorem mem_formulaSet {C : Finset α} {F : Formula α} :
    C ∈ formulaSet F ↔ ∃ D ∈ F, clauseSet D = C := by
  simp [formulaSet]

@[simp] theorem clauseSet_nil : clauseSet ([] : Clause α) = ∅ := rfl
@[simp] theorem clauseSet_cons (x : α) (C : Clause α) :
    clauseSet (x :: C) = insert x (clauseSet C) := by simp [clauseSet]
@[simp] theorem clauseSet_append (C D : Clause α) :
    clauseSet (C ++ D) = clauseSet C ∪ clauseSet D := by simp [clauseSet]
@[simp] theorem formulaSet_nil : formulaSet ([] : Formula α) = ∅ := rfl
@[simp] theorem formulaSet_cons (C : Clause α) (F : Formula α) :
    formulaSet (C :: F) = insert (clauseSet C) (formulaSet F) := by simp [formulaSet]
@[simp] theorem formulaSet_append (F G : Formula α) :
    formulaSet (F ++ G) = formulaSet F ∪ formulaSet G := by simp [formulaSet]

/-- A left-to-right linear literal-membership scan. -/
def contains (x : α) : List α → Bool
  | [] => false
  | y :: ys => if x = y then true else contains x ys

@[simp] theorem contains_true (x : α) (L : List α) : contains x L = true ↔ x ∈ L := by
  induction L with
  | nil => simp [contains]
  | cons y ys ih =>
    by_cases h : x = y
    · simp [contains, h]
    · simp [contains, h, ih]

/-- Every literal of the first list is searched for in the second. -/
def subset : Clause α → Clause α → Bool
  | [], _ => true
  | x :: xs, D => contains x D && subset xs D

@[simp] theorem subset_true (C D : Clause α) :
    subset C D = true ↔ clauseSet C ⊆ clauseSet D := by
  induction C with
  | nil => simp [subset]
  | cons x xs ih => simp [subset, ih, Finset.insert_subset_iff]

def equivalent (C D : Clause α) : Bool := subset C D && subset D C

@[simp] theorem equivalent_true (C D : Clause α) :
    equivalent C D = true ↔ clauseSet C = clauseSet D := by
  simp only [equivalent, Bool.and_eq_true, subset_true]
  exact ⟨fun h => Finset.Subset.antisymm h.1 h.2,
    fun h => ⟨h ▸ Finset.Subset.refl _, h ▸ Finset.Subset.refl _⟩⟩

def strictSubset (C D : Clause α) : Bool := subset C D && !(subset D C)

@[simp] theorem strictSubset_true (C D : Clause α) :
    strictSubset C D = true ↔ clauseSet C ⊂ clauseSet D := by
  simp only [strictSubset, Bool.and_eq_true, subset_true]
  constructor
  · rintro ⟨hCD, hf⟩
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hCD, ?_⟩
    intro heq
    have ht : subset D C = true := subset_true D C |>.mpr (heq ▸ Finset.Subset.refl _)
    simp [ht] at hf
  · intro h
    obtain ⟨hCD, hne⟩ := Finset.ssubset_iff_subset_ne.mp h
    refine ⟨hCD, ?_⟩
    cases hb : subset D C with
    | false => rfl
    | true => exact False.elim (hne (Finset.Subset.antisymm hCD ((subset_true D C).mp hb)))

/-- Keep the last occurrence of each literal, preserving that order. -/
def dedupLiterals : Clause α → Clause α
  | [] => []
  | x :: xs => if contains x xs = true then dedupLiterals xs else x :: dedupLiterals xs

@[simp] theorem mem_dedupLiterals (x : α) (C : Clause α) :
    x ∈ dedupLiterals C ↔ x ∈ C := by
  induction C with
  | nil => simp [dedupLiterals]
  | cons y ys ih =>
    by_cases h : contains y ys = true
    · have hy : y ∈ ys := (contains_true y ys).mp h
      simp only [dedupLiterals, h, ite_true, if_true, List.mem_cons, ih]
      exact ⟨Or.inr, fun hx => hx.elim (fun heq => heq ▸ hy) id⟩
    · simp [dedupLiterals, h, ih]

@[simp] theorem clauseSet_dedupLiterals (C : Clause α) :
    clauseSet (dedupLiterals C) = clauseSet C := by
  ext x
  simp

theorem dedupLiterals_nodup (C : Clause α) : (dedupLiterals C).Nodup := by
  induction C with
  | nil => simp [dedupLiterals]
  | cons x xs ih =>
    by_cases h : contains x xs = true
    · simpa [dedupLiterals, h] using ih
    · simp only [dedupLiterals, ite_eq_right h, List.nodup_cons]
      exact ⟨fun hm => h ((contains_true x xs).mpr ((mem_dedupLiterals x xs).mp hm)), ih⟩

/-- Remove duplicate clauses using set equality, including permutations. -/
def dedupClauses : Formula α → Formula α
  | [] => []
  | C :: F => if F.any (fun D => equivalent C D) = true then dedupClauses F
      else C :: dedupClauses F

@[simp] theorem any_equivalent_true (C : Clause α) (F : Formula α) :
    F.any (fun D => equivalent C D) = true ↔ clauseSet C ∈ formulaSet F := by
  simp only [List.any_eq_true, equivalent_true, mem_formulaSet]
  constructor
  · rintro ⟨D, hD, heq⟩
    exact ⟨D, hD, heq.symm⟩
  · rintro ⟨D, hD, heq⟩
    exact ⟨D, hD, heq.symm⟩

@[simp] theorem formulaSet_dedupClauses (F : Formula α) :
    formulaSet (dedupClauses F) = formulaSet F := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    by_cases h : F.any (fun D => equivalent C D) = true
    · simp only [dedupClauses, h, ite_true, if_true, formulaSet_cons, ih]
      exact (Finset.insert_eq_of_mem ((any_equivalent_true C F).mp h)).symm
    · simp [dedupClauses, h, ih]

theorem dedupClauses_map_nodup (F : Formula α) : ((dedupClauses F).map clauseSet).Nodup := by
  induction F with
  | nil => simp [dedupClauses]
  | cons C F ih =>
    by_cases h : F.any (fun D => equivalent C D) = true
    · simpa [dedupClauses, h] using ih
    · simp only [dedupClauses, ite_eq_right h, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hm
      have hmem : clauseSet C ∈ formulaSet (dedupClauses F) := by
        exact List.mem_toFinset.mpr hm
      rw [formulaSet_dedupClauses] at hmem
      exact h ((any_equivalent_true C F).mpr hmem)

end SubexponentialSAT.ExecCNF

namespace SubexponentialSAT.ExecCNF
universe u
variable {α : Type u} [DecidableEq α]

@[simp] theorem not_true_iff (b : Bool) : (!b) = true ↔ ¬ b = true := by
  cases b <;> simp

@[simp] theorem any_strictSubset_true (C : Clause α) (F : Formula α) :
    F.any (fun D => strictSubset D C) = true ↔ ∃ D ∈ formulaSet F, D ⊂ clauseSet C := by
  simp only [List.any_eq_true, strictSubset_true, mem_formulaSet]
  constructor
  · rintro ⟨D, hD, hsub⟩
    exact ⟨clauseSet D, ⟨D, hD, rfl⟩, hsub⟩
  · rintro ⟨D, ⟨E, hE, rfl⟩, hsub⟩
    exact ⟨E, hE, hsub⟩

/-- Test whether a clause contains a literal together with its designated opposite. -/
def tautology (neg : α → α) (C : Clause α) : Bool :=
  C.any fun x => contains (neg x) C

@[simp] theorem tautology_true (neg : α → α) (C : Clause α) :
    tautology neg C = true ↔ ∃ x ∈ clauseSet C, neg x ∈ clauseSet C := by
  simp [tautology, List.any_eq_true]

def removeTautologies (neg : α → α) (F : Formula α) : Formula α :=
  F.filter fun C => !(tautology neg C)

/-- Strict-superset deletion; semantic duplicate clauses are removed first. -/
def absorb (F : Formula α) : Formula α :=
  (dedupClauses F).filter fun C => !(F.any fun D => strictSubset D C)

/-- Literal deduplication is separate from clause deduplication. -/
def cleanLiterals (F : Formula α) : Formula α := F.map dedupLiterals

@[simp] theorem formulaSet_cleanLiterals (F : Formula α) :
    formulaSet (cleanLiterals F) = formulaSet F := by
  simp [cleanLiterals, formulaSet, List.map_map, Function.comp_def]

def normalize (neg : α → α) (F : Formula α) : Formula α :=
  absorb (removeTautologies neg (cleanLiterals F))

/-- Remove every clause equal as a set to a selected clause. -/
def eraseClauses (F S : Formula α) : Formula α :=
  F.filter fun C => !(S.any fun D => equivalent C D)

end SubexponentialSAT.ExecCNF

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_Sunflower
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! The elementary sunflower bound and its literal-occurrence corollary. -/
namespace SubexponentialSAT.Sunflower

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- A finite family with a specified common core. Empty cores are allowed. -/
def IsSunflowerWithCore (F : Finset (Finset α)) (H : Finset α) : Prop :=
  (∀ s ∈ F, H ⊆ s) ∧ ∀ s ∈ F, ∀ t ∈ F, s ≠ t → s ∩ t = H

/-- Absence of sunflowers with nonempty core; disjoint families remain permitted. -/
def NonemptyCoreSunflowerFree (F : Finset (Finset α)) (z : ℕ) : Prop :=
  ∀ G ⊆ F, G.card = z → ∀ H, H.Nonempty → ¬ IsSunflowerWithCore G H

end SubexponentialSAT.Sunflower

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecSunflowerSearch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Explicit finite sunflower search, with counted list scans. -/
namespace SubexponentialSAT.ExecSunflowerSearch

/-- First successful Boolean test, together with the actual number of tests run. -/
def scan {α : Type*} (p : α → Bool) : List α → Option α × ℕ
  | [] => (none, 0)
  | a :: as => if p a then (some a, 1)
      else let r := scan p as; (r.1, r.2 + 1)

theorem scan_none_iff {α : Type*} (p : α → Bool) (as : List α) :
    (scan p as).1 = none ↔ ∀ a ∈ as, p a = false := by
  induction as with
  | nil => simp [scan]
  | cons a as ih =>
      cases hp : p a <;> simp [scan, hp, ih]

theorem scan_some {α : Type*} (p : α → Bool) (as : List α) {a : α}
    (h : (scan p as).1 = some a) : a ∈ as ∧ p a = true := by
  induction as with
  | nil => simp [scan] at h
  | cons b bs ih =>
      cases hp : p b with
      | false =>
          have ht : (scan p bs).1 = some a := by simpa [scan, hp] using h
          obtain ⟨ha, hpa⟩ := ih ht
          exact ⟨List.mem_cons_of_mem b ha, hpa⟩
      | true =>
          have hab : b = a := by simpa [scan, hp] using h
          subst b
          exact ⟨List.mem_cons_self, hp⟩

/-- Scan consecutive widths, counting all candidate tests executed. -/
def scanWidths {α : Type*} (find : ℕ → Option α × ℕ) :
    ℕ → ℕ → Option (ℕ × α) × ℕ
  | _, 0 => (none, 0)
  | start, fuel + 1 =>
      let r := find start
      match r.1 with
      | some a => (some (start, a), r.2)
      | none => let tail := scanWidths find (start + 1) fuel
                (tail.1, r.2 + tail.2)

theorem scanWidths_some {α : Type*} (find : ℕ → Option α × ℕ)
    (start fuel : ℕ) {d : ℕ} {a : α}
    (h : (scanWidths find start fuel).1 = some (d, a)) :
    start ≤ d ∧ d < start + fuel ∧ (find d).1 = some a ∧
      ∀ j, start ≤ j → j < d → (find j).1 = none := by
  induction fuel generalizing start with
  | zero => simp [scanWidths] at h
  | succ fuel ih =>
      cases hf : (find start).1 with
      | none =>
          have ht : (scanWidths find (start + 1) fuel).1 = some (d, a) := by
            simpa [scanWidths, hf] using h
          obtain ⟨hsd, hd, hfind, hmin⟩ := ih (start + 1) ht
          refine ⟨by omega, by omega, hfind, ?_⟩
          intro j hsj hjd
          by_cases he : j = start
          · simpa [he] using hf
          · exact hmin j (by omega) hjd
      | some b =>
          have he : (start, b) = (d, a) := by simpa [scanWidths, hf] using h
          have hsd := congrArg Prod.fst he
          have hba := congrArg Prod.snd he
          simp only at hsd hba
          subst d
          subst b
          exact ⟨le_rfl, by omega, hf, by intro j hsj hjd; omega⟩



/-- An explicit fixed-size generator records recursive calls and outer-list cells
visited by its append/map operations. -/
structure FixedEnumeration (α : Type*) where
  values : List (List α)
  calls : ℕ
  cells : ℕ

def enumerateFixed {α : Type*} : ℕ → List α → FixedEnumeration α
  | 0, _ => ⟨[[]], 1, 0⟩
  | _ + 1, [] => ⟨[], 1, 0⟩
  | r + 1, a :: as =>
      let left := enumerateFixed (r + 1) as
      let right := enumerateFixed r as
      ⟨left.values ++ right.values.map (List.cons a),
        left.calls + right.calls + 1,
        left.cells + right.cells + left.values.length + right.values.length⟩

@[simp] theorem enumerateFixed_values {α : Type*} (r : ℕ) (as : List α) :
    (enumerateFixed r as).values = as.sublistsLen r := by
  induction as generalizing r with
  | nil => cases r <;> simp [enumerateFixed]
  | cons a as ih =>
      cases r <;> simp [enumerateFixed, List.sublistsLen_succ_cons, ih]

@[simp] theorem enumerateFixed_length {α : Type*} (r : ℕ) (as : List α) :
    (enumerateFixed r as).values.length = as.length.choose r := by
  rw [enumerateFixed_values, List.length_sublistsLen]


/-- Enumerate all sublists of one clause, recording the recursion and map/append loops. -/
def enumerateCores {α : Type*} : List α → FixedEnumeration α
  | [] => ⟨[[]], 1, 0⟩
  | a :: as =>
      let tail := enumerateCores as
      ⟨tail.values ++ tail.values.map (List.cons a), tail.calls + 1,
        tail.cells + 2 * tail.values.length⟩

@[simp] theorem enumerateCores_values {α : Type*} (as : List α) :
    (enumerateCores as).values = as.sublists' := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [enumerateCores, List.sublists'_cons, ih]

@[simp] theorem enumerateCores_length {α : Type*} (as : List α) :
    (enumerateCores as).values.length = 2 ^ as.length := by
  rw [enumerateCores_values, List.length_sublists']

@[simp] theorem enumerateCores_calls {α : Type*} (as : List α) :
    (enumerateCores as).calls = as.length + 1 := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [enumerateCores, ih]

/-- Enumerate clause cores for a whole input, counting the outer concatenations too. -/
def enumerateCoreFamily {α : Type*} : List (List α) → FixedEnumeration α
  | [] => ⟨[], 1, 0⟩
  | C :: F =>
      let head := enumerateCores C
      let tail := enumerateCoreFamily F
      ⟨head.values ++ tail.values, head.calls + tail.calls + 1,
        head.cells + tail.cells + head.values.length⟩

theorem enumerateCoreFamily_values {α : Type*} (F : List (List α)) :
    (enumerateCoreFamily F).values = F.flatMap List.sublists' := by
  induction F with
  | nil => rfl
  | cons C F ih => simp [enumerateCoreFamily, ih]

open ExecCNF
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

abbrev Candidate (α : Type*) := Formula α × Clause α

/-- Literal intersection is implemented by a filter and linear membership scans. -/
def intersection (C D : Clause α) : Clause α :=
  C.filter (fun x => contains x D)

@[simp] theorem clauseSet_intersection (C D : Clause α) :
    clauseSet (intersection C D) = clauseSet C ∩ clauseSet D := by
  ext x
  simp [intersection]

/-- All conditions are checked by finite list scans. Distinctness is enforced by
counting the extensional clause deduplication, not raw repeated occurrences. -/
def check (F : Formula α) (z : ℕ → ℕ) (d : ℕ) (c : Candidate α) : Bool :=
  c.1.all (fun C => F.any (fun D => equivalent C D)) &&
  decide ((dedupClauses c.1).length = z d) &&
  !(c.2.isEmpty) &&
  c.1.all (fun C => subset c.2 C && decide ((dedupLiterals C).length = d)) &&
  c.1.all (fun C => c.1.all (fun D =>
    equivalent C D || equivalent (intersection C D) c.2))

/-- Mathematical specification of a candidate; execution uses `check`. -/
def Good (F : Formula α) (z : ℕ → ℕ) (d : ℕ) (c : Candidate α) : Prop :=
  formulaSet c.1 ⊆ formulaSet F ∧ (formulaSet c.1).card = z d ∧
  (clauseSet c.2).Nonempty ∧
  Sunflower.IsSunflowerWithCore (formulaSet c.1) (clauseSet c.2) ∧
  ∀ C ∈ formulaSet c.1, C.card = d

@[simp] theorem dedupLiterals_length (C : Clause α) :
    (dedupLiterals C).length = (clauseSet C).card := by
  have h := List.toFinset_card_of_nodup (dedupLiterals_nodup C)
  change (clauseSet (dedupLiterals C)).card = _ at h
  rw [clauseSet_dedupLiterals] at h
  exact h.symm

@[simp] theorem dedupClauses_length (F : Formula α) :
    (dedupClauses F).length = (formulaSet F).card := by
  have h := List.toFinset_card_of_nodup (dedupClauses_map_nodup F)
  change (formulaSet (dedupClauses F)).card = _ at h
  rw [formulaSet_dedupClauses, List.length_map] at h
  exact h.symm

theorem forall_formulaSet_iff (F : Formula α) (P : Finset α → Prop) :
    (∀ C ∈ formulaSet F, P C) ↔ ∀ C ∈ F, P (clauseSet C) := by
  constructor
  · intro h C hC
    exact h _ (mem_formulaSet.mpr ⟨C, hC, rfl⟩)
  · intro h C hC
    obtain ⟨D, hD, rfl⟩ := mem_formulaSet.mp hC
    exact h D hD

@[simp] theorem core_nonempty_iff (H : Clause α) :
    (clauseSet H).Nonempty ↔ H.isEmpty = false := by
  cases H with
  | nil => simp
  | cons x xs => simp

@[simp] theorem check_true_iff (F : Formula α) (z : ℕ → ℕ) (d : ℕ)
    (c : Candidate α) : check F z d c = true ↔ Good F z d c := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, any_equivalent_true,
    decide_eq_true_eq, dedupClauses_length, subset_true,
    dedupLiterals_length, Bool.or_eq_true, equivalent_true, clauseSet_intersection]
  constructor
  · rintro ⟨⟨⟨⟨hsub, hcard⟩, hnonempty⟩, hsets⟩, hpairs⟩
    refine ⟨?_, hcard, (core_nonempty_iff _).mpr (by simpa using hnonempty), ⟨?_, ?_⟩, ?_⟩
    · exact (forall_formulaSet_iff _ _).mpr hsub
    · exact (forall_formulaSet_iff _ _).mpr (fun C hC => (hsets C hC).1)
    · intro C hC D hD hne
      obtain ⟨C', hC', rfl⟩ := mem_formulaSet.mp hC
      obtain ⟨D', hD', rfl⟩ := mem_formulaSet.mp hD
      exact (hpairs C' hC' D' hD').resolve_left hne
    · exact (forall_formulaSet_iff _ _).mpr (fun C hC => (hsets C hC).2)
  · rintro ⟨hsub, hcard, hnonempty, ⟨hcore, hpairs⟩, hwidth⟩
    refine ⟨⟨⟨⟨?_, hcard⟩, (by simpa using (core_nonempty_iff _).mp hnonempty)⟩, ?_⟩, ?_⟩
    · exact (forall_formulaSet_iff _ _).mp hsub
    · intro C hC
      have hc : clauseSet C ∈ formulaSet c.1 := mem_formulaSet.mpr ⟨C, hC, rfl⟩
      exact ⟨hcore _ hc, hwidth _ hc⟩
    · intro C hC D hD
      by_cases he : clauseSet C = clauseSet D
      · exact Or.inl he
      · exact Or.inr (hpairs _ (mem_formulaSet.mpr ⟨C, hC, rfl⟩)
          _ (mem_formulaSet.mpr ⟨D, hD, rfl⟩) he)

/-- Cores are sublists of individual clauses; no formula powerset is generated. -/
def coreCandidates (F : Formula α) : List (Clause α) :=
  (enumerateCoreFamily F).values

/-- Form the Cartesian product by explicit map/append loops. The count charges
one recursive call and each map/append list-cell visit. -/
def pairLists {β γ : Type*} : List β → List γ → List (β × γ) × ℕ
  | [], _ => ([], 1)
  | x :: xs, ys =>
      let tail := pairLists xs ys
      (ys.map (fun y => (x, y)) ++ tail.1, tail.2 + 2 * ys.length + 1)

@[simp] theorem pairLists_values {β γ : Type*} (xs : List β) (ys : List γ) :
    (pairLists xs ys).1 = xs.flatMap (fun x => ys.map (fun y => (x, y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pairLists, ih]

@[simp] theorem pairLists_count {β γ : Type*} (xs : List β) (ys : List γ) :
    (pairLists xs ys).2 = xs.length * (2 * ys.length + 1) + 1 := by
  induction xs with
  | nil => simp [pairLists]
  | cons x xs ih => simp only [pairLists, ih, List.length_cons] <;> ring

/-- Structural generation work: recursive calls and map/append cell visits.
The extensional clause-deduplication comparisons are counted separately by the
measured CNF primitives; candidate predicate tests are also separate. -/
def buildCandidates (F : Formula α) (z : ℕ → ℕ) (d : ℕ) :
    List (Candidate α) × ℕ :=
  let families := enumerateFixed (z d) (dedupClauses F)
  let cores := enumerateCoreFamily F
  let pairs := pairLists families.values cores.values
  (pairs.1, families.calls + families.cells + cores.calls + cores.cells + pairs.2)

/-- Direct fixed-cardinality subfamily generation followed by core candidates. -/
def candidates (F : Formula α) (z : ℕ → ℕ) (d : ℕ) : List (Candidate α) :=
  (buildCandidates F z d).1

theorem candidates_eq (F : Formula α) (z : ℕ → ℕ) (d : ℕ) :
    candidates F z d = (enumerateFixed (z d) (dedupClauses F)).values.flatMap
      (fun G => (coreCandidates F).map (fun H => (G, H))) := by
  simp only [candidates, buildCandidates, pairLists_values, coreCandidates]

/-- Search one width and count actual calls to the complete Boolean predicate. -/
def searchAt (F : Formula α) (z : ℕ → ℕ) (d : ℕ) : Option (Candidate α) × ℕ :=
  scan (check F z d) (candidates F z d)

/-- Widths are visited in the fixed order 2, 3, ..., k. -/
def select (F : Formula α) (z : ℕ → ℕ) (k : ℕ) :
    Option (ℕ × Candidate α) × ℕ :=
  scanWidths (searchAt F z) 2 (k - 1)


/-- Restrict the extensionally deduplicated list to a specified finite family. -/
def subfamilyList (F : Formula α) (G : Finset (Finset α)) : Formula α :=
  (dedupClauses F).filter (fun C => decide (clauseSet C ∈ G))

theorem subfamilyList_sublist (F : Formula α) (G : Finset (Finset α)) :
    (subfamilyList F G).Sublist (dedupClauses F) := List.filter_sublist

theorem formulaSet_subfamilyList (F : Formula α) (G : Finset (Finset α))
    (hG : G ⊆ formulaSet F) : formulaSet (subfamilyList F G) = G := by
  ext C
  constructor
  · intro hC
    obtain ⟨D, hD, rfl⟩ := mem_formulaSet.mp hC
    exact of_decide_eq_true (List.mem_filter.mp hD).2
  · intro hC
    have hCF : C ∈ formulaSet (dedupClauses F) := by
      rw [formulaSet_dedupClauses]
      exact hG hC
    obtain ⟨D, hD, he⟩ := mem_formulaSet.mp hCF
    apply mem_formulaSet.mpr
    refine ⟨D, List.mem_filter.mpr ⟨hD, ?_⟩, he⟩
    exact decide_eq_true (he ▸ hC)

theorem subfamilyList_length (F : Formula α) (G : Finset (Finset α))
    (hG : G ⊆ formulaSet F) : (subfamilyList F G).length = G.card := by
  have hN : ((subfamilyList F G).map clauseSet).Nodup :=
    (dedupClauses_map_nodup F).sublist ((subfamilyList_sublist F G).map clauseSet)
  have hc := List.toFinset_card_of_nodup hN
  change (formulaSet (subfamilyList F G)).card = _ at hc
  rw [formulaSet_subfamilyList F G hG, List.length_map] at hc
  exact hc.symm

/-- A finite literal subset of a clause has a concrete sublist representative. -/
theorem exists_coreList {H : Finset α} {C : Clause α} (hHC : H ⊆ clauseSet C) :
    ∃ L : Clause α, L.Sublist C ∧ clauseSet L = H := by
  let L := C.filter (fun x => decide (x ∈ H))
  refine ⟨L, List.filter_sublist, ?_⟩
  ext x
  simp only [L, mem_clauseSet, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨mem_clauseSet.mp (hHC h), h⟩

/-- Every set-theoretic sunflower is represented by an enumerated list candidate. -/
theorem candidate_complete (F : Formula α) (z : ℕ → ℕ) (d : ℕ)
    (hz : 2 ≤ z d) {G : Finset (Finset α)} {H : Finset α}
    (hGF : G ⊆ formulaSet F) (hcard : G.card = z d) (hH : H.Nonempty)
    (hflower : Sunflower.IsSunflowerWithCore G H)
    (hwidth : ∀ C ∈ G, C.card = d) :
    ∃ c ∈ candidates F z d, Good F z d c := by
  have hGN : G.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨C, hCG⟩ := hGN
  obtain ⟨Craw, hCraw, hCeq⟩ := mem_formulaSet.mp (hGF hCG)
  have hHC : H ⊆ clauseSet Craw := by rw [hCeq]; exact hflower.1 C hCG
  obtain ⟨Hraw, hHraw, hHeq⟩ := exists_coreList hHC
  let Graw := subfamilyList F G
  have hGeq : formulaSet Graw = G := formulaSet_subfamilyList F G hGF
  have hGlen : Graw.length = z d := (subfamilyList_length F G hGF).trans hcard
  have hGmem : Graw ∈ (enumerateFixed (z d) (dedupClauses F)).values := by
    simpa using (List.mem_sublistsLen.mpr ⟨subfamilyList_sublist F G, hGlen⟩)
  have hHmem : Hraw ∈ coreCandidates F := by
    rw [coreCandidates, enumerateCoreFamily_values]
    apply List.mem_flatMap.mpr
    exact ⟨Craw, hCraw, List.mem_sublists'.mpr hHraw⟩
  refine ⟨(Graw, Hraw), ?_, ?_⟩
  · rw [candidates_eq]
    apply List.mem_flatMap.mpr
    exact ⟨Graw, hGmem, List.mem_map.mpr ⟨Hraw, hHmem, rfl⟩⟩
  · simp only [Good, hGeq, hHeq]
    exact ⟨hGF, hcard, hH, hflower, hwidth⟩

/-- The terminality criterion at a single width. -/
def FreeAt (F : Formula α) (z : ℕ → ℕ) (d : ℕ) : Prop :=
  Sunflower.NonemptyCoreSunflowerFree
    ((formulaSet F).filter (fun C => C.card = d)) (z d)

theorem searchAt_some (F : Formula α) (z : ℕ → ℕ) (d : ℕ) {c : Candidate α}
    (h : (searchAt F z d).1 = some c) :
    c ∈ candidates F z d ∧ Good F z d c := by
  obtain ⟨hmem, hcheck⟩ := scan_some (check F z d) (candidates F z d) h
  exact ⟨hmem, (check_true_iff F z d c).mp hcheck⟩

theorem searchAt_none_iff (F : Formula α) (z : ℕ → ℕ) (d : ℕ)
    (hz : 2 ≤ z d) : (searchAt F z d).1 = none ↔ FreeAt F z d := by
  rw [searchAt, scan_none_iff]
  constructor
  · intro h G hG hcard H hH hflower
    have hGF : G ⊆ formulaSet F := fun C hC => (Finset.mem_filter.mp (hG hC)).1
    have hw : ∀ C ∈ G, C.card = d := fun C hC => (Finset.mem_filter.mp (hG hC)).2
    obtain ⟨c, hc, hg⟩ := candidate_complete F z d hz hGF hcard hH hflower hw
    have ht := (check_true_iff F z d c).mpr hg
    have hf := h c hc
    simp [ht] at hf
  · intro h c hc
    cases ht : check F z d c with
    | false => rfl
    | true =>
        obtain ⟨hGF, hcard, hH, hflower, hw⟩ := (check_true_iff F z d c).mp ht
        exact False.elim (h (formulaSet c.1)
          (fun C hC => Finset.mem_filter.mpr ⟨hGF hC, hw C hC⟩)
          hcard (clauseSet c.2) hH hflower)

theorem select_some (F : Formula α) (z : ℕ → ℕ) (k : ℕ)
    (hz : ∀ d, 2 ≤ d → 2 ≤ z d) {d : ℕ} {c : Candidate α}
    (h : (select F z k).1 = some (d, c)) :
    2 ≤ d ∧ d ≤ k ∧ Good F z d c ∧
      ∀ j, 2 ≤ j → j < d → FreeAt F z j := by
  obtain ⟨hd, hdk, hfound, hmin⟩ := scanWidths_some (searchAt F z) 2 (k - 1) h
  refine ⟨hd, by omega, (searchAt_some F z d hfound).2, ?_⟩
  intro j hj hjd
  exact (searchAt_none_iff F z j (hz j hj)).mp (hmin j hj hjd)


@[simp] theorem clauseSet_difference (C H : Clause α) :
    clauseSet (C.filter (fun x => !(contains x H))) = clauseSet C \ clauseSet H := by
  ext x
  simp [Bool.eq_false_iff]

/-- Raw list-width assumption used in the enumeration bounds. -/
def RawWidthAtMost (k : ℕ) (F : Formula α) : Prop := ∀ C ∈ F, C.length ≤ k

end SubexponentialSAT.ExecSunflowerSearch

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Explicit costs for the executable clause loops

These routines return their result together with the number of charged events
in the displayed recursive execution. A recursive list-case inspection costs
one event; a literal equality test costs one further event. These are list-loop
and comparison units, **not** primitive bit-machine transitions. In particular,
`DecidableEq α` is an equality interface, not a unit-cost bit implementation.
No cost is attached to an arbitrary uninstrumented function.
-/

namespace SubexponentialSAT.ExecClauseCost

universe u v
variable {α : Type u} {β : Type v}

abbrev Measured (α : Type u) := α × ℕ

/-- Negation adds one Boolean operation. -/
def notM (p : Measured Bool) : Measured Bool := (!p.1, p.2 + 1)

@[simp] theorem notM_value (p : Measured Bool) : (notM p).1 = !p.1 := rfl

open SubexponentialSAT.BitProgram

/-- Fixed finite code comparing two bit strings destructively. Register 4 is the answer. -/
abbrev bitEqualityProgram : Program 5 2 10 where
  inputStack := 0
  outputStack := 0
  entry := 0
  code q := match q.val with
    | 0 => .pop 0 0 1 1
    | 1 => .pop 1 2 3 2
    | 2 => .bxor 4 1 3 3
    | 3 => .branch 4 8 4
    | 4 => .branch 1 5 7
    | 5 => .bxor 4 0 2 6
    | 6 => .branch 4 8 0
    | 7 => .set 4 true 9
    | 8 => .set 4 false 9
    | _ => .halt

def bitStacks (xs ys : List Bool) : Fin 2 → List Bool :=
  fun i => if i = 0 then xs else ys

def bitEqualityStart (r : Fin 5 → Bool) (xs ys : List Bool) : Cfg 5 2 10 :=
  ⟨some 0, r, bitStacks xs ys⟩

def poppedRegs (r : Fin 5 → Bool) (x y : Option Bool) : Fin 5 → Bool :=
  readRegs (readRegs r 0 1 x) 2 3 y

def bitEqualityEnd (r : Fin 5 → Bool) (xs ys : List Bool) (answer : Bool) : Cfg 5 2 10 :=
  ⟨none, Function.update r 4 answer, bitStacks xs ys⟩


end SubexponentialSAT.ExecClauseCost

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseCost39Lift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms
namespace SubexponentialSAT.ExecClauseCost
open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

/-- Fixed register ports for the membership routine's equality subroutine. -/
def membershipEqReg (i : Fin 5) : Fin 7 := Fin.castAdd 2 i

/-- Compare caller stack 1 with caller stack 3. -/
def membershipEqStack (i : Fin 2) : Fin 5 := if i = 0 then 1 else 3

abbrev membershipEqProgram : Program 7 5 10 :=
  SubexponentialSAT.ProgramLinking.liftProgram bitEqualityProgram membershipEqReg membershipEqStack

end SubexponentialSAT.ExecClauseCost

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_RecordPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! A reusable actual iterator over the project's framed-record representation.
The callback is a fixed structured program, whose executions are measured in the
same semantics as the parser and iterator. It is never an atomic semantic oracle.
-/

namespace SubexponentialSAT.RecordPrograms

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

structure Ports (r s : ℕ) where
  tag : Fin r
  present : Fin r
  found : Fin r
  source : Fin s
  payload : Fin s
  tag_ne_present : tag ≠ present
  found_ne_tag : found ≠ tag
  found_ne_present : found ≠ present
  source_ne_payload : source ≠ payload

def state {r s : ℕ} (p : Ports r s) (base : State r s)
    (tagValue presentValue foundValue : Bool) (sourceWord payloadWord : List Bool) :
    State r s :=
  ⟨Function.update (Function.update (Function.update base.regs p.tag tagValue)
      p.present presentValue) p.found foundValue,
    Function.update (Function.update base.stacks p.source sourceWord) p.payload payloadWord⟩

@[simp] theorem state_tag {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f : Bool) (src out : List Bool) : (state p base v pr f src out).regs p.tag = v := by
  simp [state, p.tag_ne_present, Ne.symm p.found_ne_tag]

@[simp] theorem state_present {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f : Bool) (src out : List Bool) : (state p base v pr f src out).regs p.present = pr := by
  simp [state, Ne.symm p.found_ne_present]

@[simp] theorem state_found {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f : Bool) (src out : List Bool) : (state p base v pr f src out).regs p.found = f := by
  simp [state]

@[simp] theorem state_source {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f : Bool) (src out : List Bool) : (state p base v pr f src out).stacks p.source = src := by
  simp [state, p.source_ne_payload]

@[simp] theorem state_payload {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f : Bool) (src out : List Bool) : (state p base v pr f src out).stacks p.payload = out := by
  simp [state]

@[simp] theorem state_state {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f v' pr' f' : Bool) (src out src' out' : List Bool) :
    state p (state p base v pr f src out) v' pr' f' src' out' =
      state p base v' pr' f' src' out' := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    by_cases hit : i = p.tag <;> by_cases hip : i = p.present <;>
      by_cases hif : i = p.found <;> simp [state, Function.update_apply, hit, hip, hif]
  · funext i
    by_cases his : i = p.source <;> by_cases hio : i = p.payload <;>
      simp [state, Function.update_apply, his, hio]

def registerMap {r s : ℕ} (p : Ports r s) (i : Fin 2) : Fin r :=
  if i = 0 then p.tag else p.present

def stackMap {r s : ℕ} (p : Ports r s) (i : Fin 2) : Fin s :=
  if i = 0 then p.source else p.payload

abbrev reader {r s : ℕ} (p : Ports r s) : Cmd r s :=
  .call (ProgramLinking.liftProgram ParserProgram.frameProgram (registerMap p) (stackMap p))

abbrev atom {r s : ℕ} (a : StructuredProgram.Atom r s) : Cmd r s := .base (.atom a)

abbrev body {r s : ℕ} (p : Ports r s) (callback : Cmd r s) : Cmd r s :=
  .seq (reader p) (.seq callback
    (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))))

abbrev loop {r s : ℕ} (p : Ports r s) (callback : Cmd r s) : Cmd r s :=
  .while p.tag (body p callback)

abbrev iterate {r s : ℕ} (p : Ports r s) (callback : Cmd r s) : Cmd r s :=
  .seq (atom (.set p.found false))
    (.seq (atom (.pop p.source p.tag p.present)) (loop p callback))

/-- The contract describes measured executions of the fixed callback code.
Only the actual parser and callback execute; the predicate and budget are specs. -/
abbrev CallbackContract {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop) : Prop :=
  ∀ (bits tail : List Bool) (base : State r s), invariant base →
    ∃ (n : ℕ) (next : State r s), n ≤ cost bits ∧ invariant next ∧
      Eval callback n (state p base false true false tail bits.reverse)
        (state p next false true (test bits) tail [])

def unread (test : List Bool → Bool) : List (List Bool) → List Bool → List Bool
  | [], suffix => suffix
  | bits :: rest, suffix =>
      if test bits then Encoding.encodeList id rest ++ suffix else unread test rest suffix

def budget (cost : List Bool → ℕ) : List (List Bool) → ℕ
  | [] => 0
  | bits :: rest => 6 * bits.length + cost bits + 7 + budget cost rest

def parserState (v pr : Bool) (src out : List Bool) : State 2 2 :=
  ⟨ParserProgram.pair v pr, ParserProgram.pair src out⟩

/-- State just after the outer list marker has been read. -/
def afterTag {r s : ℕ} (p : Ports r s) (base : State r s)
    (records : List (List Bool)) (suffix : List Bool) : State r s :=
  match records with
  | [] => state p base false true false suffix []
  | bits :: rest => state p base true true false
      (Encoding.frame bits ++ (Encoding.encodeList id rest ++ suffix)) []

/-- A callback contract that additionally records its change to auxiliary data. -/
abbrev CallbackContractWith {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) : Prop :=
  ∀ (bits tail : List Bool) (base : State r s), invariant base →
    ∃ (n : ℕ) (next : State r s), n ≤ cost bits ∧ invariant next ∧ effect bits base next ∧
      Eval callback n (state p base false true false tail bits.reverse)
        (state p next false true (test bits) tail [])

/-- The ordered auxiliary effects of all callbacks actually visited before
the first successful match, or until the list ends. -/
inductive Visits {r s : ℕ} (test : List Bool → Bool)
    (effect : List Bool → State r s → State r s → Prop) :
    List (List Bool) → State r s → State r s → Prop
  | nil (base) : Visits test effect [] base base
  | hit {bits rest base next} : test bits = true → effect bits base next →
      Visits test effect (bits :: rest) base next
  | miss {bits rest base middle next} : test bits = false → effect bits base middle →
      Visits test effect rest middle next → Visits test effect (bits :: rest) base next

/-- A typed callback only needs to execute on payloads satisfying its schema. -/
abbrev CallbackContractOn {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (validPayload : List Bool → Prop) : Prop :=
  ∀ (bits tail : List Bool) (base : State r s), validPayload bits → invariant base →
    ∃ (n : ℕ) (next : State r s), n ≤ cost bits ∧ invariant next ∧
      Eval callback n (state p base false true false tail bits.reverse)
        (state p next false true (test bits) tail [])

abbrev CallbackContractWithOn {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop)
    (validPayload : List Bool → Prop) : Prop :=
  ∀ (bits tail : List Bool) (base : State r s), validPayload bits → invariant base →
    ∃ (n : ℕ) (next : State r s), n ≤ cost bits ∧ invariant next ∧ effect bits base next ∧
      Eval callback n (state p base false true false tail bits.reverse)
        (state p next false true (test bits) tail [])

end SubexponentialSAT.RecordPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFMembership
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Encoded CNF membership building blocks

Fixed ports: source 0, reversed current payload 1, preserved reversed query 2,
query copy 3, and temporary stack 4. Register 4 is the answer; registers 5 and
6 are the outer-list tag and presence flag. Registers 0--3 are work bits.
-/

namespace SubexponentialSAT.ExecCNFMembership

open SubexponentialSAT.BitProgram
open SubexponentialSAT.StructuredCalls

abbrev Data := State 7 5

/-- The query remains on port 2; a forward-order copy is made on port 3. -/
abbrev copyQueryProgram : Program 7 5 8 := StackRoutines.copyProgram 2 3 4 0 1

def copied (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 2 3 d.stacks⟩

abbrev copyQuery : Cmd 7 5 := .call copyQueryProgram

/-- Clearing is an actual two-instruction loop followed by a halt/return. -/
abbrev clearProgram (port : Fin 5) : Program 7 5 3 := StackRoutines.clearProgram port 0 1

def cleared (port : Fin 5) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks port d.stacks⟩

abbrev clear (port : Fin 5) : Cmd 7 5 := .call (clearProgram port)

@[simp] theorem copied_stack_zero (d : Data) : (copied d).stacks 0 = d.stacks 0 := by
  simp [copied, StackRoutines.copyStacks]
@[simp] theorem copied_stack_one (d : Data) : (copied d).stacks 1 = d.stacks 1 := by
  simp [copied, StackRoutines.copyStacks]
@[simp] theorem copied_stack_two (d : Data) : (copied d).stacks 2 = d.stacks 2 := by
  simp [copied, StackRoutines.copyStacks]
@[simp] theorem copied_stack_three (d : Data) :
    (copied d).stacks 3 = d.stacks 2 ++ d.stacks 3 := by
  simp [copied, StackRoutines.copyStacks]
@[simp] theorem copied_stack_four (d : Data) : (copied d).stacks 4 = d.stacks 4 := by
  simp [copied, StackRoutines.copyStacks]
@[simp] theorem copied_reg_four (d : Data) : (copied d).regs 4 = d.regs 4 := by
  simp [copied, readRegs]
@[simp] theorem copied_reg_five (d : Data) : (copied d).regs 5 = d.regs 5 := by
  simp [copied, readRegs]
@[simp] theorem copied_reg_six (d : Data) : (copied d).regs 6 = d.regs 6 := by
  simp [copied, readRegs]

@[simp] theorem cleared_stack_self (port : Fin 5) (d : Data) :
    (cleared port d).stacks port = [] := by simp [cleared, StackRoutines.clearStacks]

@[simp] theorem cleared_reg_four (port : Fin 5) (d : Data) :
    (cleared port d).regs 4 = d.regs 4 := by simp [cleared, readRegs]
@[simp] theorem cleared_reg_five (port : Fin 5) (d : Data) :
    (cleared port d).regs 5 = d.regs 5 := by simp [cleared, readRegs]
@[simp] theorem cleared_reg_six (port : Fin 5) (d : Data) :
    (cleared port d).regs 6 = d.regs 6 := by simp [cleared, readRegs]


/-- Compare the parsed reversed payload against a fresh copy of the query,
then clear both inspected work strings, including early-mismatch residuals. -/
abbrev callback : Cmd 7 5 :=
  .seq copyQuery
    (.seq (.call SubexponentialSAT.ExecClauseCost.membershipEqProgram) (.seq (clear 1) (clear 3)))


/-- The runtime query is on stack 2; these ports are fixed for every query. -/
abbrev ports : RecordPrograms.Ports 7 5 where
  tag := 5
  present := 6
  found := 4
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def invariant (query : List Bool) (d : Data) : Prop :=
  d.stacks 2 = query.reverse ∧ d.stacks 3 = [] ∧ d.stacks 4 = []

def perRecordCost (query bits : List Bool) : ℕ := 20 * (bits.length + query.length + 1)


/-- The emitted bit is in stack 1. The encoded source is scanned destructively,
while stack 2 retains the reversed runtime query. -/
abbrev membership : Cmd 7 5 :=
  .seq (RecordPrograms.iterate ports callback) (RecordPrograms.atom (.push 1 4))

/-- This instruction table has fixed size, independent of both runtime inputs. -/
def membershipProgram := compiled membership 0 1

end SubexponentialSAT.ExecCNFMembership

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFSubset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual encoded clause subset testing

The fixed program uses ten Boolean registers and eight Boolean stacks. The
source clause is scanned destructively on stack 0. Stack 2 preserves the entire
encoded target clause. All comparisons use the proved encoded membership
program, after a real preserving copy of the target.
-/
namespace SubexponentialSAT.ExecCNFSubset
open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

abbrev Data := State 10 8

abbrev copyTargetProgram : Program 10 8 8 := StackRoutines.copyProgram 2 3 7 0 1

abbrev copied (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 2 3 d.stacks⟩

abbrev copyTarget : Cmd 10 8 := .call copyTargetProgram

abbrev clearProgram (port : Fin 8) : Program 10 8 3 := StackRoutines.clearProgram port 0 1

abbrev cleared (port : Fin 8) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks port d.stacks⟩

abbrev clear (port : Fin 8) : Cmd 10 8 := .call (clearProgram port)

def memberReg (i : Fin 7) : Fin 10 := Fin.castAdd 3 i

def memberStack (i : Fin 5) : Fin 8 :=
  match i.val with
  | 0 => 3
  | 1 => 4
  | 2 => 1
  | 3 => 5
  | _ => 6

def memberProgram := ProgramLinking.liftProgram
  ExecCNFMembership.membershipProgram memberReg memberStack

abbrev memberCall : Cmd 10 8 := .call memberProgram

/-- Remember that the current source literal is absent from the target. -/
abbrev mark (d : Data) : Data :=
  ⟨Function.update d.regs 9 (!d.regs 4), d.stacks⟩

/-- Each source literal invokes a real copy, encoded membership scan, and three
cleanup loops. The instruction sequence is independent of both clauses. -/
abbrev callback : Cmd 10 8 :=
  .seq copyTarget (.seq memberCall
    (.seq (RecordPrograms.atom (.bnot 9 4)) (.seq (clear 3) (.seq (clear 4) (clear 1)))))

def invariant (records : List (List Bool)) (d : Data) : Prop :=
  d.stacks 2 = Encoding.encodeList id records ∧ d.stacks 3 = [] ∧
    d.stacks 4 = [] ∧ d.stacks 5 = [] ∧ d.stacks 6 = [] ∧ d.stacks 7 = []

def perRecordCost (records : List (List Bool)) (bits : List Bool) : ℕ :=
  50 * (bits.length + 1) * ((Encoding.encodeList id records).length + 1)

/-- The outer iterator scans the source clause, stopping at its first literal
that the concrete membership program cannot find in the preserved target. -/
def ports : RecordPrograms.Ports 10 8 where
  tag := 7
  present := 8
  found := 9
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

/-- Invert the missing-literal flag and expose the answer as an output bit. -/
abbrev finish : Cmd 10 8 :=
  .seq (RecordPrograms.atom (.bnot 9 9)) (RecordPrograms.atom (.push 1 9))

abbrev subset : Cmd 10 8 := .seq (RecordPrograms.iterate ports callback) finish

/-- A single finite instruction table implements all runtime subset instances. -/
def subsetProgram := compiled subset 0 1

end SubexponentialSAT.ExecCNFSubset

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationsProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Preserving encoded clause relations

Two invocations of the concrete subset tester compute equivalence and strict
inclusion. The original encoded clauses occupy stacks 8 and 9 throughout;
stacks 0 through 7 are empty workspace at both boundaries. Registers 10 and
11 return equivalence and strict inclusion, respectively.
-/

namespace SubexponentialSAT.ExecClauseRelationsProgram

open BitProgram StructuredCalls

abbrev Data := State 12 10

def regPort (i : Fin 10) : Fin 12 := Fin.castAdd 2 i
def stackPort (i : Fin 8) : Fin 10 := Fin.castAdd 2 i
def original (i : Fin 2) : Fin 10 := Fin.natAdd 8 i

def restrict (d : Data) : State 10 8 := ⟨d.regs ∘ regPort, d.stacks ∘ stackPort⟩

def clean (d : Data) : Prop := ∀ i : Fin 8, d.stacks (stackPort i) = []

def subsetProgram := ProgramLinking.liftProgram ExecCNFSubset.subsetProgram regPort stackPort

def copied (src dst : Fin 10) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks src dst d.stacks⟩

abbrev copy (src dst : Fin 10) : Cmd 12 10 :=
  .call (StackRoutines.copyProgram src dst 7 0 1)

def cleared (port : Fin 10) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks port d.stacks⟩

abbrev clear (port : Fin 10) : Cmd 12 10 := .call (StackRoutines.clearProgram port 0 1)

abbrev compare (i j : Fin 2) : Cmd 12 10 :=
  .seq (copy (original i) 0) (.seq (copy (original j) 2)
    (.seq (.call subsetProgram) (.seq (clear 0) (.seq (clear 1) (clear 2)))))

def compareBound (source target : List (List Bool)) : ℕ :=
  80 * ((Encoding.encodeList id source).length + 1) *
    ((Encoding.encodeList id target).length + 1)

def saved (d : Data) : Data :=
  ⟨Function.update d.regs 11 (d.regs 9), d.stacks⟩

abbrev save : Cmd 12 10 := RecordPrograms.atom (.copy 11 9)

abbrev combine : Cmd 12 10 :=
  .seq (RecordPrograms.atom (.band 10 11 9))
    (.seq (RecordPrograms.atom (.bnot 9 9)) (RecordPrograms.atom (.band 11 11 9)))

def combined (d : Data) : Data :=
  (StructuredProgram.Atom.band 11 11 9).eval
    ((StructuredProgram.Atom.bnot 9 9).eval ((StructuredProgram.Atom.band 10 11 9).eval d))

@[simp] theorem combined_stacks (d : Data) : (combined d).stacks = d.stacks := rfl

@[simp] theorem combined_equivalent (d : Data) :
    (combined d).regs 10 = (d.regs 11 && d.regs 9) := by
  simp [combined, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr]

@[simp] theorem combined_strict (d : Data) :
    (combined d).regs 11 = (d.regs 11 && !d.regs 9) := by
  simp [combined, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr]

@[simp] theorem combined_reverse (d : Data) : (combined d).regs 9 = !d.regs 9 := by
  simp [combined, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr]

abbrev command : Cmd 12 10 :=
  .seq (compare 0 1) (.seq save (.seq (compare 1 0) combine))

/-- One finite instruction table serves every pair of encoded clauses. -/
def program := compiled command 8 0

def bound (source target : List (List Bool)) : ℕ :=
  160 * ((Encoding.encodeList id source).length + 1) *
    ((Encoding.encodeList id target).length + 1) + 5

end SubexponentialSAT.ExecClauseRelationsProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_RecordMappedPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual record iteration over encoded logical values

The instruction sequence is `RecordPrograms.iterate`. The contract below is
required only for payloads emitted by the supplied encoder. It does not ask a
callback for correct behavior on malformed encodings, and it does not install
the encoder, test, or cost function as a machine instruction.
-/

namespace SubexponentialSAT.RecordMappedPrograms

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls SubexponentialSAT.RecordPrograms

variable {α : Type*} {r s : ℕ}

abbrev Contract (p : Ports r s) (callback : Cmd r s) (enc : α → List Bool)
    (test : α → Bool) (cost : α → ℕ) (invariant : State r s → Prop) : Prop :=
  ∀ (a : α) (tail : List Bool) (base : State r s), invariant base →
    ∃ (n : ℕ) (next : State r s), n ≤ cost a ∧ invariant next ∧
      Eval callback n (state p base false true false tail (enc a).reverse)
        (state p next false true (test a) tail [])

def unread (enc : α → List Bool) (test : α → Bool) : List α → List Bool → List Bool
  | [], suffix => suffix
  | a :: rest, suffix =>
      if test a then Encoding.encodeList enc rest ++ suffix else unread enc test rest suffix

def budget (enc : α → List Bool) (cost : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: rest => 6 * (enc a).length + cost a + 7 + budget enc cost rest

def afterTag (p : Ports r s) (enc : α → List Bool) (base : State r s)
    (values : List α) (suffix : List Bool) : State r s :=
  match values with
  | [] => state p base false true false suffix []
  | a :: rest => state p base true true false
      (Encoding.frame (enc a) ++ (Encoding.encodeList enc rest ++ suffix)) []

end SubexponentialSAT.RecordMappedPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationScan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual clause-relation scans over encoded formulas

All modes use a fixed finite Boolean program. An outer record iterator parses
each encoded clause, then invokes the concrete preserving clause-relation
program. The query clause is preserved for callers that subsequently emit it.
-/
namespace SubexponentialSAT.ExecClauseRelationScan
open BitProgram StructuredCalls

abbrev Clause := List (List Bool)
abbrev Formula := List Clause
abbrev Data := State 15 12

def encodeClause (C : Clause) : List Bool := Encoding.encodeList id C

inductive Mode
  | equivalent
  | strictSubset
  | missingCore
  deriving DecidableEq

def test (mode : Mode) (C Q : Clause) : Bool :=
  match mode with
  | .equivalent => ExecCNF.equivalent C Q
  | .strictSubset => ExecCNF.strictSubset C Q
  | .missingCore => !(ExecCNF.subset Q C)

def resultRegister : Mode → Fin 15
  | .equivalent => 10
  | .strictSubset => 11
  | .missingCore => 9

def regPort (i : Fin 12) : Fin 15 := Fin.castAdd 3 i
def stackPort (i : Fin 10) : Fin 12 := Fin.castAdd 2 i

def restrict (d : Data) : State 12 10 := ⟨d.regs ∘ regPort, d.stacks ∘ stackPort⟩

def relationProgram := ProgramLinking.liftProgram
  ExecClauseRelationsProgram.program regPort stackPort

def clean (d : Data) : Prop := ∀ i : Fin 8, d.stacks (Fin.castAdd 4 i) = []

abbrev transferProgram : Program 15 12 4 := StackRoutines.transferProgram 11 8 0 1

def transferred (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks 11 8 d.stacks⟩

abbrev transfer : Cmd 15 12 := .call transferProgram

abbrev clearCandidate : Cmd 15 12 := .call (StackRoutines.clearProgram 8 0 1)

def cleared (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks 8 d.stacks⟩

def marked (mode : Mode) (d : Data) : Data :=
  ⟨Function.update d.regs 14 (d.regs (resultRegister mode)), d.stacks⟩

abbrev callback (mode : Mode) : Cmd 15 12 :=
  .seq transfer (.seq (.call relationProgram)
    (.seq (RecordPrograms.atom (.copy 14 (resultRegister mode))) clearCandidate))

def invariant (Q : Clause) (d : Data) : Prop :=
  d.stacks 9 = encodeClause Q ∧ ∀ i : Fin 9, d.stacks (Fin.castAdd 3 i) = []

def perClauseCost (Q : Clause) (bits : List Bool) : ℕ :=
  180 * (bits.length + 1) * ((encodeClause Q).length + 1)

def ports : RecordPrograms.Ports 15 12 where
  tag := 12
  present := 13
  found := 14
  source := 10
  payload := 11
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def encodeFormula (F : Formula) : List Bool := Encoding.encodeList encodeClause F

abbrev command (mode : Mode) : Cmd 15 12 :=
  .seq (RecordPrograms.iterate ports (callback mode)) (RecordPrograms.atom (.push 11 14))

/-- All runtime clauses and list lengths are stored in Boolean stacks; only
the three-element mode is selected when the fixed program is built. -/
def program (mode : Mode) := compiled (command mode) 10 11

def bound (F : Formula) (Q : Clause) : ℕ :=
  400 * ((encodeClause Q).length + 1) * ((encodeFormula F).length + 1) + 1

end SubexponentialSAT.ExecClauseRelationScan

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationScanPreserve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! A preserving wrapper for repeated clause-vs-formula scans. A real copy of
the full formula is scanned, and its residual copy is explicitly cleared. -/
namespace SubexponentialSAT.ExecClauseRelationScan.Preserving
open BitProgram StructuredCalls

abbrev Data := State 15 13

def stackPort (i : Fin 12) : Fin 13 := Fin.castAdd 1 i
def restrict (d : Data) : State 15 12 := ⟨d.regs, d.stacks ∘ stackPort⟩

def scanner (mode : Mode) := ProgramLinking.liftProgram
  (ExecClauseRelationScan.program mode) id stackPort

abbrev copyFormula : Cmd 15 13 := .call (StackRoutines.copyProgram 12 10 8 0 1)

def copied (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 12 10 d.stacks⟩

abbrev clearSource : Cmd 15 13 := .call (StackRoutines.clearProgram 10 0 1)

def cleared (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks 10 d.stacks⟩

abbrev command (mode : Mode) : Cmd 15 13 :=
  .seq copyFormula (.seq (.call (scanner mode)) clearSource)

def invariant (F : Formula) (Q : Clause) (d : Data) : Prop :=
  d.stacks 12 = encodeFormula F ∧ ExecClauseRelationScan.invariant Q (restrict d) ∧
    d.stacks 10 = []

def bound (F : Formula) (Q : Clause) : ℕ :=
  512 * ((encodeClause Q).length + 1) * ((encodeFormula F).length + 1)

def program (mode : Mode) := compiled (command mode) 12 11

end SubexponentialSAT.ExecClauseRelationScan.Preserving

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationScanEncoding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Exact natural-code interfaces for the fixed encoded relation scanner. -/
namespace SubexponentialSAT.ExecClauseRelationScan
open BitProgram StructuredCalls

def codeClause (C : List ℕ) : Clause := C.map Encoding.encodeNat
def codeFormula (F : List (List ℕ)) : Formula := F.map codeClause

def codeTest (mode : Mode) (C Q : List ℕ) : Bool :=
  match mode with
  | .equivalent => ExecCNF.equivalent C Q
  | .strictSubset => ExecCNF.strictSubset C Q
  | .missingCore => !(ExecCNF.subset Q C)

end SubexponentialSAT.ExecClauseRelationScan

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpFrontend
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Syntactic frontend for the variable-parameter SAT algorithm

The external input declares `n` Boolean coordinates. We first normalize the
finite CNF, then enumerate only its syntactically appearing coordinates in
increasing order. The resulting coordinate set is retained through all later
branching; this frontend is not reapplied at sparsification leaves.

All constructions inspect finite syntax. No satisfiability test, choice of a
satisfying assignment, or noncomputable enumeration is used by `prepare`.
-/

namespace SubexponentialSAT.SubexpFrontend

open SAT

section Rename

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

def renameLiteral (f : V → W) (l : Literal V) : Literal W :=
  ⟨f l.variable, l.positive⟩

omit [DecidableEq V] [DecidableEq W] in
@[simp] theorem eval_renameLiteral (f : V → W) (l : Literal V) (a : W → Bool) :
    (renameLiteral f l).eval a = l.eval (a ∘ f) := rfl

omit [DecidableEq V] [DecidableEq W] in
@[simp] theorem renameLiteral_negate (f : V → W) (l : Literal V) :
    renameLiteral f l.negate = (renameLiteral f l).negate := rfl

end Rename

/-- Explicit finite universe of signed literals, including the empty-variable case. -/
def allLiterals (n : ℕ) : Finset (Literal (Fin n)) :=
  (Finset.univ : Finset (Fin n × Bool)).image fun x => ⟨x.1, x.2⟩

@[simp] theorem mem_allLiterals {n : ℕ} (l : Literal (Fin n)) : l ∈ allLiterals n := by
  rcases l with ⟨v, p⟩
  exact Finset.mem_image.mpr ⟨(v, p), Finset.mem_univ _, rfl⟩

/-- Pull a clause back along a variable map by scanning the finite new literal universe. -/
def pullClause {n m : ℕ} (f : Fin m → Fin n) (C : Clause (Fin n)) : Clause (Fin m) :=
  (allLiterals m).filter fun l => renameLiteral f l ∈ C

@[simp] theorem mem_pullClause {n m : ℕ} (f : Fin m → Fin n)
    (C : Clause (Fin n)) (l : Literal (Fin m)) :
    l ∈ pullClause f C ↔ renameLiteral f l ∈ C := by
  simp [pullClause]

/-- The variables appearing in an explicit finite formula. -/
def appearing {n : ℕ} (F : CNF (Fin n)) : Finset (Fin n) :=
  F.biUnion fun C => C.image Literal.variable

@[simp] theorem mem_appearing {n : ℕ} (F : CNF (Fin n)) (v : Fin n) :
    v ∈ appearing F ↔ ∃ C ∈ F, ∃ l ∈ C, l.variable = v := by
  simp [appearing]

/-- Increasing enumeration, implemented by finite sorting and index lookup. -/
def activeEquiv {n : ℕ} (F : CNF (Fin n)) :
    Fin (appearing F).card ≃o {v // v ∈ appearing F} :=
  (appearing F).orderIsoOfFin rfl

def oldVariable {n : ℕ} (F : CNF (Fin n)) (v : Fin (appearing F).card) : Fin n :=
  (activeEquiv F v).val

/-- Dense renaming, without another semantic simplification. -/
def compress {n : ℕ} (F : CNF (Fin n)) : CNF (Fin (appearing F).card) :=
  F.image (pullClause (oldVariable F))

/-- The number of coordinates retained by the actual frontend. -/
def numVariables {n : ℕ} (F : CNF (Fin n)) : ℕ :=
  (appearing (SAT.normalize F)).card

/-- Canonical preprocessing. The first component is the post-normalization
appearing-variable count, not the possibly larger declared input count. -/
def prepare {n : ℕ} (F : CNF (Fin n)) : (m : ℕ) × CNF (Fin m) :=
  ⟨numVariables F, compress (SAT.normalize F)⟩

/-- No answer bits are attached: the prepared input is exactly the existing
canonical structural encoding. -/
def prepareCode {n : ℕ} (F : CNF (Fin n)) : List Bool :=
  Encoding.encodeFormula (prepare F)

/-- Flip the polarity bit, retaining the variable index. -/
def negateCode (c : ℕ) : ℕ :=
  2 * (c / 2) + if c % 2 = 1 then 0 else 1

@[simp] theorem prepareCode_length {n : ℕ} (F : CNF (Fin n)) :
    (prepareCode F).length = Encoding.formulaBitLength (prepare F).2 := rfl

end SubexponentialSAT.SubexpFrontend

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpPostfixControl
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Concrete postfix instruction dispatch and literal push

The fixed prefix tags are push `0`, add `10`, and multiply `11`.
A push tag is followed by an `Encoding.frame` coefficient payload. End of
the code stack ends the instruction stream. The base dispatcher exposes
explicit service exits. The linked program implements literal push through
the actual frame parser and a Boolean-stack encoding loop; scalar arithmetic
remains at explicit service boundaries.

Registers: 0 last bit, 1 successful-pop flag, 2 binary-operation flag.
Stacks: 0 serialized code, 1 unary operand depth, 2 framed operand data.
The operand data stack is preserved throughout dispatch. On a successful
dispatch the depth stack has already been adjusted for the pending service.
The linked literal service uses stack 3 as initially empty scratch and returns
to dispatch with that scratch empty and the framed operand list updated.
-/

namespace SubexponentialSAT.SubexpPostfixControl

open BitProgram

abbrev triple {α : Type*} (a b c : α) : Fin 3 → α :=
  fun i => if i = 0 then a else if i = 1 then b else c

@[simp] theorem triple_zero {α : Type*} (a b c : α) : triple a b c 0 = a := rfl
@[simp] theorem triple_one {α : Type*} (a b c : α) : triple a b c 1 = b := rfl
@[simp] theorem triple_two {α : Type*} (a b c : α) : triple a b c 2 = c := rfl

@[simp] theorem update_triple_zero {α : Type*} (a b c d : α) :
    Function.update (triple a b c) 0 d = triple d b c := by
  funext i
  fin_cases i <;> simp [triple]

@[simp] theorem update_triple_one {α : Type*} (a b c d : α) :
    Function.update (triple a b c) 1 d = triple a d c := by
  funext i
  fin_cases i <;> simp [triple]

@[simp] theorem update_triple_two {α : Type*} (a b c d : α) :
    Function.update (triple a b c) 2 d = triple a b d := by
  funext i
  fin_cases i <;> simp [triple]

/-- Entry to a payload parser followed by a framed operand push. -/
def pushService : Fin 20 := 15
/-- Entry to the scalar addition service on the top two framed operands. -/
def addService : Fin 20 := 16
/-- Entry to the scalar multiplication service on the top two framed operands. -/
def mulService : Fin 20 := 17
def doneExit : Fin 20 := 18
def errorExit : Fin 20 := 19

/-- Twenty labels, three one-bit registers, and three Boolean stacks. -/
abbrev program : Program 3 3 20 where
  inputStack := 0
  outputStack := 2
  entry := 0
  code q := match q.val with
    | 0 => .pop 0 0 1 1
    | 1 => .branch 1 2 doneExit
    | 2 => .branch 0 5 3
    | 3 => .set 0 true 4
    | 4 => .push 1 0 pushService
    | 5 => .pop 0 0 1 6
    | 6 => .branch 1 7 errorExit
    | 7 => .copy 2 0 8
    | 8 => .pop 1 0 1 9
    | 9 => .branch 1 10 errorExit
    | 10 => .pop 1 0 1 11
    | 11 => .branch 1 12 errorExit
    | 12 => .set 0 true 13
    | 13 => .push 1 0 14
    | 14 => .branch 2 mulService addService
    | _ => .halt

@[simp] theorem pushService_halt : program.code pushService = .halt := rfl
@[simp] theorem addService_halt : program.code addService = .halt := rfl
@[simp] theorem mulService_halt : program.code mulService = .halt := rfl
@[simp] theorem doneExit_halt : program.code doneExit = .halt := rfl
@[simp] theorem errorExit_halt : program.code errorExit = .halt := rfl

/-! ## Serialization of the existing postfix instruction type -/

/-! ## Literal-push service with the framed-list operand ABI -/

abbrev quadruple {α : Type*} (a b c d : α) : Fin 4 → α :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

@[simp] theorem quadruple_zero {α : Type*} (a b c d : α) : quadruple a b c d 0 = a := rfl
@[simp] theorem quadruple_one {α : Type*} (a b c d : α) : quadruple a b c d 1 = b := rfl
@[simp] theorem quadruple_two {α : Type*} (a b c d : α) : quadruple a b c d 2 = c := rfl
@[simp] theorem quadruple_three {α : Type*} (a b c d : α) : quadruple a b c d 3 = d := rfl

@[simp] theorem update_quadruple_zero {α : Type*} (a b c d e : α) :
    Function.update (quadruple a b c d) 0 e = quadruple e b c d := by
  funext i; fin_cases i <;> simp [quadruple]
@[simp] theorem update_quadruple_one {α : Type*} (a b c d e : α) :
    Function.update (quadruple a b c d) 1 e = quadruple a e c d := by
  funext i; fin_cases i <;> simp [quadruple]
@[simp] theorem update_quadruple_two {α : Type*} (a b c d e : α) :
    Function.update (quadruple a b c d) 2 e = quadruple a b e d := by
  funext i; fin_cases i <;> simp [quadruple]
@[simp] theorem update_quadruple_three {α : Type*} (a b c d e : α) :
    Function.update (quadruple a b c d) 3 e = quadruple a b c e := by
  funext i; fin_cases i <;> simp [quadruple]

abbrev cfg4 {l : ℕ} (pc : Option (Fin l)) (value present operation : Bool)
    (code depth operands scratch : List Bool) : Cfg 3 4 l :=
  ⟨pc, triple value present operation, quadruple code depth operands scratch⟩

def parserRegister : Fin 2 → Fin 3 := Fin.castAdd 1
def parserStack (i : Fin 2) : Fin 4 := if i = 0 then 0 else 3
def parserLabel : Fin 7 → Fin 17 := Fin.castAdd 10

/-- The first seven labels are the actual relocated frame parser. The remaining
labels rebuild the escaped payload from its reverse and add the list cons tag. -/
def literalService : Program 3 4 17 where
  inputStack := 0
  outputStack := 2
  entry := 0
  code := Fin.addCases (motive := fun _ : Fin (7 + 10) => Instr 3 4 17)
    (fun pc : Fin 7 => ProgramLinking.relocateInstr parserRegister parserStack parserLabel
      (some 7) (ParserProgram.frameProgram.code pc))
    (fun pc : Fin 10 => match pc.val with
      | 0 => .set 0 false 8
      | 1 => .push 2 0 9
      | 2 => .pop 3 0 1 10
      | 3 => .branch 1 11 14
      | 4 => .push 2 0 12
      | 5 => .set 0 true 13
      | 6 => .push 2 0 9
      | 7 => .set 0 true 15
      | 8 => .push 2 0 16
      | _ => .halt)

@[simp] theorem literalService_code7 : literalService.code 7 = .set 0 false 8 := rfl
@[simp] theorem literalService_code8 : literalService.code 8 = .push 2 0 9 := rfl
@[simp] theorem literalService_code9 : literalService.code 9 = .pop 3 0 1 10 := rfl
@[simp] theorem literalService_code10 : literalService.code 10 = .branch 1 11 14 := rfl
@[simp] theorem literalService_code11 : literalService.code 11 = .push 2 0 12 := rfl
@[simp] theorem literalService_code12 : literalService.code 12 = .set 0 true 13 := rfl
@[simp] theorem literalService_code13 : literalService.code 13 = .push 2 0 9 := rfl
@[simp] theorem literalService_code14 : literalService.code 14 = .set 0 true 15 := rfl
@[simp] theorem literalService_code15 : literalService.code 15 = .push 2 0 16 := rfl
@[simp] theorem literalService_code16 : literalService.code 16 = .halt := rfl

/-- Escaped data without the final false delimiter. -/
def escapeBits : List Bool → List Bool
  | [] => []
  | b :: bs => true :: b :: escapeBits bs

/-- The control program retains its label range; the literal service follows it. -/
def controlLabel : Fin 20 → Fin 37 := Fin.castAdd 17
def controlStack : Fin 3 → Fin 4 := Fin.castAdd 1
def literalLabel : Fin 17 → Fin 37 := Fin.natAdd 20

/-- Concrete linkage: only push calls the literal service, whose halt is replaced
by a return to dispatch. Add/multiply remain explicit service boundaries. -/
def pushLoopProgram : Program 3 4 37 where
  inputStack := 0
  outputStack := 2
  entry := 0
  code := Fin.addCases (motive := fun _ : Fin (20 + 17) => Instr 3 4 37)
    (fun pc : Fin 20 =>
      if pc = pushService then .goto (literalLabel 0)
      else ProgramLinking.relocateInstr id controlStack controlLabel none (program.code pc))
    (fun pc : Fin 17 =>
      ProgramLinking.relocateInstr id id literalLabel (some 0) (literalService.code pc))

@[simp] theorem pushLoop_code0 : pushLoopProgram.code 0 = .pop 0 0 1 1 := rfl
@[simp] theorem pushLoop_code1 : pushLoopProgram.code 1 = .branch 1 2 18 := rfl
@[simp] theorem pushLoop_code2 : pushLoopProgram.code 2 = .branch 0 5 3 := rfl
@[simp] theorem pushLoop_code3 : pushLoopProgram.code 3 = .set 0 true 4 := rfl
@[simp] theorem pushLoop_code4 : pushLoopProgram.code 4 = .push 1 0 15 := rfl
@[simp] theorem pushLoop_code15 : pushLoopProgram.code 15 = .goto 20 := rfl

end SubexponentialSAT.SubexpPostfixControl

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNormalizeProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Concrete syntax routines for CNF normalization

This module begins the machine implementation of normalization with the
complement-query operation used in tautology testing. `negateProgram` is one
fixed finite instruction table. It scans a unary literal code in pairs and
emits the code with its polarity flipped. Unbounded data stays on the stacks.

The theorems count actual `BitProgram.step` transitions. Full formula
deduplication, tautology filtering, and absorption are separate obligations;
this routine is not presented as the completed normalization algorithm.
-/

namespace SubexponentialSAT.SubexpNormalizeProgram

open BitProgram
open ParserProgram (cfg)

/-- A unary code `2*v+b` is transformed into `2*v+(1-b)`. Stack 0 is
input, stack 1 is output, and both Boolean registers are cleared on return.
The output accumulator is preserved as a suffix. -/
abbrev negateProgram : Program 2 2 15 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code q := match q.val with
    | 0 => .set 0 false 1
    | 1 => .push 1 0 2
    | 2 => .pop 0 0 1 3
    | 3 => .branch 1 4 12
    | 4 => .branch 0 5 10
    | 5 => .pop 0 0 1 6
    | 6 => .branch 1 7 12
    | 7 => .branch 0 8 12
    | 8 => .push 1 0 9
    | 9 => .push 1 0 2
    | 10 => .set 0 true 11
    | 11 => .push 1 0 12
    | 12 => .set 0 false 13
    | 13 => .set 1 false 14
    | _ => .halt

/-- The exact running time depends only on the scanned code length and parity. -/
def negateSteps (c : ℕ) : ℕ := 8 * (c / 2) + 10 + c % 2

/-! ## Actual record-filter output step

The predicate's result occupies register 2. The following fixed callback
consumes the reversed record on stack 3, prepends its framed representation to
stack 2 exactly when selected, and resets the iterator's flags. Its two other
stacks are preserved. Computing the selection bit is a separate operation.
-/

def filterState (value present selected : Bool)
    (source work output payload : List Bool) : StructuredProgram.State 3 4 :=
  ⟨SubexpPostfixControl.triple value present selected,
    SubexpPostfixControl.quadruple source work output payload⟩

/-- Enter the proved frame writer directly at its fixed encoding entry. -/
abbrev emitRecordProgram : Program 3 4 17 :=
  { SubexpPostfixControl.literalService with inputStack := 3, entry := 7 }

abbrev discardRecordProgram : Program 3 4 3 := StackRoutines.clearProgram 3 0 1

abbrev resetFilterFlags : StructuredProgram.Cmd 3 4 :=
  .seq (.atom (.set 0 false)) (.seq (.atom (.set 1 true)) (.atom (.set 2 false)))

abbrev emitIfSelected : StructuredCalls.Cmd 3 4 :=
  .seq (.ite 2 (.call emitRecordProgram) (.call discardRecordProgram))
    (.base resetFilterFlags)

def emitIfSelectedSteps (selected : Bool) (bits : List Bool) : ℕ :=
  if selected then 5 * bits.length + 11 else 2 * bits.length + 7

def emitIfSelectedProgram := StructuredCalls.compiled emitIfSelected 3 2

/-! ## A complete record-order reversal pass

Prepending accepted records reverses their order. This second, unconditional
pass restores the order required by `List.filter` and the executable
sparsifier. It reverses the records, never the bits within a record.
-/

def filterPorts : RecordPrograms.Ports 3 4 where
  tag := 0
  present := 1
  found := 2
  source := 0
  payload := 3
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

abbrev emitEveryRecord : StructuredCalls.Cmd 3 4 :=
  .seq (.base (.atom (.set 2 true))) emitIfSelected

def PrependEffect (bits : List Bool)
    (before after : StructuredProgram.State 3 4) : Prop :=
  after.stacks 1 = before.stacks 1 ∧
    after.stacks 2 = true :: (Encoding.frame bits ++ before.stacks 2)

@[simp] theorem unread_false (records : List (List Bool)) (suffix : List Bool) :
    RecordPrograms.unread (fun _ => false) records suffix = suffix := by
  induction records with
  | nil => rfl
  | cons bits records ih => simpa [RecordPrograms.unread] using ih

abbrev reverseRecordsCmd : StructuredCalls.Cmd 3 4 :=
  RecordPrograms.iterate filterPorts emitEveryRecord

def reverseRecordsProgram := StructuredCalls.compiled reverseRecordsCmd 0 2

/-! ## Exact-order contract for the full normalization filter

The selection callback in the following theorem is a fixed structured
program with measured executions. No procedure is manufactured from the
mathematical predicate. Once that callback is supplied, the theorem tracks
the output of the actual generic record iterator, including record order.
-/

def FilterEffect {r s : ℕ} (output : Fin s) (keep : List Bool → Bool)
    (bits : List Bool) (before after : StructuredProgram.State r s) : Prop :=
  after.stacks output =
    if keep bits then true :: (Encoding.frame bits ++ before.stacks output)
    else before.stacks output

end SubexponentialSAT.SubexpNormalizeProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseFilterReverse
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Shared actual record reversal for the clause-filter storage layout. -/

namespace SubexponentialSAT.ExecClauseFilterReverse

open BitProgram StructuredCalls

abbrev Regs := Fin 15 → Bool
abbrev Data := State 15 16

def state (regs : Regs) (source output payload : List Bool) : Data :=
  ⟨regs, ![[], [], [], [], [], [], [], [], [], [], [], [], [], source, output, payload]⟩

def flags (regs : Regs) (value present found : Bool) : Regs :=
  Function.update (Function.update (Function.update regs 0 value) 1 present) 14 found

def regPort : Fin 3 → Fin 15 := ![0, 1, 14]
def stackPort : Fin 4 → Fin 16 := ![14, 9, 13, 15]

def program := ProgramLinking.liftProgram
  SubexpNormalizeProgram.reverseRecordsProgram regPort stackPort
abbrev command : Cmd 15 16 := .call program

end SubexponentialSAT.ExecClauseFilterReverse

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseFiltersProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Exact-order clause filters on encoded formulas

The relation scanner occupies stacks 0--12. The outer record pass uses stack
13 for unread records, stack 14 for the reversed output record list, and stack
15 for the reversed current payload. Two stack transfers put a clause into the
scanner and return it to the existing frame emitter.
-/


namespace SubexponentialSAT.ExecClauseFiltersProgram

open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula Mode encodeClause encodeFormula test)

abbrev Regs := Fin 15 → Bool
abbrev Data := StructuredProgram.State 15 16

def smallState (regs : Regs) (query answer master : List Bool) :
    StructuredProgram.State 15 13 :=
  ⟨regs, ![[], [], [], [], [], [], [], [], [], query, [], answer, master]⟩

def state (regs : Regs) (query answer master source output payload : List Bool) : Data :=
  ⟨regs, ![[], [], [], [], [], [], [], [], [], query, [], answer, master,
    source, output, payload]⟩

def scanStack (i : Fin 13) : Fin 16 := Fin.castAdd 3 i

abbrev scan (mode : Mode) : Cmd 15 16 :=
  .call (ProgramLinking.liftProgram (ExecClauseRelationScan.Preserving.program mode) id scanStack)

abbrev transfer (source target : Fin 16) : Cmd 15 16 :=
  .call (StackRoutines.transferProgram source target 0 1)

def transferred (source target : Fin 16) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks source target d.stacks⟩

abbrev clear (port : Fin 16) : Cmd 15 16 := .call (StackRoutines.clearProgram port 0 1)

def cleared (port : Fin 16) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks port d.stacks⟩

def reset (regs : Regs) : Regs := readRegs regs 0 1 none

def flags (regs : Regs) (value present selected : Bool) : Regs :=
  Function.update (Function.update (Function.update regs 0 value) 1 present) 14 selected

@[simp] theorem flags_self (regs : Regs) : flags regs (regs 0) (regs 1) (regs 14) = regs := by
  funext i
  by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h14 : i = 14 <;>
    simp_all [flags]

def emitRegs : Fin 3 → Fin 15 := ![0, 1, 14]
def emitStacks : Fin 4 → Fin 16 := ![13, 9, 14, 15]

abbrev emit : Cmd 15 16 :=
  .call (ProgramLinking.liftProgram SubexpNormalizeProgram.emitIfSelectedProgram emitRegs emitStacks)

abbrev callback (mode : Mode) : Cmd 15 16 :=
  .seq (transfer 15 9) (.seq (scan mode) (.seq (clear 11)
    (.seq (transfer 9 15) (.seq (.base (.atom (.bnot 14 14))) emit))))

def callbackBound (F : Formula) (Q : Clause) : ℕ :=
  ExecClauseRelationScan.Preserving.bound F Q + 11 * (encodeClause Q).length + 25

def ports : RecordPrograms.Ports 15 16 where
  tag := 0
  present := 1
  found := 14
  source := 13
  payload := 15
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def invariant (F : Formula) (d : Data) : Prop :=
  ∃ regs source output payload, d = state regs [] [] (encodeFormula F) source output payload

def decodeClause (bits : List Bool) : Option Clause := do
  let (fields, rest) ← ProgramEncoding.readRecords bits
  if rest.isEmpty then some fields else none

@[simp] theorem decodeClause_encodeClause (Q : Clause) :
    decodeClause (encodeClause Q) = some Q := by
  change (do
    let (fields, rest) ← ProgramEncoding.readRecords (ProgramEncoding.encodeRecords Q)
    if rest.isEmpty then some fields else none) = some Q
  simp

def keep (mode : Mode) (F : Formula) (bits : List Bool) : Bool :=
  match decodeClause bits with
  | some Q => !(F.any (fun C => test mode C Q))
  | none => false

@[simp] theorem keep_encodeClause (mode : Mode) (F : Formula) (Q : Clause) :
    keep mode F (encodeClause Q) = !(F.any (fun C => test mode C Q)) := by
  simp [keep]

def ClausePayload (bits : List Bool) : Prop := ∃ Q : Clause, bits = encodeClause Q

def perClauseCost (F : Formula) (bits : List Bool) : ℕ :=
  600 * ((encodeFormula F).length + 1) * (bits.length + 1)

def formulaRecords (F : Formula) : List (List Bool) := F.map encodeClause

def filtered (mode : Mode) (master F : Formula) : Formula :=
  F.filter (fun Q => !(master.any (fun C => test mode C Q)))

abbrev filterScan (mode : Mode) : Cmd 15 16 := RecordPrograms.iterate ports (callback mode)

abbrev copyMaster : Cmd 15 16 := .call (StackRoutines.copyProgram 13 12 9 0 1)

abbrev pushFalse (stack : Fin 16) : Cmd 15 16 :=
  .seq (RecordPrograms.atom (.set 0 false)) (RecordPrograms.atom (.push stack 0))

def pushed (stack : Fin 16) (d : Data) : Data :=
  ⟨Function.update d.regs 0 false, Function.update d.stacks stack (false :: d.stacks stack)⟩

end SubexponentialSAT.ExecClauseFiltersProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseSelfFilterProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Complete fixed-master clause filtering

This wrapper performs the actual initial copy, record scan, cleanup, and
record-order restoration. Its input and output are on stack 13; every other
stack is empty at both boundaries.
-/

namespace SubexponentialSAT.ExecClauseFiltersProgram

open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula Mode encodeClause encodeFormula test)


abbrev selfFilter (mode : Mode) : Cmd 15 16 :=
  .seq copyMaster (.seq (pushFalse 14) (.seq (filterScan mode)
    (.seq (clear 12) (.seq (pushFalse 13) ExecClauseFilterReverse.command))))

def Ready (d : Data) : Prop := ∀ i : Fin 16, i ≠ 13 → d.stacks i = []

def selfFilterProgram (mode : Mode) := compiled (selfFilter mode) 13 13

end SubexponentialSAT.ExecClauseFiltersProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_InsertionInvariant
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Degree bounds for live inserted clauses

The state remembers only the still-live clauses inserted on a branch.  Initial
clauses may have arbitrary degree.  A batch inserts at most one clause per
literal, and every inserted clause is shorter than the selected branching width.
A concrete finite trace preserves the degree bound whenever the minimum-width
rule supplies the smaller-width bound for the full parent formula.
-/

namespace SubexponentialSAT.InsertionInvariant

universe u

abbrev Family (α : Type u) := Finset (Finset α)

variable {α : Type u} [DecidableEq α]

/-- Choosing minimum width excludes the stipulated sunflower at every smaller
width where the branching rule is defined. -/
def MinimumWidth (z : ℕ → ℕ) (F : Family α) (d : ℕ) : Prop :=
  ∀ j, 2 ≤ j → j < d →
    SubexponentialSAT.Sunflower.NonemptyCoreSunflowerFree (F.filter fun C => C.card = j) (z j)

end SubexponentialSAT.InsertionInvariant

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_RemovalCharging
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Appendix A.2: charging removals to smaller insertions

The trace below records finite clause families before and after each replacement.
The cumulative insertion counter counts events, not distinct clauses.  Its
accounting identity therefore does not assume that reinsertion is impossible.
-/

namespace SubexponentialSAT.RemovalCharging

open scoped BigOperators

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

abbrev Family (α : Type*) := Finset (Finset α)

def widthCount (F : Family α) (j : ℕ) : ℕ :=
  (F.filter fun C => C.card = j).card

def widthLiteralDegree (F : Family α) (j : ℕ) (a : α) : ℕ :=
  (F.filter fun C => C.card = j ∧ a ∈ C).card

/-- A finite replacement trace.  All fields are local properties of actual
finite sets; no cumulative counting conclusion is assumed. -/
structure Trace (α : Type*) [DecidableEq α] (T : ℕ) where
  formula : ℕ → Family α
  inserted : ℕ → Family α
  next_subset : ∀ t < T, formula (t + 1) ⊆ formula t ∪ inserted t
  inserted_live : ∀ t < T, inserted t ⊆ formula (t + 1)
  fresh : ∀ t < T, Disjoint (formula t) (inserted t)
  inserted_nonempty : ∀ t < T, ∀ Q ∈ inserted t, Q.Nonempty
  removed_subset : ∀ t < T, ∀ C ∈ formula t,
    C ∉ formula (t + 1) → ∃ Q ∈ inserted t, Q ⊂ C

namespace Trace

variable {T : ℕ} (tr : Trace α T)

/-- Clauses introduced by the trace that are still alive. Root clauses start
untracked; survival is tested against the actual next formula. -/
def live : ℕ → Family α
  | 0 => ∅
  | t + 1 => (live t ∩ tr.formula (t + 1)) ∪ tr.inserted t

@[simp] theorem live_zero : tr.live 0 = ∅ := rfl

@[simp] theorem live_succ (t : ℕ) :
    tr.live (t + 1) = (tr.live t ∩ tr.formula (t + 1)) ∪ tr.inserted t := rfl

/-- Cumulative individual insertion events, including clauses later removed. -/
def insertions (t j : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, widthCount (tr.inserted s) j

def removed (t : ℕ) : Family α := tr.live t \ tr.formula (t + 1)

def removals (t j : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, widthCount (tr.removed s) j

end Trace

section SATLiteralUniverse

variable {V : Type*} [DecidableEq V] [Fintype V] {T : ℕ}

/-- An explicit finite universe containing the two signs of every variable. -/
def literalUniverse : Finset (SAT.Literal V) :=
  Finset.univ.image fun p : V × Bool => ⟨p.1, p.2⟩

end SATLiteralUniverse

end SubexponentialSAT.RemovalCharging

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_Sparsify
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Deterministic sunflower sparsification

The selector enumerates fixed-cardinality subfamilies of the input and subclauses
of input clauses.  It uses the concrete syntax ordering from `Encoding`, rather
than a semantic choice oracle.  Recursive calls decrease total literal mass.
-/

namespace SubexponentialSAT.Sparsify

open SAT
open scoped BigOperators

variable {n : ℕ}

/-- A chosen branch includes all of its independently checked local facts. -/
structure Choice (F : CNF (Fin n)) (z : ℕ → ℕ) (k : ℕ) where
  width : ℕ
  width_ge : 2 ≤ width
  width_le : width ≤ k
  flower : SunflowerBranch.Sunflower (Fin n) width
  present : SunflowerBranch.clauses flower.core flower.petals ⊆ F
  size : flower.petals.card = z width
  minimum : InsertionInvariant.MinimumWidth z F width

end SubexponentialSAT.Sparsify

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecSparsifyWorklist
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Executable depth-first worklist traversal for sparsification

The traversal manipulates a list of pending inputs explicitly. It never builds
the specification tree while running. A decreasing mass supplies a finite fuel
bound; the fuel loop halts as soon as the worklist is empty. The specification
tree is used only to prove the exact number of visited nodes.
-/

namespace SubexponentialSAT.ExecSparsifyWorklist

variable {α : Type*}

/-- A computable binary branching operation with a strict mass decrease in
each child. The decrease proof is erased by execution. -/
structure Branching (α : Type*) where
  split : α → Option (α × α)
  mass : α → ℕ
  decreases : ∀ x a b, split x = some (a, b) → mass a < mass x ∧ mass b < mass x

def potential (mass : α → ℕ) (pending : List α) : ℕ :=
  (pending.map fun x => 3 ^ mass x).sum

@[simp] theorem potential_nil (mass : α → ℕ) : potential mass [] = 0 := rfl

@[simp] theorem potential_cons (mass : α → ℕ) (x : α) (xs : List α) :
    potential mass (x :: xs) = 3 ^ mass x + potential mass xs := rfl

/-- A specification tree for one input, built by well-founded recursion on
the literal-mass measure. It is not materialized by `run`. -/
def tree (branch : Branching α) (x : α) : BranchTree.Tree :=
  match _h : branch.split x with
  | none => .leaf
  | some (a, b) => .branch (tree branch a) (tree branch b)
termination_by branch.mass x
decreasing_by
  · exact (branch.decreases x a b _h).1
  · exact (branch.decreases x a b _h).2

def forestNodes (branch : Branching α) (xs : List α) : ℕ :=
  (xs.map fun x => (tree branch x).nodeCount).sum

@[simp] theorem forestNodes_nil (branch : Branching α) : forestNodes branch [] = 0 := rfl

@[simp] theorem forestNodes_cons (branch : Branching α) (x : α) (xs : List α) :
    forestNodes branch (x :: xs) = (tree branch x).nodeCount + forestNodes branch xs := rfl

section MeasuredTraversal

/-- Measured callbacks return both their actual result and their event count. -/
abbrev Evaluator (α : Type*) := α → Option (α × α) × ℕ

/-- Exact event cost of a specification node, including the worklist's own
case/constructor events. It is defined from the executed callback counts. -/
def nodeEvents (branch : Branching α) (eval : Evaluator α) (x : α) : ℕ :=
  match h : branch.split x with
  | none => (eval x).2 + 5
  | some (a, b) => (eval x).2 + 6 + nodeEvents branch eval a + nodeEvents branch eval b
termination_by branch.mass x
decreasing_by
  · exact (branch.decreases x a b h).1
  · exact (branch.decreases x a b h).2

def forestEvents (branch : Branching α) (eval : Evaluator α) (xs : List α) : ℕ :=
  (xs.map (nodeEvents branch eval)).sum

@[simp] theorem forestEvents_nil (branch : Branching α) (eval : Evaluator α) :
    forestEvents branch eval [] = 0 := rfl

@[simp] theorem forestEvents_cons (branch : Branching α) (eval : Evaluator α)
    (x : α) (xs : List α) :
    forestEvents branch eval (x :: xs) = nodeEvents branch eval x + forestEvents branch eval xs := rfl

end MeasuredTraversal

section ExecutableSelection

variable {n : ℕ}

abbrev Formula (n : ℕ) := ExecCNF.Formula (SAT.Literal (Fin n))

/-- A list-only pass removing repeated literals from each clause. -/
def cleanLiterals (F : Formula n) : Formula n := F.map ExecCNF.dedupLiterals

@[simp] theorem cleanLiterals_set (F : Formula n) :
    ExecCNF.formulaSet (cleanLiterals F) = ExecCNF.formulaSet F := by
  ext C
  simp only [ExecCNF.mem_formulaSet, cleanLiterals, List.mem_map]
  constructor
  · rintro ⟨D, ⟨E, hE, rfl⟩, hD⟩
    exact ⟨E, hE, by simpa using hD⟩
  · rintro ⟨D, hD, hC⟩
    exact ⟨ExecCNF.dedupLiterals D, ⟨D, hD, rfl⟩, by simpa using hC⟩

/-- Reconstruct the finite-set branch witness from the actual executable
selector's successful Boolean checks and minimum-width scan. -/
def choiceOfSelected (F : Formula n) (z : ℕ → ℕ) (k : ℕ)
    (hz : ∀ d, 2 ≤ d → 2 ≤ z d) {d : ℕ}
    {c : ExecSunflowerSearch.Candidate (SAT.Literal (Fin n))}
    (h : (ExecSunflowerSearch.select F z k).1 = some (d, c)) :
    Sparsify.Choice (ExecCNF.formulaSet F) z k := by
  have hs := ExecSunflowerSearch.select_some F z k hz h
  have hg := hs.2.2.1
  let s := SunflowerBranch.Sunflower.ofClauses
    (ExecCNF.formulaSet c.1) (ExecCNF.clauseSet c.2) d hg.2.2.1
    (by simpa only [hg.2.1] using hz d hs.1) hg.2.2.2.1.1
    hg.2.2.2.1.2 hg.2.2.2.2
  refine ⟨d, hs.1, hs.2.1, s, ?_, ?_, ?_⟩
  · simpa only [s, SunflowerBranch.Sunflower.ofClauses_selected] using hg.1
  · simpa only [s, SunflowerBranch.Sunflower.ofClauses,
      SunflowerBranch.petalFamily_card hg.2.2.2.1.1] using hg.2.1
  · exact hs.2.2.2

@[simp] theorem choiceOfSelected_core (F : Formula n) (z : ℕ → ℕ) (k : ℕ)
    (hz : ∀ d, 2 ≤ d → 2 ≤ z d) {d : ℕ}
    {c : ExecSunflowerSearch.Candidate (SAT.Literal (Fin n))}
    (h : (ExecSunflowerSearch.select F z k).1 = some (d, c)) :
    (choiceOfSelected F z k hz h).flower.core = ExecCNF.clauseSet c.2 := rfl

@[simp] theorem choiceOfSelected_petals (F : Formula n) (z : ℕ → ℕ) (k : ℕ)
    (hz : ∀ d, 2 ≤ d → 2 ≤ z d) {d : ℕ}
    {c : ExecSunflowerSearch.Candidate (SAT.Literal (Fin n))}
    (h : (ExecSunflowerSearch.select F z k).1 = some (d, c)) :
    (choiceOfSelected F z k hz h).flower.petals =
      SunflowerBranch.petalFamily (ExecCNF.formulaSet c.1) (ExecCNF.clauseSet c.2) := rfl

/-- Normalize once at input. The last cleanup is semantically redundant but
makes the raw-width invariant explicit at the worklist interface. -/
def normalizedInput (F : Formula n) : Formula n :=
  cleanLiterals (ExecCNF.normalize SAT.Literal.negate F)

end ExecutableSelection

end SubexponentialSAT.ExecSparsifyWorklist

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecQuantitativeSparsify
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Quantitative bounds for the executable list sparsifier

This module instantiates the actual list search and depth-first worklist at the
arithmetically selected inverse budget. The finite-set view of each output is
used only for SAT semantics. Node visits are counted by the actual worklist;
they are not presented as primitive bit-machine transitions.
-/

namespace SubexponentialSAT.ExecQuantitativeSparsify

open SAT

variable {n : ℕ}

abbrev Formula (n : ℕ) := ExecCNF.Formula (Literal (Fin n))

/-- The fixed syntactic order on the literals of a clause. -/
def literalList (C : Clause (Fin n)) : List (Literal (Fin n)) :=
  let r := fun a b : Literal (Fin n) => Encoding.literalCode a ≤ Encoding.literalCode b
  letI : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  letI : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  letI : Std.Antisymm r :=
    ⟨fun _ _ h h' => Encoding.literalCode_injective (le_antisymm h h')⟩
  C.sort r

/-- The fixed syntactic order on clauses, independent of their truth values. -/
def orderedClauses (F : CNF (Fin n)) : List (Clause (Fin n)) :=
  let r := fun C D : Clause (Fin n) => Encoding.clauseNumbers C ≤ Encoding.clauseNumbers D
  letI : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  letI : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  letI : Std.Antisymm r :=
    ⟨fun _ _ h h' => Encoding.clauseNumbers_injective (le_antisymm h h')⟩
  F.sort r

/-- A concrete list representation of the typed input formula. -/
def formulaList (F : CNF (Fin n)) : Formula n :=
  (orderedClauses F).map literalList

def encodeRawFormula (F : Formula n) : List Bool :=
  Encoding.encodeList (Encoding.encodeList Encoding.encodeNat)
    (F.map (List.map Encoding.literalCode))

@[simp] theorem literalList_set (C : Clause (Fin n)) :
    ExecCNF.clauseSet (literalList C) = C := by
  simp [ExecCNF.clauseSet, literalList]

@[simp] theorem literalList_length (C : Clause (Fin n)) :
    (literalList C).length = C.card := by simp [literalList]

@[simp] theorem mem_orderedClauses (F : CNF (Fin n)) (C : Clause (Fin n)) :
    C ∈ orderedClauses F ↔ C ∈ F := by simp [orderedClauses]

@[simp] theorem formulaList_set (F : CNF (Fin n)) :
    ExecCNF.formulaSet (formulaList F) = F := by
  ext C
  simp [ExecCNF.mem_formulaSet, formulaList]

@[simp] theorem formulaList_length (F : CNF (Fin n)) :
    (formulaList F).length = F.card := by simp [formulaList, orderedClauses]

end SubexponentialSAT.ExecQuantitativeSparsify

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFCodeTransport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Exact list transport through literal codes

These equalities preserve clause order and the last-occurrence conventions.
They connect the encoded normalization programs to the typed executable CNF
operations, rather than identifying only their finite-set semantics.
-/

namespace SubexponentialSAT.ExecCNFCodeTransport

open ExecCNF

universe u v
variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]

@[simp] theorem contains_map (f : α → β) (hf : Function.Injective f)
    (x : α) (C : Clause α) : contains (f x) (C.map f) = contains x C := by
  induction C with
  | nil => rfl
  | cons y ys ih => simp [contains, hf.eq_iff, ih]

@[simp] theorem subset_map (f : α → β) (hf : Function.Injective f)
    (C D : Clause α) : subset (C.map f) (D.map f) = subset C D := by
  induction C with
  | nil => rfl
  | cons x xs ih => simp [subset, contains_map f hf, ih]

@[simp] theorem equivalent_map (f : α → β) (hf : Function.Injective f)
    (C D : Clause α) : equivalent (C.map f) (D.map f) = equivalent C D := by
  simp [equivalent, subset_map f hf]

@[simp] theorem strictSubset_map (f : α → β) (hf : Function.Injective f)
    (C D : Clause α) : strictSubset (C.map f) (D.map f) = strictSubset C D := by
  simp [strictSubset, subset_map f hf]

@[simp] theorem dedupLiterals_map (f : α → β) (hf : Function.Injective f)
    (C : Clause α) : dedupLiterals (C.map f) = (dedupLiterals C).map f := by
  induction C with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, dedupLiterals, contains_map f hf]
      split <;> simp_all

@[simp] theorem dedupClauses_map (f : α → β) (hf : Function.Injective f)
    (F : Formula α) : dedupClauses (F.map (List.map f)) =
      (dedupClauses F).map (List.map f) := by
  induction F with
  | nil => rfl
  | cons C F ih =>
      simp only [List.map_cons, dedupClauses, List.any_map, Function.comp_def,
        equivalent_map f hf]
      split <;> simp_all

@[simp] theorem cleanLiterals_map (f : α → β) (hf : Function.Injective f)
    (F : Formula α) : cleanLiterals (F.map (List.map f)) =
      (cleanLiterals F).map (List.map f) := by
  simp [cleanLiterals, List.map_map, Function.comp_def, dedupLiterals_map f hf]

@[simp] theorem tautology_map (f : α → β) (hf : Function.Injective f)
    (negα : α → α) (negβ : β → β) (hn : ∀ x, f (negα x) = negβ (f x))
    (C : Clause α) : tautology negβ (C.map f) = tautology negα C := by
  simp only [tautology, List.any_map, Function.comp_def, ← hn, contains_map f hf]

end SubexponentialSAT.ExecCNFCodeTransport

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecLiteralDedupProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual stable literal deduplication

The fixed program tests each record against the remaining records, retains its
last occurrence, and restores record order. All membership, copy, emission,
and reversal calls are concrete finite programs with measured executions.
-/

namespace SubexponentialSAT.ExecLiteralDedupProgram

open BitProgram StructuredCalls

abbrev Data := State 10 8

abbrev ports : RecordPrograms.Ports 10 8 where
  tag := 7
  present := 8
  found := 9
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def Clean (d : Data) : Prop :=
  d.stacks 3 = [] ∧ d.stacks 4 = [] ∧ d.stacks 5 = [] ∧
    d.stacks 6 = [] ∧ d.stacks 7 = []

abbrev copySuffixProgram : Program 10 8 8 := StackRoutines.copyProgram 0 3 7 0 1
abbrev copySuffix : Cmd 10 8 := .call copySuffixProgram
def copied (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 0 3 d.stacks⟩

def emitReg (i : Fin 3) : Fin 10 := if i = 0 then 7 else if i = 1 then 8 else 9
def emitStack (i : Fin 4) : Fin 8 :=
  if i = 0 then 0 else if i = 1 then 7 else if i = 2 then 2 else 1

def emitProgram := ProgramLinking.liftProgram
  SubexpNormalizeProgram.emitIfSelectedProgram emitReg emitStack
abbrev emitCall : Cmd 10 8 := .call emitProgram

abbrev selectMissing : Cmd 10 8 := .base (.atom (.bnot 9 4))
def selectedState (d : Data) : Data := ⟨Function.update d.regs 9 (!(d.regs 4)), d.stacks⟩

abbrev callback : Cmd 10 8 :=
  .seq copySuffix (.seq ExecCNFSubset.memberCall (.seq selectMissing
    (.seq (ExecCNFSubset.clear 3) (.seq (ExecCNFSubset.clear 4) emitCall))))

def callbackBound (bits : List Bool) (rest : List (List Bool)) : ℕ :=
  (20 * bits.length + 39) * (Encoding.encodeList id rest).length + 5 * bits.length + 28

@[simp] theorem clean_state (base : Data) (v pr f : Bool) (src payload : List Bool) :
    Clean (RecordPrograms.state ports base v pr f src payload) ↔ Clean base := by
  simp [Clean, RecordPrograms.state ]

@[simp] theorem state_output (base : Data) (v pr f : Bool) (src payload : List Bool) :
    (RecordPrograms.state ports base v pr f src payload).stacks 2 = base.stacks 2 := by
  simp [RecordPrograms.state ]

/-- The suffix-dependent cost counts the actual complete callback at each
record; the parser and loop-control costs are included separately. -/
def budget : List (List Bool) → ℕ
  | [] => 0
  | bits :: rest => 6 * bits.length + callbackBound bits rest + 7 + budget rest

abbrev scan : Cmd 10 8 := RecordPrograms.iterate ports callback

def reverseStack (i : Fin 4) : Fin 8 :=
  if i = 0 then 2 else if i = 1 then 7 else if i = 2 then 0 else 1

def reverseProgram := ProgramLinking.liftProgram
  SubexpNormalizeProgram.reverseRecordsProgram emitReg reverseStack
abbrev reverseCall : Cmd 10 8 := .call reverseProgram

abbrev pushFalse (stack : Fin 8) : Cmd 10 8 :=
  .seq (RecordPrograms.atom (.set 0 false)) (RecordPrograms.atom (.push stack 0))

def pushed (stack : Fin 8) (d : Data) : Data :=
  ⟨Function.update d.regs 0 false, Function.update d.stacks stack (false :: d.stacks stack)⟩

/-- The complete routine uses its input stack again for the final ordered
output. Its reversed accumulator and every work stack finish empty. -/
abbrev dedup : Cmd 10 8 := .seq (pushFalse 2) (.seq scan (.seq (pushFalse 0) reverseCall))

def Ready (d : Data) : Prop := Clean d ∧ d.stacks 1 = [] ∧ d.stacks 2 = []

def dedupProgram := compiled dedup 0 0

end SubexponentialSAT.ExecLiteralDedupProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseDedupProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# A fixed program for last-occurrence clause deduplication

The current clause is compared with the unread suffix using actual set
equivalence of its literal records. The suffix copy is cleared after each
query, and the final record reversal restores the prescribed clause order.
-/

namespace SubexponentialSAT.ExecClauseDedupProgram

open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula encodeClause encodeFormula)
open ExecClauseFiltersProgram (Regs Data state reset flags)

def workPort (i : Fin 13) : Fin 16 := Fin.castAdd 3 i

@[simp] theorem workPort_ne_source (i : Fin 13) : workPort i ≠ 13 := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 13 at hv
  omega

@[simp] theorem workPort_ne_output (i : Fin 13) : workPort i ≠ 14 := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 14 at hv
  omega

@[simp] theorem workPort_ne_payload (i : Fin 13) : workPort i ≠ 15 := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 15 at hv
  omega

def Clean (d : Data) : Prop := ∀ i : Fin 13, d.stacks (workPort i) = []

abbrev copySuffix : Cmd 15 16 := .call (StackRoutines.copyProgram 13 12 9 0 1)

abbrev callback : Cmd 15 16 := .seq copySuffix
  (.seq (ExecClauseFiltersProgram.callback .equivalent) (ExecClauseFiltersProgram.clear 12))

def callbackBound (rest : Formula) (clause : Clause) : ℕ :=
  ExecClauseFiltersProgram.callbackBound rest clause + 9 * (encodeFormula rest).length + 8

def ports : RecordPrograms.Ports 15 16 where
  tag := 0
  present := 1
  found := 14
  source := 13
  payload := 15
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

@[simp] theorem clean_state (base : Data) (v pr f : Bool) (src payload : List Bool) :
    Clean (RecordPrograms.state ports base v pr f src payload) ↔ Clean base := by
  simp [Clean, RecordPrograms.state, ports]

@[simp] theorem state_output (base : Data) (v pr f : Bool) (src payload : List Bool) :
    (RecordPrograms.state ports base v pr f src payload).stacks 14 = base.stacks 14 := by
  simp [RecordPrograms.state, ports]

def budget : Formula → ℕ
  | [] => 0
  | clause :: rest => 6 * (encodeClause clause).length + callbackBound rest clause + 7 + budget rest

abbrev scan : Cmd 15 16 := RecordPrograms.iterate ports callback

abbrev reverseCall : Cmd 15 16 := ExecClauseFilterReverse.command

abbrev pushFalse (stack : Fin 16) : Cmd 15 16 :=
  .seq (RecordPrograms.atom (.set 0 false)) (RecordPrograms.atom (.push stack 0))

def pushed (stack : Fin 16) (d : Data) : Data :=
  ⟨Function.update d.regs 0 false, Function.update d.stacks stack (false :: d.stacks stack)⟩

def Ready (d : Data) : Prop := ∀ i : Fin 16, i ≠ 13 → d.stacks i = []

/-- Both sentinels and the final outer reversal are actual instructions. -/
abbrev command : Cmd 15 16 := .seq (pushFalse 14) (.seq scan (.seq (pushFalse 13) reverseCall))

def program := compiled command 13 13

def formulaCode (formula : List (List ℕ)) : List Bool :=
  Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) formula

end SubexponentialSAT.ExecClauseDedupProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCleanLiteralsProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual clausewise literal cleanup

Each framed clause is decoded, passed to the fixed literal-deduplication
program, and framed again. An outer record reversal restores clause order.
The finite control is independent of the input formula and its clause sizes.
-/

namespace SubexponentialSAT.ExecCleanLiteralsProgram

open BitProgram StructuredCalls

abbrev Data := State 13 11
def clauseCode (clause : List ℕ) : List Bool := Encoding.encodeList Encoding.encodeNat clause
def formulaCode (formula : List (List ℕ)) : List Bool := Encoding.encodeList clauseCode formula

def bankReg (i : Fin 10) : Fin 13 := Fin.castAdd 3 i
def bankStack (i : Fin 8) : Fin 11 := Fin.natAdd 3 i

@[simp] theorem bankStack_zero : bankStack 0 = 3 := rfl
@[simp] theorem bankStack_eq_zero (i : Fin 8) : bankStack i = 3 ↔ i = 0 := by
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp [bankStack] at hv
    omega
  · rintro rfl
    rfl

@[simp] theorem bankStack_ne_zero (i : Fin 8) : bankStack i ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [bankStack] at hv

@[simp] theorem bankStack_ne_one (i : Fin 8) : bankStack i ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  simp [bankStack] at hv
  omega

@[simp] theorem bankStack_ne_two (i : Fin 8) : bankStack i ≠ 2 := by
  intro h
  have hv := congrArg Fin.val h
  simp [bankStack] at hv
  omega

def Clean (d : Data) : Prop := ∀ i : Fin 8, d.stacks (bankStack i) = []

def literalProgram := ProgramLinking.liftProgram
  ExecLiteralDedupProgram.dedupProgram bankReg bankStack
abbrev literalCall : Cmd 13 11 := .call literalProgram

abbrev transfer (src dst : Fin 11) : Cmd 13 11 := .call (StackRoutines.transferProgram src dst 0 1)
def transferred (src dst : Fin 11) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks src dst d.stacks⟩

def emitReg (i : Fin 3) : Fin 13 := Fin.natAdd 10 i
def emitStack (i : Fin 4) : Fin 11 :=
  if i = 0 then 0 else if i = 1 then 10 else if i = 2 then 2 else 1

def emitProgram := ProgramLinking.liftProgram
  SubexpNormalizeProgram.emitIfSelectedProgram emitReg emitStack
abbrev emitCall : Cmd 13 11 := .call emitProgram

abbrev select : Cmd 13 11 := RecordPrograms.atom (.set 12 true)
def selected (d : Data) : Data := ⟨Function.update d.regs 12 true, d.stacks⟩

abbrev callback : Cmd 13 11 :=
  .seq (transfer 1 3) (.seq literalCall (.seq (transfer 3 1) (.seq select emitCall)))

def ports : RecordPrograms.Ports 13 11 where
  tag := 10
  present := 11
  found := 12
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

@[simp] theorem clean_state (base : Data) (v pr f : Bool) (src payload : List Bool) :
    Clean (RecordPrograms.state ports base v pr f src payload) ↔ Clean base := by
  simp [Clean, RecordPrograms.state, ports]

@[simp] theorem state_output (base : Data) (v pr f : Bool) (src payload : List Bool) :
    (RecordPrograms.state ports base v pr f src payload).stacks 2 = base.stacks 2 := by
  simp [RecordPrograms.state, ports]

def budget : List (List ℕ) → ℕ
  | [] => 0
  | clause :: rest => 6 * (clauseCode clause).length +
      160 * ((clauseCode clause).length + 1) ^ 2 + 7 + budget rest

abbrev scan : Cmd 13 11 := RecordPrograms.iterate ports callback

def reverseStack (i : Fin 4) : Fin 11 :=
  if i = 0 then 2 else if i = 1 then 10 else if i = 2 then 0 else 1

def reverseProgram := ProgramLinking.liftProgram
  SubexpNormalizeProgram.reverseRecordsProgram emitReg reverseStack
abbrev reverseCall : Cmd 13 11 := .call reverseProgram

abbrev pushFalse (stack : Fin 11) : Cmd 13 11 :=
  .seq (RecordPrograms.atom (.set 0 false)) (RecordPrograms.atom (.push stack 0))

def pushed (stack : Fin 11) (d : Data) : Data :=
  ⟨Function.update d.regs 0 false, Function.update d.stacks stack (false :: d.stacks stack)⟩

def Ready (d : Data) : Prop := Clean d ∧ d.stacks 1 = [] ∧ d.stacks 2 = []

/-- One fixed program maps literal cleanup over every clause and restores
the original clause order. No formula-dependent control table is used. -/
abbrev clean : Cmd 13 11 := .seq (pushFalse 2) (.seq scan (.seq (pushFalse 0) reverseCall))

end SubexponentialSAT.ExecCleanLiteralsProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNegatedQueryProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Preserving complemented-literal queries

The clause iterator supplies a literal's unary word in reverse order. This
fixed program preserves that query on stack 0 and writes the reversed unary
word for the opposite literal on stack 1. Stacks 2 and 3 are empty workspaces
on entry and return. All costs below count actual finite-program transitions.
-/

namespace SubexponentialSAT.SubexpNegatedQueryProgram

open BitProgram StructuredCalls
open ParserProgram (pair)

/-- The four ports are original query, result, work, and scratch. -/
def slots (query result work scratch : List Bool) : Fin 4 → List Bool :=
  fun i => if i = 0 then query else if i = 1 then result else if i = 2 then work else scratch

@[simp] theorem slots_zero (a b c d : List Bool) : slots a b c d 0 = a := rfl
@[simp] theorem slots_one (a b c d : List Bool) : slots a b c d 1 = b := rfl
@[simp] theorem slots_two (a b c d : List Bool) : slots a b c d 2 = c := rfl
@[simp] theorem slots_three (a b c d : List Bool) : slots a b c d 3 = d := rfl

@[simp] theorem update_slots_one (a b c d e : List Bool) :
    Function.update (slots a b c d) 1 e = slots a e c d := by
  funext i
  fin_cases i <;> simp [slots]

@[simp] theorem update_slots_two (a b c d e : List Bool) :
    Function.update (slots a b c d) 2 e = slots a b e d := by
  funext i
  fin_cases i <;> simp [slots]

abbrev state (value present : Bool) (query result work scratch : List Bool) : State 2 4 :=
  ⟨pair value present, slots query result work scratch⟩

abbrev copyQuery : Program 2 4 8 := StackRoutines.copyProgram 0 2 3 0 1
abbrev reverseWork : Program 2 4 10 := StackRoutines.reverseProgram 2 1 3 0 1
abbrev reverseResult : Program 2 4 10 := StackRoutines.reverseProgram 1 2 3 0 1

/-- Only the work and result ports are assigned to the unary complementer. -/
def negatePorts (i : Fin 2) : Fin 4 := if i = 0 then 2 else 1

abbrev negateWork : Program 2 4 15 :=
  ProgramLinking.liftProgram SubexpNormalizeProgram.negateProgram id negatePorts

/-- The syntax, register count, stack count, and label count are independent
of the encoded literal's value. -/
abbrev command : Cmd 2 4 :=
  .seq (.call copyQuery)
    (.seq (.call reverseWork) (.seq (.call negateWork) (.call reverseResult)))

abbrev program := compiled command 0 1

/-- Exact complete execution count, including the final halt. -/
def steps (c : ℕ) : ℕ :=
  16 * (Encoding.encodeNat c).length +
    9 * (Encoding.encodeNat (SubexpFrontend.negateCode c)).length +
    SubexpNormalizeProgram.negateSteps c + 20

end SubexponentialSAT.SubexpNegatedQueryProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpTautologyProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual encoded-clause tautology testing

The outer iterator reads unary literal records. For each literal, a concrete
program builds its opposite's query, copies the preserved clause, and runs the
proved encoded membership program. All data-dependent repetition is in those
finite programs and the record iterator.
-/

namespace SubexponentialSAT.SubexpTautologyProgram

open BitProgram StructuredCalls

abbrev Data := State 10 8

def negateReg (i : Fin 2) : Fin 10 := Fin.castAdd 8 i

def negateStack (i : Fin 4) : Fin 8 :=
  match i.val with
  | 0 => 7
  | 1 => 1
  | 2 => 5
  | _ => 6

def negateQueryProgram := ProgramLinking.liftProgram
  SubexpNegatedQueryProgram.program negateReg negateStack

abbrev negateQuery : Cmd 10 8 := .call negateQueryProgram

/-- The current literal uses stack 7, so stack 4 is the copying scratch port. -/
abbrev copyClauseProgram : Program 10 8 8 := StackRoutines.copyProgram 2 3 4 0 1

abbrev copyClause : Cmd 10 8 := .call copyClauseProgram

def encodedClause (C : List ℕ) : List Bool := Encoding.encodeList Encoding.encodeNat C

def literalRecords (C : List ℕ) : List (List Bool) := C.map Encoding.encodeNat

def oppositePresent (C : List ℕ) (bits : List Bool) : Bool :=
  match Encoding.readNat bits with
  | none => false
  | some (c, rest) => rest.isEmpty && ExecCNF.contains (SubexpFrontend.negateCode c) C

@[simp] theorem oppositePresent_encodeNat (C : List ℕ) (c : ℕ) :
    oppositePresent C (Encoding.encodeNat c) =
      ExecCNF.contains (SubexpFrontend.negateCode c) C := by
  simp [oppositePresent]

def mark (d : Data) : Data :=
  ⟨Function.update d.regs 9 (d.regs 4), d.stacks⟩

abbrev callback : Cmd 10 8 :=
  .seq negateQuery (.seq copyClause (.seq ExecCNFSubset.memberCall
    (.seq (RecordPrograms.atom (.copy 9 4))
      (.seq (ExecCNFSubset.clear 1) (.seq (ExecCNFSubset.clear 3)
        (.seq (ExecCNFSubset.clear 4) (ExecCNFSubset.clear 7)))))))

def invariant (C : List ℕ) (d : Data) : Prop :=
  d.stacks 2 = encodedClause C ∧ d.stacks 1 = [] ∧ d.stacks 3 = [] ∧
    d.stacks 4 = [] ∧ d.stacks 5 = [] ∧ d.stacks 6 = []

def perLiteralCost (C : List ℕ) (bits : List Bool) : ℕ :=
  100 * ((encodedClause C).length + 1) * (bits.length + 1)

def ports : RecordPrograms.Ports 10 8 where
  tag := 7
  present := 8
  found := 9
  source := 0
  payload := 7
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def UnaryPayload (bits : List Bool) : Prop := ∃ c, bits = Encoding.encodeNat c

/-- Copy the input clause once, before the destructive outer scan. -/
abbrev initializeProgram : Program 10 8 8 := StackRoutines.copyProgram 0 2 4 0 1

def initialized (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 0 2 d.stacks⟩

abbrev initializeCmd : Cmd 10 8 := .call initializeProgram

def Ready (d : Data) : Prop := ∀ i : Fin 8, i ≠ 0 → d.stacks i = []

def finished (d : Data) : Data :=
  ⟨(ExecCNFSubset.cleared 0 d).regs,
    Function.update (ExecCNFSubset.cleared 0 d).stacks 1 [d.regs 9]⟩

abbrev finish : Cmd 10 8 :=
  .seq (ExecCNFSubset.clear 0) (RecordPrograms.atom (.push 1 9))

abbrev tautology : Cmd 10 8 :=
  .seq initializeCmd (.seq (RecordPrograms.iterate ports callback) finish)

def program := compiled tautology 0 1

end SubexponentialSAT.SubexpTautologyProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpTautologyFilterProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual tautological-clause filtering

The outer record loop runs the checked clause-tautology machine on each clause,
emits exactly the clauses that it rejects as tautologies, and restores their
original list order. The Boolean predicates below specify this concrete code;
they are not instructions available to the machine.
-/

namespace SubexponentialSAT.SubexpTautologyFilterProgram

open BitProgram StructuredCalls

abbrev Data := State 13 11

def decodeFields : List (List Bool) → Option (List ℕ)
  | [] => some []
  | bits :: rest => do
      let (c, tail) ← Encoding.readNat bits
      if tail.isEmpty then
        let cs ← decodeFields rest
        pure (c :: cs)
      else none

def decodeClause (bits : List Bool) : Option (List ℕ) := do
  let (fields, rest) ← ProgramEncoding.readRecords bits
  if rest.isEmpty then decodeFields fields else none

def keepClause (bits : List Bool) : Bool :=
  match decodeClause bits with
  | none => false
  | some C => !(ExecCNF.tautology SubexpFrontend.negateCode C)

def coreRegister (i : Fin 10) : Fin 13 := Fin.castAdd 3 i
def coreStack (i : Fin 8) : Fin 11 := ⟨i.val + 3, by omega⟩

def coreProgram := ProgramLinking.liftProgram
  SubexpTautologyProgram.program coreRegister coreStack

abbrev coreCall : Cmd 13 11 := .call coreProgram

abbrev transferProgram (source target : Fin 11) : Program 13 11 4 :=
  StackRoutines.transferProgram source target 0 1

def transferred (source target : Fin 11) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks source target d.stacks⟩

abbrev transfer (source target : Fin 11) : Cmd 13 11 := .call (transferProgram source target)

abbrev clearProgram (port : Fin 11) : Program 13 11 3 := StackRoutines.clearProgram port 0 1

def cleared (port : Fin 11) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks port d.stacks⟩

abbrev clear (port : Fin 11) : Cmd 13 11 := .call (clearProgram port)

def emitRegister (i : Fin 3) : Fin 13 := ⟨i.val + 10, by omega⟩

def emitStack (i : Fin 4) : Fin 11 :=
  match i.val with
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | _ => 1

def emitProgram := ProgramLinking.liftProgram
  SubexpNormalizeProgram.emitIfSelectedProgram emitRegister emitStack

abbrev emitCall : Cmd 13 11 := .call emitProgram

def selected (d : Data) : Data :=
  ⟨Function.update d.regs 12 (!(d.regs 9)), d.stacks⟩

def invariant (d : Data) : Prop := ∀ i : Fin 11, 3 ≤ i.val → d.stacks i = []

abbrev callback : Cmd 13 11 :=
  .seq (transfer 1 3) (.seq coreCall (.seq (transfer 5 1)
    (.seq (clear 4) (.seq (RecordPrograms.atom (.bnot 12 9)) emitCall))))

def perClauseCost (bits : List Bool) : ℕ := 250 * (bits.length + 1) ^ 2

def ports : RecordPrograms.Ports 13 11 where
  tag := 10
  present := 11
  found := 12
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def ClausePayload (bits : List Bool) : Prop :=
  ∃ C : List ℕ, bits = SubexpTautologyProgram.encodedClause C

def formulaRecords (F : List (List ℕ)) : List (List Bool) :=
  F.map SubexpTautologyProgram.encodedClause

def encodedFormula (F : List (List ℕ)) : List Bool :=
  Encoding.encodeList SubexpTautologyProgram.encodedClause F

abbrev scan : Cmd 13 11 := RecordPrograms.iterate ports callback

def reverseStack (i : Fin 4) : Fin 11 :=
  if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 0 else 1

def reverseProgram := ProgramLinking.liftProgram
  SubexpNormalizeProgram.reverseRecordsProgram emitRegister reverseStack

abbrev reverseCall : Cmd 13 11 := .call reverseProgram

abbrev pushFalse (stack : Fin 11) : Cmd 13 11 :=
  .seq (RecordPrograms.atom (.set 0 false)) (RecordPrograms.atom (.push stack 0))

def pushed (stack : Fin 11) (d : Data) : Data :=
  ⟨Function.update d.regs 0 false, Function.update d.stacks stack (false :: d.stacks stack)⟩

abbrev filter : Cmd 13 11 := .seq (pushFalse 2) (.seq scan (.seq (pushFalse 0) reverseCall))

def Ready (d : Data) : Prop := invariant d ∧ d.stacks 1 = [] ∧ d.stacks 2 = []

end SubexponentialSAT.SubexpTautologyFilterProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNormalizationPrefixProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!+# Actual literal cleanup followed by tautology removal

This is a fixed program on the original declared variable universe. Its two
stages use the same input/output port and restore empty work stacks. The exact
list order and the length bound are retained for subsequent clause absorption.
-/

namespace SubexponentialSAT.SubexpNormalizationPrefixProgram

open BitProgram StructuredCalls

abbrev Data := State 13 11
abbrev Ready := ExecCleanLiteralsProgram.Ready
abbrev formulaCode := ExecCleanLiteralsProgram.formulaCode

def preprocess (F : List (List ℕ)) : List (List ℕ) :=
  ExecCNF.removeTautologies SubexpFrontend.negateCode (ExecCNF.cleanLiterals F)

abbrev command : Cmd 13 11 :=
  .seq ExecCleanLiteralsProgram.clean SubexpTautologyFilterProgram.filter

def program := compiled command 0 0

end SubexponentialSAT.SubexpNormalizationPrefixProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNormalizationProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!+# Fixed-control encoded CNF normalization

The common boundary uses stack 13 for the formula and empty work stacks.
Literal cleanup and tautology removal are lifted into that boundary here;
clause deduplication and strict-subset deletion use the same boundary.
-/

namespace SubexponentialSAT.SubexpNormalizationProgram

open BitProgram StructuredCalls

abbrev Data := State 15 16
abbrev formulaCode := SubexpNormalizationPrefixProgram.formulaCode

def bitFields (F : List (List ℕ)) : ExecClauseRelationScan.Formula :=
  F.map (List.map Encoding.encodeNat)

def removeSupersets (F : List (List ℕ)) : List (List ℕ) :=
  F.filter fun C => !(F.any fun D => ExecCNF.strictSubset D C)

def Ready (d : Data) : Prop := ∀ i : Fin 16, i ≠ 13 → d.stacks i = []

def prefixRegister (i : Fin 13) : Fin 15 := Fin.castAdd 2 i
def prefixStack (i : Fin 11) : Fin 16 := ⟨13 - i.val, by omega⟩

@[simp] theorem prefixStack_zero : prefixStack 0 = 13 := rfl

def prefixProgram := ProgramLinking.liftProgram
  SubexpNormalizationPrefixProgram.program prefixRegister prefixStack

abbrev prefixCall : Cmd 15 16 := .call prefixProgram

abbrev dedupCall : Cmd 15 16 := .call ExecClauseDedupProgram.program

abbrev removeSupersetsCall : Cmd 15 16 :=
  .call (ExecClauseFiltersProgram.selfFilterProgram .strictSubset)

/-- This subroutine is also used after constructing a sparsifier child. -/
abbrev absorbCommand : Cmd 15 16 := .seq dedupCall removeSupersetsCall

/-- The complete program contains only the three checked fixed-control stages. -/
abbrev command : Cmd 15 16 := .seq prefixCall absorbCommand

def program := compiled command 13 13

def inputData (bits : List Bool) : Data :=
  ⟨fun _ => false, fun i => if i = 13 then bits else []⟩

end SubexponentialSAT.SubexpNormalizationProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCoreChildProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual encoded construction of the core child

The caller supplies a forward encoded core clause on stack 9, an encoded
selected family on stack 12, and the parent formula on stack 13. All other
stacks are empty. The program builds the core record, removes every clause
equivalent to a selected clause, restores record order, and calls the concrete
absorber. The result is on stack 13; every other stack is empty.

The finite program does not depend on any of its three input values. The
equivalence tests, framing, reversal, and absorption are actual bit programs.
-/

namespace SubexponentialSAT.ExecCoreChildProgram

open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula encodeClause encodeFormula)
open ExecClauseFiltersProgram


abbrev seedCore : Cmd 15 16 :=
  .seq (transfer 9 15) (.seq (pushFalse 14)
    (.seq (.base (.atom (.set 14 true))) emit))

def seedRegs (regs : Regs) : Regs :=
  flags (Function.update (Function.update (reset regs) 0 false) 14 true)
    false true false

/-- Finish an actual filter pass with an already encoded output accumulator.
The caller can put reversed petal records in the accumulator as well as the
singleton core used below. -/
abbrev eraseWithAccumulator : Cmd 15 16 :=
  .seq (filterScan .equivalent) (.seq (clear 12)
    (.seq (pushFalse 13) ExecClauseFilterReverse.command))

/-- Prepare the unabsorbed core child. The singleton core accumulator is
reversed together with the kept records, placing the core first. -/
abbrev prepare : Cmd 15 16 := .seq seedCore eraseWithAccumulator

def volume (master F : Formula) (H : Clause) : ℕ :=
  (encodeFormula master).length + (encodeFormula F).length +
    2 * (encodeClause H).length + 3

abbrev formulaCode := SubexpNormalizationProgram.formulaCode
abbrev clauseCode := ExecCleanLiteralsProgram.clauseCode

def result {α : Type*} [DecidableEq α]
    (F selected : List (List α)) (H : List α) : List (List α) :=
  ExecCNF.absorb (H :: ExecCNF.eraseClauses F selected)

def inputVolume (F selected : List (List ℕ)) (H : List ℕ) : ℕ :=
  (formulaCode selected).length + (formulaCode F).length + 2 * (clauseCode H).length + 3

def InputReady (d : Data) : Prop :=
  ∀ i : Fin 16, i ≠ 9 → i ≠ 12 → i ≠ 13 → d.stacks i = []

abbrev command : Cmd 15 16 := .seq prepare SubexpNormalizationProgram.absorbCommand

def program := compiled command 13 13

end SubexponentialSAT.ExecCoreChildProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecWorklistProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Local encoded worklist updates by a fixed Boolean-stack program

The branch decision and child records are supplied as data. No formula search
or splitting callback is an instruction. Pending work, accumulated leaves, and
both child sources may have arbitrary suffixes; only the current records are
read. The five stack ports are pending, leaves, child A, child B, and scratch.
-/

namespace SubexponentialSAT.ExecWorklistProgram

open BitProgram StructuredCalls

abbrev Data := StructuredProgram.State 4 5

/-- One tagged, escaped list record. The payload may encode a whole CNF. -/
def record (bits : List Bool) : List Bool := true :: Encoding.frame bits

@[simp] theorem record_length (bits : List Bool) : (record bits).length = 2 * bits.length + 2 := by
  simp [record, Encoding.length_frame]

def workRegs : Fin 2 → Fin 4 := ![0, 1]
def copyPorts (src dst : Fin 5) : Fin 3 → Fin 5 := ![src, dst, 4]

/-- The three copy ports are fixed when this finite program is constructed. -/
abbrev copyAt (src dst : Fin 5) : Program 4 5 16 :=
  ProgramLinking.liftProgram ExecCNFRecords.copyProgram workRegs (copyPorts src dst)

def copyAfter (src dst : Fin 5) (bits rest : List Bool) (d : Data) : Data :=
  ⟨Function.update (Function.update d.regs 0 false) 1 false,
    Function.update (Function.update d.stacks src rest) dst (record bits ++ d.stacks dst)⟩

/-- Register 2 is the supplied terminal decision; register 3 is the skip flag.
Every stack may contain an arbitrary suffix except for the empty local scratch. -/
abbrev data (terminal value present found : Bool)
    (pending leaves left right : List Bool) : Data :=
  ⟨![value, present, terminal, found], ![pending, leaves, left, right, []]⟩

end SubexponentialSAT.ExecWorklistProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramStateFrames
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Reusable data projection and framing for genuine finite subroutine calls.
The projection/embedding functions specify states; executable code uses only
the fixed instruction-port relocation already proved by ProgramLinking. -/

namespace SubexponentialSAT.StructuredCalls

open SubexponentialSAT.BitProgram

def projectState {r s R S : ℕ} (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (d : State R S) : State r s := ⟨d.regs ∘ register, d.stacks ∘ stack⟩

/-- Lift any fixed structured command by compiling and calling its finite
instruction table. The extra source instruction is its final return. -/
abbrev liftCommand {r s R S : ℕ} (c : Cmd r s) (inputStack outputStack : Fin s)
    (register : Fin r → Fin R) (stack : Fin s → Fin S) : Cmd R S :=
  .call (ProgramLinking.liftProgram (compiled c inputStack outputStack) register stack)

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecBranchControllerSupport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Actual copying, child calls, and framed output for the two-child controller.
Ports 0--6 hold pending work, leaves, both outputs, parent, core, and selection.
Ports 7--22 are a reusable 16-stack child workspace. -/

namespace SubexponentialSAT.ExecBranchControllerSupport

open BitProgram StructuredCalls


abbrev Regs := Fin 15 → Bool
abbrev Front := Fin 7 → List Bool
abbrev Bank := Fin 16 → List Bool
abbrev Data := State 15 23

def frontPort (i : Fin 7) : Fin 23 := Fin.castAdd 16 i
def bankPort (i : Fin 16) : Fin 23 := Fin.natAdd 7 i

@[simp] theorem frontPort_inj {i j : Fin 7} : frontPort i = frontPort j ↔ i = j :=
  Fin.castAdd_inj
@[simp] theorem bankPort_inj {i j : Fin 16} : bankPort i = bankPort j ↔ i = j := by
  simp [bankPort, Fin.ext_iff]

@[simp] theorem front_ne_bank (i : Fin 7) (j : Fin 16) : frontPort i ≠ bankPort j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = 7 + j.val at he
  omega

@[simp] theorem bank_ne_front (i : Fin 16) (j : Fin 7) : bankPort i ≠ frontPort j :=
  (front_ne_bank j i).symm

def state (regs : Regs) (front : Front) (bank : Bank) : Data :=
  ⟨regs, Fin.addCases (m := 7) (n := 16) (motive := fun _ => List Bool) front bank⟩

@[simp] theorem state_regs (regs : Regs) (front : Front) (bank : Bank) :
    (state regs front bank).regs = regs := rfl

def emptyBank : Bank := fun _ => []
def idle (regs : Regs) (front : Front) : Data := state regs front emptyBank
def wordBank (port : Fin 16) (bits : List Bool) : Bank := Function.update emptyBank port bits

@[simp] theorem state_front (regs : Regs) (front : Front) (bank : Bank) (i : Fin 7) :
    (state regs front bank).stacks (frontPort i) = front i := by
  simp [state, frontPort]

@[simp] theorem state_bank (regs : Regs) (front : Front) (bank : Bank) (i : Fin 16) :
    (state regs front bank).stacks (bankPort i) = bank i := by
  simp [state, bankPort]

def reset (regs : Regs) : Regs := readRegs regs 0 1 none

abbrev copyInto (src : Fin 7) (dst tmp : Fin 16) : Cmd 15 23 :=
  .call (StackRoutines.copyProgram (frontPort src) (bankPort dst) (bankPort tmp) 0 1)

abbrev load : Cmd 15 23 :=
  .seq (copyInto 5 9 0) (.seq (copyInto 6 12 0) (copyInto 4 13 0))

def loadCost (front : Front) : ℕ :=
  7 * ((front 4).length + (front 5).length + (front 6).length) + 15

def loaded (regs : Regs) (front : Front) : State 15 16 :=
  ExecClauseFiltersProgram.state regs (front 5) [] (front 6) (front 4) [] []

abbrev callChild {l : ℕ} (p : Program 15 16 l) : Cmd 15 23 :=
  .call (ProgramLinking.liftProgram p id bankPort)

def outputPort (i : Fin 2) : Fin 7 := ⟨2 + i.val, by omega⟩

@[simp] theorem outputPort_ne_zero (i : Fin 2) : outputPort i ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  change 2 + i.val = 0 at he
  omega
@[simp] theorem outputPort_ne_one (i : Fin 2) : outputPort i ≠ 1 := by
  intro h
  have he := congrArg Fin.val h
  change 2 + i.val = 1 at he
  omega

def emitReg (i : Fin 3) : Fin 15 := Fin.castAdd 12 i
def emitPort (i : Fin 2) : Fin 4 → Fin 23 :=
  ![frontPort 0, frontPort 1, frontPort (outputPort i), bankPort 0]

abbrev emitInto (i : Fin 2) : Cmd 15 23 :=
  .call (ProgramLinking.liftProgram SubexpNormalizeProgram.emitRecordProgram emitReg (emitPort i))

def emittedRegs (regs : Regs) : Regs := Function.update (Function.update regs 0 true) 1 false

def emitAfter (i : Fin 2) (bits : List Bool) (d : Data) : Data :=
  ⟨emittedRegs d.regs, Function.update (Function.update d.stacks (bankPort 0) [])
    (frontPort (outputPort i)) (ExecWorklistProgram.record bits ++ d.stacks (frontPort (outputPort i)))⟩

abbrev toPayload : Cmd 15 23 :=
  .call (StackRoutines.transferProgram (bankPort 13) (bankPort 0) 0 1)

abbrev frameChild (i : Fin 2) : Cmd 15 23 := .seq toPayload (emitInto i)

abbrev buildChild {l : ℕ} (p : Program 15 16 l) (i : Fin 2) : Cmd 15 23 :=
  .seq load (.seq (callChild p) (frameChild i))

abbrev clearFront (i : Fin 7) : Cmd 15 23 :=
  .call (StackRoutines.clearProgram (frontPort i) 0 1)

abbrev cleanInputs : Cmd 15 23 := .seq (clearFront 4) (.seq (clearFront 5) (clearFront 6))
def cleanFront (front : Front) : Front :=
  Function.update (Function.update (Function.update front 4 []) 5 []) 6 []

end SubexponentialSAT.ExecBranchControllerSupport

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecPetalProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Actual stable subtraction of a core from an encoded clause. Membership
tests, core copies, record emission, and order restoration use finite code. -/
namespace SubexponentialSAT.ExecPetalProgram
open BitProgram StructuredCalls

abbrev Regs := Fin 10 → Bool
abbrev Data := State 10 9

def smallState (regs : Regs) (source query output target : List Bool) : State 10 8 :=
  ⟨regs, ![source, query, output, target, [], [], [], []]⟩

def state (regs : Regs) (source query output target core : List Bool) : Data :=
  ⟨regs, ![source, query, output, target, [], [], [], [], core]⟩

def lowStack (i : Fin 8) : Fin 9 := Fin.castAdd 1 i

abbrev probe : Cmd 10 8 :=
  .seq ExecCNFSubset.memberCall (.seq (ExecCNFSubset.clear 3) (ExecCNFSubset.clear 4))

def probeProgram := compiled probe 3 4

abbrev wideProbe : Cmd 10 9 := .call (ProgramLinking.liftProgram probeProgram id lowStack)

abbrev copyCore : Cmd 10 9 := .call (StackRoutines.copyProgram 8 3 7 0 1)

abbrev emit : Cmd 10 9 :=
  .call (ProgramLinking.liftProgram ExecLiteralDedupProgram.emitProgram id lowStack)

abbrev callback : Cmd 10 9 :=
  .seq copyCore (.seq wideProbe (.seq (RecordPrograms.atom (.bnot 9 4)) emit))

def callbackCost (H : List (List Bool)) (bits : List Bool) : ℕ :=
  60 * ((Encoding.encodeList id H).length + 1) * (bits.length + 1)

end SubexponentialSAT.ExecPetalProgram
namespace SubexponentialSAT.ExecPetalProgram
open BitProgram StructuredCalls

def flags (regs : Regs) (v p f : Bool) : Regs :=
  Function.update (Function.update (Function.update regs 7 v) 8 p) 9 f

@[simp] theorem flags_self (regs : Regs) : flags regs (regs 7) (regs 8) (regs 9) = regs := by
  funext i
  by_cases h7 : i = 7 <;> by_cases h8 : i = 8 <;> by_cases h9 : i = 9 <;>
    simp_all [flags ]

def ports : RecordPrograms.Ports 10 9 where
  tag := 7
  present := 8
  found := 9
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def invariant (H : List (List Bool)) (d : Data) : Prop :=
  ∃ regs source output payload,
    d = state regs source payload output [] (Encoding.encodeList id H)

def keep (H : List (List Bool)) (bits : List Bool) : Bool := !decide (bits ∈ H)

def result {α : Type*} [DecidableEq α] (C H : List α) : List α :=
  C.filter (fun x => !decide (x ∈ H))

abbrev scan : Cmd 10 9 := RecordPrograms.iterate ports callback

abbrev reverseCall : Cmd 10 9 :=
  .call (ProgramLinking.liftProgram ExecLiteralDedupProgram.reverseProgram id lowStack)

abbrev pushFalse (port : Fin 9) : Cmd 10 9 :=
  .seq (RecordPrograms.atom (.set 0 false)) (RecordPrograms.atom (.push port 0))

def pushed (port : Fin 9) (d : Data) : Data :=
  ⟨Function.update d.regs 0 false, Function.update d.stacks port (false :: d.stacks port)⟩

abbrev command : Cmd 10 9 := .seq (pushFalse 2) (.seq scan (.seq (pushFalse 0) reverseCall))

def program := compiled command 0 0

end SubexponentialSAT.ExecPetalProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecPetalFamilyProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

namespace SubexponentialSAT.ExecPetalFamilyProgram
open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula encodeClause encodeFormula)

abbrev Regs := Fin 13 → Bool
abbrev Data := State 13 12

def state (regs : Regs) (source payload output clause core : List Bool) : Data :=
  ⟨regs, ![source, payload, output, clause, [], [], [], [], [], [], [], core]⟩

def bankReg (i : Fin 10) : Fin 13 := Fin.castAdd 3 i
def bankStack (i : Fin 9) : Fin 12 := Fin.natAdd 3 i

abbrev petalCall : Cmd 13 12 :=
  .call (ProgramLinking.liftProgram ExecPetalProgram.program bankReg bankStack)

abbrev transfer (src dst : Fin 12) : Cmd 13 12 :=
  .call (StackRoutines.transferProgram src dst 0 1)

def emitReg : Fin 3 → Fin 13 := ![10, 11, 12]
def emitStack : Fin 4 → Fin 12 := ![0, 3, 2, 1]
abbrev emit : Cmd 13 12 := .call
  (ProgramLinking.liftProgram SubexpNormalizeProgram.emitIfSelectedProgram emitReg emitStack)

def flags (regs : Regs) (v p f : Bool) : Regs :=
  Function.update (Function.update (Function.update regs 10 v) 11 p) 12 f

@[simp] theorem flags_self (regs : Regs) : flags regs (regs 10) (regs 11) (regs 12) = regs := by
  funext i
  by_cases h10 : i = 10 <;> by_cases h11 : i = 11 <;> by_cases h12 : i = 12 <;>
    simp_all [flags]

abbrev callback : Cmd 13 12 := .seq (transfer 1 3) (.seq petalCall
  (.seq (transfer 3 1) (.seq (RecordPrograms.atom (.set 12 true)) emit)))

def cost (H : Clause) (bits : List Bool) : ℕ :=
  140 * ((encodeClause H).length + 1) * (bits.length + 1)

def ports : RecordPrograms.Ports 13 12 where
  tag := 10
  present := 11
  found := 12
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def invariant (H : Clause) (d : Data) : Prop :=
  ∃ regs source output payload, d = state regs source payload output [] (encodeClause H)

def mapPayload (H : Clause) (bits : List Bool) : List Bool :=
  encodeClause (ExecPetalProgram.result ((ExecClauseFiltersProgram.decodeClause bits).getD []) H)

@[simp] theorem mapPayload_encodeClause (C H : Clause) :
    mapPayload H (encodeClause C) = encodeClause (ExecPetalProgram.result C H) := by
  simp [mapPayload]

def Effect (H : Clause) (bits : List Bool) (before after : Data) : Prop :=
  after.stacks 2 = true :: (Encoding.frame (mapPayload H bits) ++ before.stacks 2)

def petals (F : Formula) (H : Clause) : Formula := F.map (fun C => ExecPetalProgram.result C H)

abbrev scan : Cmd 13 12 := RecordPrograms.iterate ports callback

abbrev pushOutput : Cmd 13 12 :=
  .seq (RecordPrograms.atom (.set 0 false)) (RecordPrograms.atom (.push 2 0))

abbrev command : Cmd 13 12 := .seq pushOutput scan
def program := compiled command 0 2

end SubexponentialSAT.ExecPetalFamilyProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecPetalChildProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Actual construction of the petal child. The core, selected family, and
parent occupy the same three ports as the core-child program. -/
namespace SubexponentialSAT.ExecPetalChildProgram
open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula encodeClause encodeFormula)
open ExecClauseFiltersProgram

def familyReg (i : Fin 13) : Fin 15 := Fin.castAdd 2 i
def familyStack : Fin 12 → Fin 16 := ![0, 15, 14, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def frame (regs : Regs) (working core selected parent output : List Bool) : Data :=
  ⟨regs, ![working, [], [], [], [], [], [], [], [], core, [], [], selected, parent, output, []]⟩

abbrev familyCall : Cmd 15 16 := .call
  (ProgramLinking.liftProgram ExecPetalFamilyProgram.program familyReg familyStack)

abbrev copySelected : Cmd 15 16 := .call (StackRoutines.copyProgram 12 0 10 0 1)

def petals {α : Type*} [DecidableEq α] (selected : List (List α)) (H : List α) : List (List α) :=
  selected.map (fun C => ExecPetalProgram.result C H)

abbrev prepare : Cmd 15 16 :=
  .seq copySelected (.seq familyCall (.seq (clear 9) ExecCoreChildProgram.eraseWithAccumulator))

def volume (F selected : Formula) (H : Clause) : ℕ :=
  (encodeFormula selected).length + (encodeFormula F).length + 2 * (encodeClause H).length + 3

abbrev formulaCode := SubexpNormalizationProgram.formulaCode
abbrev clauseCode := ExecCleanLiteralsProgram.clauseCode

def result {α : Type*} [DecidableEq α]
    (F selected : List (List α)) (H : List α) : List (List α) :=
  ExecCNF.absorb (petals selected H ++ ExecCNF.eraseClauses F selected)

def inputVolume (F selected : List (List ℕ)) (H : List ℕ) : ℕ :=
  (formulaCode selected).length + (formulaCode F).length + 2 * (clauseCode H).length + 3

abbrev InputReady := ExecCoreChildProgram.InputReady
abbrev command : Cmd 15 16 := .seq prepare SubexpNormalizationProgram.absorbCommand

end SubexponentialSAT.ExecPetalChildProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_FrontendProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual initialization of the canonical SAT input

The nineteen-label program splits the variable-count header and counts its
unary marks into a binary stack word. The untouched encoded CNF body remains
on stack 0. All growing values live on Boolean stacks, not in finite control.
-/

namespace SubexponentialSAT.FrontendProgram

open SubexponentialSAT.BitProgram

/-- Body, unary work, binary variable count, and counter scratch. -/
def storage (body unary binary scratch : List Bool) : Fin 4 → List Bool :=
  fun i => if i = 0 then body else if i = 1 then unary else if i = 2 then binary else scratch

@[simp] theorem storage_zero (a b c d : List Bool) : storage a b c d 0 = a := rfl
@[simp] theorem storage_one (a b c d : List Bool) : storage a b c d 1 = b := rfl
@[simp] theorem storage_two (a b c d : List Bool) : storage a b c d 2 = c := rfl
@[simp] theorem storage_three (a b c d : List Bool) : storage a b c d 3 = d := rfl

def cfg (pc : Option (Fin 19)) (b p : Bool) (body unary binary scratch : List Bool) :
    Cfg 3 4 19 := ⟨pc, CounterPrograms.counterRegs b p false, storage body unary binary scratch⟩

/-- The port maps are fixed once. Counter input/output/scratch are stacks 1/2/3. -/
abbrev initializeProgram : Program 3 4 19 :=
  ProgramLinking.linkInto ParserProgram.natProgram CounterPrograms.lengthProgram
    Fin.castSucc (Fin.castAdd 2) id Fin.succ

def emptyFrame : Cfg 3 4 19 := cfg none false false [] [] [] []
def bodyFrame (body : List Bool) : Cfg 3 4 19 := cfg none false false body [] [] []

/-- The direct sum of the two checked instruction bounds. -/
def initializeBound (n : ℕ) : ℕ := (4 * n + 4) + (n * (8 * n + 10) + 3)

end SubexponentialSAT.FrontendProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_PowerPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Variable exponentiation with finite Boolean control

The exponent is a binary stack word.  The multiplication callback below uses
only fixed finite programs and leaves the countdown ports untouched.
-/

namespace SubexponentialSAT.PowerPrograms

open SubexponentialSAT.BitProgram
open SubexponentialSAT.StructuredProgram
open SubexponentialSAT.StructuredCalls
open SubexponentialSAT.BinaryArithmetic

abbrev Regs := Fin 8 → Bool
abbrev Data := StructuredProgram.State 8 9

/-- Base, exponent, accumulator, five work ports, and counter scratch. -/
def stackState (base exponent acc w₃ w₄ w₅ w₆ w₇ counterScratch : List Bool) :
    Fin 9 → List Bool := ![base, exponent, acc, w₃, w₄, w₅, w₆, w₇, counterScratch]

def state (r : Regs) (base exponent acc : List Bool) : Data :=
  ⟨r, stackState base exponent acc [] [] [] [] [] []⟩

@[simp] theorem stack_0 (b e a w₃ w₄ w₅ w₆ w₇ t : List Bool) :
    stackState b e a w₃ w₄ w₅ w₆ w₇ t 0 = b := rfl
@[simp] theorem stack_1 (b e a w₃ w₄ w₅ w₆ w₇ t : List Bool) :
    stackState b e a w₃ w₄ w₅ w₆ w₇ t 1 = e := rfl
@[simp] theorem stack_2 (b e a w₃ w₄ w₅ w₆ w₇ t : List Bool) :
    stackState b e a w₃ w₄ w₅ w₆ w₇ t 2 = a := rfl
@[simp] theorem stack_3 (b e a w₃ w₄ w₅ w₆ w₇ t : List Bool) :
    stackState b e a w₃ w₄ w₅ w₆ w₇ t 3 = w₃ := rfl
@[simp] theorem stack_4 (b e a w₃ w₄ w₅ w₆ w₇ t : List Bool) :
    stackState b e a w₃ w₄ w₅ w₆ w₇ t 4 = w₄ := rfl
@[simp] theorem stack_5 (b e a w₃ w₄ w₅ w₆ w₇ t : List Bool) :
    stackState b e a w₃ w₄ w₅ w₆ w₇ t 5 = w₅ := rfl
@[simp] theorem stack_6 (b e a w₃ w₄ w₅ w₆ w₇ t : List Bool) :
    stackState b e a w₃ w₄ w₅ w₆ w₇ t 6 = w₆ := rfl
@[simp] theorem stack_7 (b e a w₃ w₄ w₅ w₆ w₇ t : List Bool) :
    stackState b e a w₃ w₄ w₅ w₆ w₇ t 7 = w₇ := rfl
@[simp] theorem stack_8 (b e a w₃ w₄ w₅ w₆ w₇ t : List Bool) :
    stackState b e a w₃ w₄ w₅ w₆ w₇ t 8 = t := rfl

@[simp] theorem update_2 (b e a w₃ w₄ w₅ w₆ w₇ t next : List Bool) :
    Function.update (stackState b e a w₃ w₄ w₅ w₆ w₇ t) 2 next =
      stackState b e next w₃ w₄ w₅ w₆ w₇ t := by
  funext k; fin_cases k <;> simp [stackState]
@[simp] theorem update_3 (b e a w₃ w₄ w₅ w₆ w₇ t next : List Bool) :
    Function.update (stackState b e a w₃ w₄ w₅ w₆ w₇ t) 3 next =
      stackState b e a next w₄ w₅ w₆ w₇ t := by
  funext k; fin_cases k <;> simp [stackState]
@[simp] theorem update_4 (b e a w₃ w₄ w₅ w₆ w₇ t next : List Bool) :
    Function.update (stackState b e a w₃ w₄ w₅ w₆ w₇ t) 4 next =
      stackState b e a w₃ next w₅ w₆ w₇ t := by
  funext k; fin_cases k <;> simp [stackState]

def mulPorts (i : Fin 6) : Fin 9 := ![3, 2, 4, 5, 6, 7] i

/-- The left operand is always a copy of the fixed base. -/
def nextAccumulator (base acc : List Bool) : List Bool :=
  SubexponentialSAT.BinaryPrograms.Mul.accumulate base acc []

abbrev copyBase : StructuredCalls.Cmd 8 9 :=
  .call (SubexponentialSAT.StackRoutines.copyProgram 0 3 5 0 1)

abbrev multiply : StructuredCalls.Cmd 8 9 :=
  .call (SubexponentialSAT.ProgramLinking.liftProgram SubexponentialSAT.BinaryPrograms.Mul.program id mulPorts)

abbrev restore₁ : StructuredCalls.Cmd 8 9 :=
  .call (SubexponentialSAT.StackRoutines.transferProgram 4 3 0 1)

abbrev restore₂ : StructuredCalls.Cmd 8 9 :=
  .call (SubexponentialSAT.StackRoutines.transferProgram 3 2 0 1)

abbrev callback : StructuredCalls.Cmd 8 9 :=
  .seq copyBase (.seq multiply (.seq restore₁ restore₂))

/-- The invariant ignores the countdown's two ports and all finite registers. -/
def Invariant (base : List Bool) (i : ℕ) (d : Data) : Prop :=
  d.stacks 0 = base ∧
  BinaryArithmetic.toNat (d.stacks 2) = BinaryArithmetic.toNat base ^ i ∧
  (d.stacks 2).length ≤ 1 + i * base.length ∧
  ∀ j : Fin 9, 3 ≤ j.val → j.val < 8 → d.stacks j = []

def callbackBound (base : List Bool) (i : ℕ) : ℕ :=
  50 * (base.length + 1) * (2 + (i + 1) * base.length)

def ports : SubexponentialSAT.CounterForPrograms.Ports 8 9 where
  register := ⟨fun i => ⟨i.val, by omega⟩, by
    intro a b h
    apply Fin.ext
    exact congrArg (fun k : Fin 8 => k.val) h⟩
  counter := 1
  scratch := 8
  counter_ne_scratch := by decide

abbrev initializeAccumulator : StructuredCalls.Cmd 8 9 :=
  .base (.seq (.atom (.set 0 true)) (.atom (.push 2 0)))

/-- The only loop bound is the binary word on the exponent stack. -/
abbrev command : StructuredCalls.Cmd 8 9 :=
  .seq initializeAccumulator (SubexponentialSAT.CounterForPrograms.forCmd ports callback)

/-- A fixed 85-label program, independent of base and exponent. -/
def program := StructuredCalls.compiled command (0 : Fin 9) 2

/-- A polynomial in numerical exponent and the actual input word lengths. -/
def workBound (base exponent : List Bool) : ℕ :=
  BinaryArithmetic.toNat exponent * callbackBound base (BinaryArithmetic.toNat exponent) +
    (BinaryArithmetic.toNat exponent + 1) * (16 * exponent.length + 16)

def runtimeBound (base exponent : List Bool) : ℕ := workBound base exponent + 3

end SubexponentialSAT.PowerPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_RegisterResetProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Fixed finite register initialization. The list of ports is part of the
program, not input data; every reset is one actual Boolean-register instruction. -/

namespace SubexponentialSAT.RegisterResetProgram

open BitProgram StructuredCalls

def clear {r s : ℕ} : List (Fin r) → Cmd r s
  | [] => .base .skip
  | i :: rest => .seq (.base (.atom (.set i false))) (clear rest)

def cleared {r s : ℕ} (ports : List (Fin r)) (a : State r s) : State r s :=
  ⟨fun i => if i ∈ ports then false else a.regs i, a.stacks⟩

abbrev all {r s : ℕ} : Cmd r s := clear (List.finRange r)

abbrev zeroed {r s : ℕ} (a : State r s) : State r s := ⟨fun _ => false, a.stacks⟩

end SubexponentialSAT.RegisterResetProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_CountModel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Data for the exact-counting statement, corresponding to source lines 45–77.
The primitive execution and space obligations are separate from these data definitions. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

/-- Raw clauses retain order and repetitions on all declared variables. -/
abbrev RawCNF (n : ℕ) := ExecCNF.Formula (SAT.Literal (Fin n))

/-- Count every assignment on the declared ambient variable type. -/
def rawCount {n : ℕ} (F : RawCNF n) : ℕ := SAT.count (ExecCNF.formulaSet F)

/-- Canonical least-significant-bit-first binary, with a one-bit representation of zero. -/
def binaryNat (n : ℕ) : List Bool := if n = 0 then [false] else n.bits


@[simp] theorem binaryNat_zero : binaryNat 0 = [false] := rfl

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_CNFNormalize
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Raw input normalization for the frozen counting manuscript, lines 1758–1762.
The ambient type remains `Fin n` throughout, including unused variables.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

variable {n : ℕ}

theorem formulaSet_width_le (F : RawCNF n) {k : ℕ}
    (h : ∀ C ∈ F, C.length ≤ k) : SAT.WidthAtMost k (ExecCNF.formulaSet F) := by
  intro C hC
  obtain ⟨D, hD, rfl⟩ := ExecCNF.mem_formulaSet.mp hC
  exact D.toFinset_card_le.trans (h D hD)

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointSparsify
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.Encoding.formulaBitLength_eq _root_.OAI.Algorithms.SubexponentialSAT.Encoding.length_clauseNumbers _root_.OAI.Algorithms.SubexponentialSAT.Encoding.length_cnfNumbers _root_.OAI.Algorithms.SubexponentialSAT.Encoding.readNat_encodeCNF _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Appendix A: literal-core branching with disjoint exact-count children. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch

open OAI.Algorithms.SubexponentialSAT.SAT

universe u
variable {V : Type u} [DecidableEq V]

/-- All clauses of the chosen width containing the chosen core. -/
def selected (F : CNF V) (c : ℕ) (H : Clause V) : CNF V :=
  F.filter fun C => C.card = c ∧ H ⊆ C

/-- Petals are remainders, with no disjointness requirement between them. -/
def petals (F : CNF V) (c : ℕ) (H : Clause V) : CNF V :=
  SunflowerBranch.petalFamily (selected F c H) H

/-- Unit clauses forcing every core literal to be false. -/
def negatedCoreUnits (H : Clause V) : CNF V :=
  H.image fun l => {l.negate}

def childA (F : CNF V) (c : ℕ) (H : Clause V) : CNF V :=
  absorb (insert H (F \ selected F c H))

def childB (F : CNF V) (c : ℕ) (H : Clause V) : CNF V :=
  absorb (((F \ selected F c H) ∪ petals F c H) ∪ negatedCoreUnits H)

/-- Only genuinely new clauses are counted as insertion events. -/
def insertedB (F : CNF V) (c : ℕ) (H : Clause V) : CNF V :=
  (petals F c H ∪ negatedCoreUnits H) \ F

@[simp] theorem mem_selected {F : CNF V} {c : ℕ} {H C : Clause V} :
    C ∈ selected F c H ↔ C ∈ F ∧ C.card = c ∧ H ⊆ C :=
  Finset.mem_filter

theorem selected_subset (F : CNF V) (c : ℕ) (H : Clause V) :
    selected F c H ⊆ F := Finset.filter_subset _ _

theorem petal_card {F : CNF V} {c : ℕ} {H P : Clause V}
    (hP : P ∈ petals F c H) : P.card = c - H.card := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hP
  rw [Finset.card_sdiff,
    Finset.inter_eq_left.mpr (mem_selected.mp hC).2.2,
    (mem_selected.mp hC).2.1]

theorem core_strict_subset {F : CNF V} {c : ℕ} {H C : Clause V}
    (hC : C ∈ selected F c H) (hproper : H.card < c) : H ⊂ C := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨(mem_selected.mp hC).2.2, ?_⟩
  intro h
  have hc := (mem_selected.mp hC).2.1
  rw [← h] at hc
  omega

theorem petal_strict_subset {F : CNF V} {c : ℕ} {H C : Clause V}
    (hC : C ∈ selected F c H) (hH : H.Nonempty) : C \ H ⊂ C :=
  Finset.sdiff_ssubset (mem_selected.mp hC).2.2 hH

theorem no_old_subset_core {F : CNF V} {c : ℕ} {H E : Clause V}
    (hF : SunflowerBranch.Antichain F) (hsel : (selected F c H).Nonempty)
    (hproper : H.card < c) (hE : E ∈ F) : ¬ E ⊆ H := by
  intro hEH
  obtain ⟨C, hC⟩ := hsel
  have hHC := core_strict_subset hC hproper
  have hEC := hF E hE C (selected_subset F c H hC)
    (hEH.trans (Finset.ssubset_iff_subset_ne.mp hHC).1)
  have hCH : C ⊆ H := hEC ▸ hEH
  exact (Finset.ssubset_iff_subset_ne.mp hHC).2
    (Finset.Subset.antisymm (mem_selected.mp hC).2.2 hCH)

theorem no_old_subset_petal {F : CNF V} {c : ℕ} {H P E : Clause V}
    (hF : SunflowerBranch.Antichain F) (hH : H.Nonempty)
    (hP : P ∈ petals F c H) (hE : E ∈ F) : ¬ E ⊆ P := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hP
  intro hEP
  have hEC := hF E hE C (selected_subset F c H hC) (hEP.trans Finset.sdiff_subset)
  have hCP : C ⊆ C \ H := hEC ▸ hEP
  exact (Finset.ssubset_iff_subset_ne.mp (petal_strict_subset hC hH)).2
    (Finset.Subset.antisymm Finset.sdiff_subset hCP)

theorem core_new {F : CNF V} {c : ℕ} {H : Clause V}
    (hF : SunflowerBranch.Antichain F) (hsel : (selected F c H).Nonempty)
    (hproper : H.card < c) : H ∉ F := by
  intro hH
  exact no_old_subset_core hF hsel hproper hH (Finset.Subset.refl _)

theorem petal_new {F : CNF V} {c : ℕ} {H P : Clause V}
    (hF : SunflowerBranch.Antichain F) (hH : H.Nonempty)
    (hP : P ∈ petals F c H) : P ∉ F := by
  intro hPF
  exact no_old_subset_petal hF hH hP hPF (Finset.Subset.refl _)

theorem core_mem_childA {F : CNF V} {c : ℕ} {H : Clause V}
    (hF : SunflowerBranch.Antichain F) (hsel : (selected F c H).Nonempty)
    (hproper : H.card < c) : H ∈ childA F c H := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  rintro ⟨E, hE, hEH⟩
  rcases Finset.mem_insert.mp hE with rfl | hE
  · exact (Finset.ssubset_iff_subset_ne.mp hEH).2 rfl
  · exact no_old_subset_core hF hsel hproper (Finset.mem_sdiff.mp hE).1
      (Finset.ssubset_iff_subset_ne.mp hEH).1

theorem unit_not_subset_petal {F : CNF V} {c : ℕ} {H P U : Clause V}
    (hnt : ∀ C ∈ F, ¬ C.IsTautology) (hP : P ∈ petals F c H)
    (hU : U ∈ negatedCoreUnits H) : ¬ U ⊆ P := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hP
  intro hsub
  apply hnt C (selected_subset F c H hC)
  exact ⟨l, (mem_selected.mp hC).2.2 hl,
    (Finset.mem_sdiff.mp (hsub (Finset.mem_singleton_self _))).1⟩

theorem petals_subset_childB {F : CNF V} {c : ℕ} {H : Clause V}
    (hF : SunflowerBranch.Antichain F) (hH : H.Nonempty)
    (hnt : ∀ C ∈ F, ¬ C.IsTautology) : petals F c H ⊆ childB F c H := by
  intro P hP
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hP), ?_⟩
  rintro ⟨E, hE, hEP⟩
  obtain ⟨hEPsub, hEPne⟩ := Finset.ssubset_iff_subset_ne.mp hEP
  rcases Finset.mem_union.mp hE with hE | hE
  · rcases Finset.mem_union.mp hE with hE | hE
    · exact no_old_subset_petal hF hH hP (Finset.mem_sdiff.mp hE).1 hEPsub
    · exact hEPne (Finset.eq_of_subset_of_card_le hEPsub
        (by rw [petal_card hP, petal_card hE]))
  · exact unit_not_subset_petal hnt hP hE hEPsub

theorem parent_clause_nonempty {F : CNF V} {c : ℕ} {H C : Clause V}
    (hF : SunflowerBranch.Antichain F) (hsel : (selected F c H).Nonempty)
    (hproper : H.card < c) (hC : C ∈ F) : C.Nonempty := by
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  exact no_old_subset_core hF hsel hproper hC (by rw [he]; exact Finset.empty_subset _)

theorem rawB_clause_nonempty {F : CNF V} {c : ℕ} {H C : Clause V}
    (hF : SunflowerBranch.Antichain F) (hsel : (selected F c H).Nonempty)
    (hproper : H.card < c)
    (hC : C ∈ ((F \ selected F c H) ∪ petals F c H) ∪ negatedCoreUnits H) :
    C.Nonempty := by
  rcases Finset.mem_union.mp hC with hC | hC
  · rcases Finset.mem_union.mp hC with hC | hC
    · exact parent_clause_nonempty hF hsel hproper (Finset.mem_sdiff.mp hC).1
    · apply Finset.card_pos.mp
      rw [petal_card hC]
      exact Nat.sub_pos_of_lt hproper
  · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.singleton_nonempty _

theorem units_subset_childB {F : CNF V} {c : ℕ} {H : Clause V}
    (hF : SunflowerBranch.Antichain F) (hsel : (selected F c H).Nonempty)
    (hproper : H.card < c) : negatedCoreUnits H ⊆ childB F c H := by
  intro U hU
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_union_right _ hU, ?_⟩
  rintro ⟨E, hE, hEU⟩
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hU
  have hne := rawB_clause_nonempty hF hsel hproper hE
  rw [Finset.eq_empty_of_ssubset_singleton hEU] at hne
  exact Finset.not_nonempty_empty hne

theorem insertedB_subset_childB {F : CNF V} {c : ℕ} {H : Clause V}
    (hF : SunflowerBranch.Antichain F) (hsel : (selected F c H).Nonempty)
    (hH : H.Nonempty) (hproper : H.card < c)
    (hnt : ∀ C ∈ F, ¬ C.IsTautology) : insertedB F c H ⊆ childB F c H := by
  intro C hC
  rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hC).1 with hC | hC
  · exact petals_subset_childB hF hH hnt hC
  · exact units_subset_childB hF hsel hproper hC

theorem petals_subset_insertedB {F : CNF V} {c : ℕ} {H : Clause V}
    (hF : SunflowerBranch.Antichain F) (hH : H.Nonempty) :
    petals F c H ⊆ insertedB F c H := by
  intro P hP
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hP, petal_new hF hH hP⟩

theorem childA_subset (F : CNF V) (c : ℕ) (H : Clause V) :
    childA F c H ⊆ F ∪ {H} := by
  intro C hC
  rcases Finset.mem_insert.mp (absorb_subset _ hC) with rfl | hC
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hC).1

theorem childB_subset (F : CNF V) (c : ℕ) (H : Clause V) :
    childB F c H ⊆ F ∪ insertedB F c H := by
  intro C hC
  by_cases hCF : C ∈ F
  · exact Finset.mem_union_left _ hCF
  · apply Finset.mem_union_right
    apply Finset.mem_sdiff.mpr
    refine ⟨?_, hCF⟩
    rcases Finset.mem_union.mp (absorb_subset _ hC) with hC | hC
    · rcases Finset.mem_union.mp hC with hC | hC
      · exact False.elim (hCF (Finset.mem_sdiff.mp hC).1)
      · exact Finset.mem_union_left _ hC
    · exact Finset.mem_union_right _ hC

theorem insertedB_disjoint (F : CNF V) (c : ℕ) (H : Clause V) :
    Disjoint F (insertedB F c H) := Finset.disjoint_sdiff

theorem removed_childA_contains_core {F : CNF V} {c : ℕ} {H C : Clause V}
    (hF : SunflowerBranch.Antichain F) (hproper : H.card < c)
    (hC : C ∈ F) (hremoved : C ∉ childA F c H) : H ⊂ C := by
  by_cases hsel : C ∈ selected F c H
  · exact core_strict_subset hsel hproper
  · have hraw : C ∈ insert H (F \ selected F c H) :=
      Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hC, hsel⟩)
    have hex : ∃ E ∈ insert H (F \ selected F c H), E ⊂ C := by
      by_contra h
      exact hremoved (Finset.mem_filter.mpr ⟨hraw, h⟩)
    obtain ⟨E, hE, hEC⟩ := hex
    rcases Finset.mem_insert.mp hE with rfl | hE
    · exact hEC
    · exact False.elim ((Finset.ssubset_iff_subset_ne.mp hEC).2
        (hF E (Finset.mem_sdiff.mp hE).1 C hC
          (Finset.ssubset_iff_subset_ne.mp hEC).1))

theorem removed_childB_contains_inserted {F : CNF V} {c : ℕ} {H C : Clause V}
    (hF : SunflowerBranch.Antichain F) (hH : H.Nonempty)
    (hC : C ∈ F) (hremoved : C ∉ childB F c H) :
    ∃ P ∈ insertedB F c H, P ⊂ C := by
  by_cases hsel : C ∈ selected F c H
  · exact ⟨C \ H, petals_subset_insertedB hF hH
      (Finset.mem_image.mpr ⟨C, hsel, rfl⟩), petal_strict_subset hsel hH⟩
  · have hraw : C ∈ ((F \ selected F c H) ∪ petals F c H) ∪ negatedCoreUnits H :=
      Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hC, hsel⟩))
    have hex : ∃ E ∈ ((F \ selected F c H) ∪ petals F c H) ∪ negatedCoreUnits H,
        E ⊂ C := by
      by_contra h
      exact hremoved (Finset.mem_filter.mpr ⟨hraw, h⟩)
    obtain ⟨E, hE, hEC⟩ := hex
    have hEF : E ∉ F := by
      intro hEF
      exact (Finset.ssubset_iff_subset_ne.mp hEC).2
        (hF E hEF C hC (Finset.ssubset_iff_subset_ne.mp hEC).1)
    refine ⟨E, Finset.mem_sdiff.mpr ⟨?_, hEF⟩, hEC⟩
    rcases Finset.mem_union.mp hE with hE | hE
    · rcases Finset.mem_union.mp hE with hE | hE
      · exact False.elim (hEF (Finset.mem_sdiff.mp hE).1)
      · exact Finset.mem_union_left _ hE
    · exact Finset.mem_union_right _ hE

theorem insertedB_nonempty {F : CNF V} {c : ℕ} {H P : Clause V}
    (hproper : H.card < c) (hP : P ∈ insertedB F c H) : P.Nonempty := by
  rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hP).1 with hP | hP
  · apply Finset.card_pos.mp
    rw [petal_card hP]
    exact Nat.sub_pos_of_lt hproper
  · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hP
    exact Finset.singleton_nonempty _

theorem insertedB_width_lt {F : CNF V} {c : ℕ} {H P : Clause V}
    (hH : H.Nonempty) (hproper : H.card < c) (hP : P ∈ insertedB F c H) :
    P.card < c := by
  have hHpos := Finset.card_pos.mpr hH
  rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hP).1 with hP | hP
  · rw [petal_card hP]
    omega
  · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hP
    rw [Finset.card_singleton]
    omega

theorem childA_antichain (F : CNF V) (c : ℕ) (H : Clause V) :
    SunflowerBranch.Antichain (childA F c H) := SunflowerBranch.antichain_absorb _

theorem childB_antichain (F : CNF V) (c : ℕ) (H : Clause V) :
    SunflowerBranch.Antichain (childB F c H) := SunflowerBranch.antichain_absorb _

theorem childA_not_tautological {F : CNF V} {c : ℕ} {H : Clause V}
    (hnt : ∀ C ∈ F, ¬ C.IsTautology) (hsel : (selected F c H).Nonempty) :
    ∀ C ∈ childA F c H, ¬ C.IsTautology := by
  intro C hC
  rcases Finset.mem_insert.mp (absorb_subset _ hC) with hCH | hC
  · subst C
    obtain ⟨D, hD⟩ := hsel
    exact SunflowerBranch.not_tautology_of_subset (mem_selected.mp hD).2.2
      (hnt D (selected_subset F c H hD))
  · exact hnt C (Finset.mem_sdiff.mp hC).1

theorem childB_not_tautological {F : CNF V} {c : ℕ} {H : Clause V}
    (hnt : ∀ C ∈ F, ¬ C.IsTautology) :
    ∀ C ∈ childB F c H, ¬ C.IsTautology := by
  intro C hC
  rcases Finset.mem_union.mp (absorb_subset _ hC) with hC | hC
  · rcases Finset.mem_union.mp hC with hC | hC
    · exact hnt C (Finset.mem_sdiff.mp hC).1
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
      exact SunflowerBranch.not_tautology_of_subset Finset.sdiff_subset
        (hnt D (selected_subset F c H hD))
  · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hC
    rintro ⟨a, ha, hna⟩
    have ha' := Finset.mem_singleton.mp ha
    have hna' := Finset.mem_singleton.mp hna
    have h := congrArg Literal.positive (ha' ▸ hna')
    cases l with
    | mk v p => cases p <;> cases h

theorem childA_widthAtMost {F : CNF V} {c k : ℕ} {H : Clause V}
    (hwidth : WidthAtMost k F) (hsel : (selected F c H).Nonempty)
    (hproper : H.card < c) : WidthAtMost k (childA F c H) := by
  intro C hC
  rcases Finset.mem_union.mp (childA_subset F c H hC) with hC | hC
  · exact hwidth C hC
  · have hCH := Finset.mem_singleton.mp hC
    obtain ⟨D, hD⟩ := hsel
    have hck : c ≤ k := (mem_selected.mp hD).2.1 ▸ hwidth D (selected_subset F c H hD)
    rw [hCH]
    exact hproper.le.trans hck

theorem childB_widthAtMost {F : CNF V} {c k : ℕ} {H : Clause V}
    (hwidth : WidthAtMost k F) (hsel : (selected F c H).Nonempty)
    (hH : H.Nonempty) (hproper : H.card < c) : WidthAtMost k (childB F c H) := by
  intro C hC
  rcases Finset.mem_union.mp (childB_subset F c H hC) with hC | hC
  · exact hwidth C hC
  · obtain ⟨D, hD⟩ := hsel
    have hck : c ≤ k := (mem_selected.mp hD).2.1 ▸ hwidth D (selected_subset F c H hD)
    exact (insertedB_width_lt hH hproper hC).le.trans hck

open scoped BigOperators

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriority
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Appendix A: smallest-width, largest-core selection and marked degrees. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority

open OAI.Algorithms.SubexponentialSAT.SAT DisjointBranch
open scoped BigOperators

variable {n : ℕ}

/-- Number of width-`c` clauses containing a literal core. -/
def degree {V : Type*} [DecidableEq V] (F : CNF V) (c : ℕ) (H : Clause V) : ℕ :=
  (selected F c H).card

def orderedClauses (F : CNF (Fin n)) : List (Clause (Fin n)) :=
  let r := fun C D : Clause (Fin n) => Encoding.clauseNumbers C ≤ Encoding.clauseNumbers D
  letI : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  letI : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  letI : Std.Antisymm r :=
    ⟨fun _ _ h h' => Encoding.clauseNumbers_injective (le_antisymm h h')⟩
  F.sort r

@[simp] theorem mem_orderedClauses (F : CNF (Fin n)) (C : Clause (Fin n)) :
    C ∈ orderedClauses F ↔ C ∈ F := by simp [orderedClauses]

@[simp] theorem length_orderedClauses (F : CNF (Fin n)) :
    (orderedClauses F).length = F.card := by simp [orderedClauses]

/-- Enumerate clause/core pairs, never tuples of parameter-dependent size. -/
def candidates (F : CNF (Fin n)) : List (ℕ × Clause (Fin n)) :=
  (orderedClauses F).flatMap fun C =>
    (orderedClauses C.powerset).map fun H => (C.card, H)

@[simp] theorem mem_candidates (F : CNF (Fin n)) (c : ℕ) (H : Clause (Fin n)) :
    (c, H) ∈ candidates F ↔ ∃ C ∈ F, C.card = c ∧ H ⊆ C := by
  simp only [candidates, List.mem_flatMap, List.mem_map, mem_orderedClauses,
    Finset.mem_powerset, Prod.mk.injEq]
  constructor
  · rintro ⟨C, hC, K, hK, hcard, rfl⟩
    exact ⟨C, hC, hcard, hK⟩
  · rintro ⟨C, hC, hcard, hH⟩
    exact ⟨C, hC, H, hH, hcard, rfl⟩

/-- The threshold is tested by exact natural arithmetic. -/
def violatingCandidates (F : CNF (Fin n)) (M : ℕ) : List (ℕ × Clause (Fin n)) :=
  (candidates F).filter fun p =>
    decide (0 < p.2.card ∧ p.2.card < p.1 ∧ M ^ (p.1 - p.2.card) ≤ degree F p.1 p.2)

/-- The lexicographic key orders smaller widths first and larger cores first. -/
def select (F : CNF (Fin n)) (M : ℕ) : Option (ℕ × Clause (Fin n)) :=
  (violatingCandidates F M).argmin fun p =>
    (toLex (p.1, OrderDual.toDual p.2.card) : ℕ ×ₗ ℕᵒᵈ)

@[simp] theorem mem_violatingCandidates (F : CNF (Fin n)) (M c : ℕ)
    (H : Clause (Fin n)) :
    (c, H) ∈ violatingCandidates F M ↔
      (∃ C ∈ F, C.card = c ∧ H ⊆ C) ∧ 0 < H.card ∧ H.card < c ∧
        M ^ (c - H.card) ≤ degree F c H := by
  simp [violatingCandidates]

/-- The local consequences of the source priority, independent of deterministic tie order. -/
structure Priority (F : CNF (Fin n)) (M c : ℕ) (H : Clause (Fin n)) : Prop where
  exists_clause : ∃ C ∈ F, C.card = c ∧ H ⊆ C
  core_nonempty : 0 < H.card
  core_proper : H.card < c
  threshold : M ^ (c - H.card) ≤ degree F c H
  minimum : ∀ {j : ℕ} (S : Clause (Fin n)), 0 < S.card → S.card < j → j < c →
    degree F j S < M ^ (j - S.card)
  maximum : ∀ S : Clause (Fin n), H.card < S.card → S.card < c →
    degree F c S < M ^ (c - S.card)

theorem Priority.spec {F : CNF (Fin n)} {M c : ℕ} {H : Clause (Fin n)}
    (h : Priority F M c H) :
    (∃ C ∈ F, C.card = c ∧ H ⊆ C) ∧ 0 < H.card ∧ H.card < c ∧
      M ^ (c - H.card) ≤ degree F c H :=
  ⟨h.exists_clause, h.core_nonempty, h.core_proper, h.threshold⟩

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseCharging
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Appendix A, insertion recurrence and the resulting path budgets. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCharging

open scoped BigOperators

def depthConstant (k M : ℕ) : ℕ :=
  4 * ∑ j ∈ Finset.range (k - 1), (3 * M) ^ j

def rightConstant (k : ℕ) : ℕ :=
  4 * ∑ j ∈ Finset.range (k - 1), 3 ^ j

section SelectedTrace

open RemovalCharging DisjointBranch

variable {n T : ℕ}

theorem path_invariants (F : ℕ → SAT.CNF (Fin n)) (c : ℕ → ℕ)
    (H : ℕ → SAT.Clause (Fin n)) (b : ℕ → Bool) (M k : ℕ)
    (hselect : ∀ t < T, SparsePriority.Priority (F t) M (c t) (H t))
    (hnext : ∀ t < T, F (t + 1) =
      if b t then childB (F t) (c t) (H t) else childA (F t) (c t) (H t))
    (hanti : SunflowerBranch.Antichain (F 0))
    (hnt : ∀ C ∈ F 0, ¬ C.IsTautology) (hwidth : SAT.WidthAtMost k (F 0)) :
    ∀ t ≤ T, SunflowerBranch.Antichain (F t) ∧
      (∀ C ∈ F t, ¬ C.IsTautology) ∧ SAT.WidthAtMost k (F t) := by
  intro t ht
  induction t with
  | zero => exact ⟨hanti, hnt, hwidth⟩
  | succ t ih =>
    have htT : t < T := by omega
    obtain ⟨_, hn, hw⟩ := ih (by omega)
    have hs := (hselect t htT).spec
    have hsel : (selected (F t) (c t) (H t)).Nonempty := by
      obtain ⟨C, hCF, hCc, hHC⟩ := hs.1
      exact ⟨C, mem_selected.mpr ⟨hCF, hCc, hHC⟩⟩
    rw [hnext t htT]
    cases hb : b t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨childA_antichain _ _ _, childA_not_tautological hn hsel,
        childA_widthAtMost hw hsel hs.2.2.1⟩
    · simp only [↓reduceIte]
      exact ⟨childB_antichain _ _ _, childB_not_tautological hn,
        childB_widthAtMost hw hsel (Finset.card_pos.mp hs.2.1) hs.2.2.1⟩

/-- The concrete replacement trace induced by a selected formula path. -/
def selectedTrace (F : ℕ → SAT.CNF (Fin n)) (c : ℕ → ℕ)
    (H : ℕ → SAT.Clause (Fin n)) (b : ℕ → Bool) (M k : ℕ)
    (hselect : ∀ t < T, SparsePriority.Priority (F t) M (c t) (H t))
    (hnext : ∀ t < T, F (t + 1) =
      if b t then childB (F t) (c t) (H t) else childA (F t) (c t) (H t))
    (hanti : SunflowerBranch.Antichain (F 0))
    (hnt : ∀ C ∈ F 0, ¬ C.IsTautology) (hwidth : SAT.WidthAtMost k (F 0)) :
    Trace (SAT.Literal (Fin n)) T where
  formula := F
  inserted := fun t => if b t then insertedB (F t) (c t) (H t) else {H t}
  next_subset := by
    intro t ht
    rw [hnext t ht]
    cases hb : b t <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact childA_subset _ _ _
    · exact childB_subset _ _ _
  inserted_live := by
    intro t ht
    have hinv := path_invariants F c H b M k hselect hnext hanti hnt hwidth t (by omega)
    have hs := (hselect t ht).spec
    have hsel : (selected (F t) (c t) (H t)).Nonempty := by
      obtain ⟨C, hCF, hCc, hHC⟩ := hs.1
      exact ⟨C, mem_selected.mpr ⟨hCF, hCc, hHC⟩⟩
    rw [hnext t ht]
    cases hb : b t <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact Finset.singleton_subset_iff.mpr (core_mem_childA hinv.1 hsel hs.2.2.1)
    · exact insertedB_subset_childB hinv.1 hsel (Finset.card_pos.mp hs.2.1)
        hs.2.2.1 hinv.2.1
  fresh := by
    intro t ht
    have hinv := path_invariants F c H b M k hselect hnext hanti hnt hwidth t (by omega)
    have hs := (hselect t ht).spec
    cases hb : b t <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · apply Finset.disjoint_singleton_right.mpr
      apply core_new hinv.1 _ hs.2.2.1
      obtain ⟨C, hCF, hCc, hHC⟩ := hs.1
      exact ⟨C, mem_selected.mpr ⟨hCF, hCc, hHC⟩⟩
    · exact insertedB_disjoint _ _ _
  inserted_nonempty := by
    intro t ht Q hQ
    have hs := (hselect t ht).spec
    cases hb : b t <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hQ
    · have hQH := Finset.mem_singleton.mp hQ
      rw [hQH]
      exact Finset.card_pos.mp hs.2.1
    · exact insertedB_nonempty hs.2.2.1 hQ
  removed_subset := by
    intro t ht C hC hgone
    have hinv := path_invariants F c H b M k hselect hnext hanti hnt hwidth t (by omega)
    have hs := (hselect t ht).spec
    rw [hnext t ht] at hgone
    cases hb : b t <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hgone ⊢
    · exact ⟨H t, Finset.mem_singleton_self _,
        removed_childA_contains_core hinv.1 hs.2.2.1 hC hgone⟩
    · exact removed_childB_contains_inserted hinv.1 (Finset.card_pos.mp hs.2.1) hC hgone

inductive SelectedPath (M : ℕ) : SAT.CNF (Fin n) → List Bool → SAT.CNF (Fin n) → Prop
  | nil (F : SAT.CNF (Fin n)) : SelectedPath M F [] F
  | step {F G : SAT.CNF (Fin n)} {p : List Bool} {c : ℕ} {H : SAT.Clause (Fin n)}
      (b : Bool) (hselect : SparsePriority.Priority F M c H)
      (tail : SelectedPath M (if b then childB F c H else childA F c H) p G) :
      SelectedPath M F (b :: p) G

end SelectedTrace

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCharging
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseBudget
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharp numerical budgets for disjoint counting sparsification

The frozen counting manuscript, Appendix A, lines 1991–2054. These numerical lemmas do not assert the
existence of a sparsification tree or a primitive implementation.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudget

open Finset
open scoped BigOperators

/-- The literal-degree sum in the source's leaf occurrence estimate. -/
def occurrenceCap (k M : ℕ) : ℕ := 2 * ∑ j ∈ range k, M ^ j

/-- An explicit constant exponent absorbs the affine term in the dyadic test. -/
theorem control_exponent (a q γ : ℕ) :
    let T := 2 * (γ * (a + 4 * q + 1) + 1)
    1 ≤ T ∧ γ ≤ 2 ^ T ∧ γ * (a + q * (T + 2)) ≤ 2 ^ T := by
  let u := γ * (a + 4 * q + 1) + 1
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hγ : γ ≤ u := by dsimp [u] <;> nlinarith
  have hconstant : γ * a + 2 * γ * q ≤ u := by dsimp [u] <;> nlinarith
  have hslope : 2 * γ * q + 1 ≤ u := by dsimp [u] <;> nlinarith
  have hp : u ≤ 2 ^ u := (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hsquare : u ^ 2 ≤ 2 ^ (2 * u) := by
    calc
      u ^ 2 ≤ (2 ^ u) ^ 2 := Nat.pow_le_pow_left hp 2
      _ = 2 ^ (2 * u) := by rw [← pow_mul, Nat.mul_comm]
  have hscaled := Nat.mul_le_mul_right u hslope
  have hlinear : γ * (a + q * (2 * u + 2)) ≤ u ^ 2 := by
    nlinarith
  refine ⟨by dsimp [u] at *; omega, ?_, hlinear.trans hsquare⟩
  exact hγ.trans ((by nlinarith : u ≤ u ^ 2).trans hsquare)

/-- A dyadic witness of order `s log s`, rather than the old quadratic witness.
The source's test uses `clog 2 (4 C M)`, so every comparison is integral. -/
theorem dyadic_witness (C : ℕ → ℕ) (a q γ s : ℕ) (hs : 0 < s)
    (hC : ∀ M, 2 ≤ M → C M ≤ a * M ^ q) :
    ∃ T e : ℕ, 1 ≤ T ∧ γ ≤ 2 ^ e ∧ 2 ≤ 2 ^ e ∧
      γ * Nat.clog 2 (4 * C (2 ^ e) * 2 ^ e) * s ≤ 2 ^ e ∧
      2 ^ e ≤ (4 * 2 ^ T) * s * (Nat.log 2 s + 1) ∧
      e ≤ T + 2 * (Nat.log 2 s + 1) ∧
      T = 2 * (γ * (a + 2 + 4 * (q + 1) + 1) + 1) := by
  let T := 2 * (γ * (a + 2 + 4 * (q + 1) + 1) + 1)
  let l := Nat.log 2 s + 1
  let t := Nat.log 2 l + 1
  let e := T + l + t
  obtain ⟨hT, hγT, hcontrol⟩ := control_exponent (a + 2) (q + 1) γ
  have hl : 0 < l := by dsimp [l]; omega
  have ht : t ≤ l := Nat.succ_le_of_lt (Nat.log_lt_self 2 (by omega))
  have hslow : s ≤ 2 ^ l := (Nat.lt_pow_succ_log_self (by decide) s).le
  have hllow : l ≤ 2 ^ t := (Nat.lt_pow_succ_log_self (by decide) l).le
  have hsup : 2 ^ l ≤ 2 * s := by
    calc
      2 ^ l = 2 ^ Nat.log 2 s * 2 := by rw [show l = Nat.log 2 s + 1 from rfl, pow_succ]
      _ ≤ s * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (by omega))
      _ = 2 * s := Nat.mul_comm _ _
  have htup : 2 ^ t ≤ 2 * l := by
    calc
      2 ^ t = 2 ^ Nat.log 2 l * 2 := by rw [show t = Nat.log 2 l + 1 from rfl, pow_succ]
      _ ≤ l * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (by omega))
      _ = 2 * l := Nat.mul_comm _ _
  have he : 1 ≤ e := by dsimp [e, T] at *; omega
  have hM : 2 ≤ 2 ^ e := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hcoeff : 4 * a ≤ 2 ^ (a + 2) := by
    calc
      4 * a ≤ 4 * 2 ^ a := Nat.mul_le_mul_left 4 (Nat.lt_pow_self (by decide)).le
      _ = 2 ^ (a + 2) := by rw [pow_add]; norm_num <;> ring
  have hbase : 4 * C (2 ^ e) * 2 ^ e ≤ 2 ^ (a + 2 + (q + 1) * e) := by
    calc
      4 * C (2 ^ e) * 2 ^ e ≤ 4 * (a * (2 ^ e) ^ q) * 2 ^ e :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hC _ hM))
      _ = (4 * a) * (2 ^ e) ^ (q + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (a + 2) * (2 ^ e) ^ (q + 1) := Nat.mul_le_mul_right _ hcoeff
      _ = 2 ^ (a + 2 + (q + 1) * e) := by
        rw [← pow_mul, ← pow_add, Nat.mul_comm e (q + 1)]
  have hlog : Nat.clog 2 (4 * C (2 ^ e) * 2 ^ e) ≤ a + 2 + (q + 1) * e :=
    (Nat.le_pow_iff_clog_le (by decide)).mp hbase
  have htl : T ≤ T * l := Nat.le_mul_of_pos_right T hl
  have hal : a + 2 ≤ (a + 2) * l := Nat.le_mul_of_pos_right (a + 2) hl
  have het : e ≤ (T + 2) * l := by dsimp [e] <;> nlinarith
  have hbound : a + 2 + (q + 1) * e ≤ (a + 2 + (q + 1) * (T + 2)) * l := by
    have := Nat.mul_le_mul_left (q + 1) het
    nlinarith
  have hbudget : γ * Nat.clog 2 (4 * C (2 ^ e) * 2 ^ e) * s ≤ 2 ^ e := by
    calc
      γ * Nat.clog 2 (4 * C (2 ^ e) * 2 ^ e) * s ≤
          γ * ((a + 2 + (q + 1) * (T + 2)) * l) * s := by
        exact Nat.mul_le_mul_right s (Nat.mul_le_mul_left γ (hlog.trans hbound))
      _ = (γ * (a + 2 + (q + 1) * (T + 2))) * s * l := by ring
      _ ≤ 2 ^ T * s * l := by exact Nat.mul_le_mul_right l (Nat.mul_le_mul_right s hcontrol)
      _ ≤ 2 ^ T * 2 ^ l * 2 ^ t := Nat.mul_le_mul (Nat.mul_le_mul_left _ hslow) hllow
      _ = 2 ^ e := by
        calc
          2 ^ T * 2 ^ l * 2 ^ t = 2 ^ (T + l) * 2 ^ t :=
            congrArg (fun x : ℕ => x * 2 ^ t) (pow_add 2 T l).symm
          _ = 2 ^ e := (pow_add 2 (T + l) t).symm
  refine ⟨T, e, hT, ?_, hM, hbudget, ?_, ?_, rfl⟩
  · exact hγT.trans (Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega))
  · calc
      2 ^ e = 2 ^ T * 2 ^ l * 2 ^ t := by dsimp [e]; rw [pow_add, pow_add]
      _ ≤ 2 ^ T * (2 * s) * (2 * l) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hsup) htup
      _ = (4 * 2 ^ T) * s * (Nat.log 2 s + 1) := by dsimp [l] <;> ring
  · dsimp [e]; omega

open SparseCharging

theorem depthConstant_le (k M : ℕ) (hM : 2 ≤ M) :
    depthConstant k M ≤ (4 * (k - 1) * 3 ^ (k - 2)) * M ^ (k - 2) := by
  have hsum : (∑ j ∈ range (k - 1), (3 * M) ^ j) ≤
      (k - 1) * (3 * M) ^ (k - 2) := by
    calc
      _ ≤ ∑ _j ∈ range (k - 1), (3 * M) ^ (k - 2) := by
        apply sum_le_sum
        intro j hj
        exact Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hj; omega)
      _ = _ := by simp
  calc
    depthConstant k M ≤ 4 * ((k - 1) * (3 * M) ^ (k - 2)) := Nat.mul_le_mul_left _ hsum
    _ = _ := by rw [mul_pow]; ring

/-- Exact source test at the candidate `M = 2^e`, for the rational numerator `a`
and denominator `b`. Only integer arithmetic and a ceiling logarithm occur. -/
def parameterTest (k a b e : ℕ) : Bool :=
  decide (2 ≤ 2 ^ e ∧ rightConstant k ≤ 2 ^ e ∧
    rightConstant k * Nat.clog 2 (4 * depthConstant k (2 ^ e) * 2 ^ e) * b ≤
      a * 2 ^ e)

/-- Conservative inverse of a positive rational budget. -/
def inverseIndex (a b : ℕ) : ℕ := (b - 1) / a + 1

theorem inverseIndex_mul (a b : ℕ) (ha : 0 < a) : b ≤ a * inverseIndex a b := by
  have := Nat.lt_mul_div_succ (b - 1) ha
  dsimp [inverseIndex]
  omega

/-- The search terminates, with a fully explicit coefficient depending only on
`k`. This theorem counts candidates; primitive bit costs are proved separately. -/
theorem exists_parameter (k a b : ℕ) (ha : 0 < a) :
    ∃ e, parameterTest k a b e = true := by
  let s := inverseIndex a b
  obtain ⟨T, e, _, hγ, hM, hbudget, _, _, _⟩ :=
    dyadic_witness (depthConstant k) (4 * (k - 1) * 3 ^ (k - 2)) (k - 2)
      (rightConstant k) s (by exact Nat.zero_lt_succ _)
      (fun M hM => depthConstant_le k M hM)
  refine ⟨e, ?_⟩
  simp only [parameterTest, decide_eq_true_eq]
  refine ⟨hM, hγ, ?_⟩
  calc
    rightConstant k * Nat.clog 2 (4 * depthConstant k (2 ^ e) * 2 ^ e) * b ≤
        rightConstant k * Nat.clog 2 (4 * depthConstant k (2 ^ e) * 2 ^ e) * (a * s) :=
      Nat.mul_le_mul_left _ (inverseIndex_mul a b ha)
    _ = a * (rightConstant k * Nat.clog 2 (4 * depthConstant k (2 ^ e) * 2 ^ e) * s) := by ring
    _ ≤ a * 2 ^ e := Nat.mul_le_mul_left a hbudget

/-- First passing power of two in the source's deterministic search. -/
def chooseExponent (k a b : ℕ) (ha : 0 < a) : ℕ := Nat.find (exists_parameter k a b ha)

def chooseM (k a b : ℕ) (ha : 0 < a) : ℕ := 2 ^ chooseExponent k a b ha

theorem rational_data (σ : ℚ) (hσ : 0 < σ) :
    0 < σ.num.natAbs ∧ (σ.num.natAbs : ℝ) / σ.den = (σ : ℝ) := by
  have hnum : 0 < σ.num := Rat.num_pos.mpr hσ
  have habs : (σ.num.natAbs : ℤ) = σ.num := Int.natAbs_of_nonneg hnum.le
  refine ⟨Int.natAbs_pos.mpr (ne_of_gt hnum), ?_⟩
  rw [Rat.cast_def]
  congr 1
  simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) habs

/-- The source selector on a positive rational budget, preserving its exact
numerator and denominator in every comparison. -/
def chooseForSigma (k : ℕ) (σ : ℚ) (hσ : 0 < σ) : ℕ :=
  chooseM k σ.num.natAbs σ.den (rational_data σ hσ).1


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudget
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseControllerProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Concrete control composition for fixed finite bit commands. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCountProgram.Controller

open BitProgram StructuredCalls

/-- The list is part of finite control, chosen with `k`, not an input table. -/
def firstHit {R S : ℕ} (flag : Fin R) : List (Cmd R S) → Cmd R S
  | [] => .base .skip
  | command :: rest => .ite flag (.base .skip) (.seq command (firstHit flag rest))


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCountProgram.Controller
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseFrontierProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Concrete LIFO storage for normalized formula bodies.

Stack zero is the current body, stack two is the framed pending list, and stack
three is scratch. Stack one is preserved and may hold the declared variable
count. The list's final false bit is retained; emptiness is tested by peeking,
so an empty frontier never causes an unguarded removal of a sentinel.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseFrontierProgram

open BitProgram StructuredCalls SubexpPostfixControl

/-- The splitter may already return framed children. This fixed command
consumes B then A and never touches the saved declared-variable word. -/
def pushPair : Cmd 4 5 :=
  .seq (.call (ExecWorklistProgram.copyAt 3 0))
    (.call (ExecWorklistProgram.copyAt 2 0))

def pushPairProgram : Program 4 5 (size pushPair + 1) := compiled pushPair 2 0

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseFrontierProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseCountProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Appendix A: the mathematical depth-first transition and its count invariant.

The transition below specifies a leaf operation by its exact count. It is not a
primitive implementation of that operation, and no bit-time bound is asserted.
The pending list retains the current node and one sibling per branch on the
active path; completed leaves are discarded immediately.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCountProgram

open SAT DisjointBranch
open scoped BigOperators

variable {n : ℕ}

structure Entry (n : ℕ) where
  formula : CNF (Fin n)
  depth : ℕ

structure State (n : ℕ) where
  pending : List (Entry n)
  total : ℕ

def mass (s : State n) : ℕ :=
  s.total + (s.pending.map fun e => count e.formula).sum

/-- The count/frontier invariant does not depend on tie breaking. A physical
selector must separately certify sparsity and the sharp priority conditions. -/
inductive Transition : State n → State n → Prop
  | idle (total : ℕ) : Transition ⟨[], total⟩ ⟨[], total⟩
  | leaf (node : Entry n) (rest : List (Entry n)) (total : ℕ) :
      Transition ⟨node :: rest, total⟩ ⟨rest, total + count node.formula⟩
  | branch (node : Entry n) (rest : List (Entry n)) (total c : ℕ) (H : Clause (Fin n)) :
      Transition ⟨node :: rest, total⟩
        ⟨⟨childA node.formula c H, node.depth + 1⟩ ::
          ⟨childB node.formula c H, node.depth + 1⟩ :: rest, total⟩

inductive Transitions : ℕ → State n → State n → Prop
  | refl (s : State n) : Transitions 0 s s
  | cons {s u t : State n} {steps : ℕ} : Transition s u →
      Transitions steps u t → Transitions (steps + 1) s t

def potential (s : State n) : ℕ :=
  (s.pending.map fun e => 3 ^ SunflowerBranch.literalMass e.formula).sum

/-- The physical serialized search may use any fixed tie order satisfying the
source priority. This proof-only tree imposes no runtime storage obligation. -/
inductive PriorityDerivation (M : ℕ) : CNF (Fin n) → BranchTree.Tree → Prop
  | leaf {F} : SparsePriority.select F M = none → PriorityDerivation M F .leaf
  | branch {F c H A B} : SparsePriority.Priority F M c H →
      PriorityDerivation M (childA F c H) A → PriorityDerivation M (childB F c H) B →
      PriorityDerivation M F (.branch A B)

/-- A width-`k` set of clauses has polynomial-size explicit syntax. -/
def formulaBound (n k : ℕ) : ℕ :=
  n + 2 + (4 + (8 * n + 8) * k) * ((k + 1) * (2 * n + 1) ^ k)

/-- This is the actual callback body encoding, in its retained raw clause order. -/
def encodeBody (F : RawCNF n) : List Bool :=
  Encoding.encodeList (Encoding.encodeList Encoding.encodeNat)
    (F.map (List.map Encoding.literalCode))


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCountProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseDFSBoundarySpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Physical storage at the depth-first controller boundary.

Only framed formula bodies occur on the pending stack. The mathematical depth
is a proof index and is not serialized. Both children, the current formula,
the declared-variable word, and the two count words are charged simultaneously.
These bounds apply to the actual fixed frontier and accumulator routines after
injective port relocation. The final DFS must still establish its boundary
invariant and bounds for the concrete selector, splitter, and leaf commands.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSBoundarySpace

open BitProgram StructuredCalls

/-- Local pending, saved-n, framed children and scratch ports. -/
def pairStack : Fin 5 ↪ Fin 31 where
  toFun := ![24, 25, 26, 27, 0]
  inj' := by decide

/-- DFS bookkeeping retains its original ports inside the frozen 1220-stack ABI.
Current formula, threshold, frontier, header and counts lie above its low scratch bank.
View port zero remains scratch, while view port thirteen is the formula. -/
def rootEmbedding : Fin 31 ↪ Fin 1220 where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 265, 14, 15, 16, 17, 18,
    259, 20, 21, 22, 23, 257, 258, 261, 262, 260, 263, 30]
  inj' := by decide

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSBoundarySpace
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_BinaryCompareProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Minimal actual binary comparison, extracted from SubexpGuardProgram.
Only the concrete Boolean borrow operation and fixed comparison machine are retained.
The source map and hashes are recorded in verification/counting-draft/worker04/extraction.json. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryCompareProgram

open OAI.Algorithms.SubexponentialSAT.BitProgram OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

def borrowBit (a b borrow : Bool) : Bool :=
  ((!a) && (b || borrow)) || (b && borrow)

namespace Compare

/-- Borrow propagation with implicit high zero bits. -/
def carry (c : Bool) : List Bool → List Bool → Bool
  | [], [] => c
  | a :: xs, [] => carry (borrowBit a false c) xs []
  | [], b :: ys => carry (borrowBit false b c) [] ys
  | a :: xs, b :: ys => carry (borrowBit a b c) xs ys
termination_by xs ys => xs.length + ys.length

/-- Eight one-bit registers, two stacks, and twelve fixed labels. Register zero
is the result; both operand stacks are consumed. Entry resets the borrow bit. -/
def program : Program 8 2 12 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code q := match q.val with
    | 0 => .set 0 false 1
    | 1 => .pop 0 1 3 2
    | 2 => .pop 1 2 4 3
    | 3 => .bor 5 3 4 4
    | 4 => .branch 5 5 11
    | 5 => .bnot 6 1 6
    | 6 => .band 6 6 2 7
    | 7 => .bxor 7 1 2 8
    | 8 => .bnot 7 7 9
    | 9 => .band 7 7 0 10
    | 10 => .bor 0 6 7 1
    | _ => .halt

def operandStacks (xs ys : List Bool) (i : Fin 2) : List Bool :=
  if i = 0 then xs else ys

@[simp] theorem operandStacks_left (xs ys : List Bool) : operandStacks xs ys 0 = xs := rfl
@[simp] theorem operandStacks_right (xs ys : List Bool) : operandStacks xs ys 1 = ys := rfl

def cfg (pc : Option (Fin 12)) (regs : Fin 8 → Bool) (xs ys : List Bool) : Cfg 8 2 12 :=
  ⟨pc, regs, operandStacks xs ys⟩

def read (regs : Fin 8 → Bool) (a b : Option Bool) : Fin 8 → Bool :=
  readRegs (readRegs regs 1 3 a) 2 4 b

def roundRegs (regs : Fin 8 → Bool) (a b : Option Bool) : Fin 8 → Bool :=
  let r := read regs a b
  let r := Function.update r 5 (a.isSome || b.isSome)
  let r := Function.update r 6 (!a.getD false)
  let r := Function.update r 6 ((!a.getD false) && b.getD false)
  let r := Function.update r 7 (a.getD false ^^ b.getD false)
  let r := Function.update r 7 (!(a.getD false ^^ b.getD false))
  let r := Function.update r 7 ((!(a.getD false ^^ b.getD false)) && regs 0)
  Function.update r 0 (((!a.getD false) && b.getD false) ||
    ((!(a.getD false ^^ b.getD false)) && regs 0))

def exitRegs (regs : Fin 8 → Bool) : Fin 8 → Bool :=
  Function.update (read regs none none) 5 false

@[simp] theorem exitRegs_borrow (regs : Fin 8 → Bool) : exitRegs regs 0 = regs 0 := by
  simp [exitRegs, read, readRegs]

end Compare

open StructuredProgram

/-- Restrict caller data to the fixed ports of a subroutine. This is assertion
notation, not an instruction available to the program. -/
def restrictState {R S : ℕ} (register : Fin 8 → Fin R) (stack : Fin 2 → Fin S)
    (a : State R S) : State 8 2 :=
  ⟨fun i => a.regs (register i), fun i => a.stacks (stack i)⟩


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryCompareProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpSunflowerProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual finite programs used by sunflower candidate checking

Runtime clause counts and widths remain encoded stack data. The first
primitive counts framed records; it is an actual finite instruction table,
with a trace theorem, rather than a semantic list-length instruction.
-/
namespace SubexponentialSAT.SubexpSunflowerProgram

open BitProgram

namespace CountRecords

def cfg {l : ℕ} (pc : Option (Fin l)) (value present : Bool)
    (input output : List Bool) : Cfg 2 2 l :=
  ⟨pc, ParserProgram.pair value present, ParserProgram.pair input output⟩

/-- Count records into a canonical unary field. Payload bits are skipped by
following their escape tags. The same thirteen labels handle every count. -/
abbrev program : Program 2 2 13 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code q := match q.val with
    | 0 => .set 0 false 1
    | 1 => .push 1 0 2
    | 2 => .pop 0 0 1 3
    | 3 => .branch 0 4 10
    | 4 => .set 0 true 5
    | 5 => .push 1 0 6
    | 6 => .pop 0 0 1 7
    | 7 => .branch 0 8 2
    | 8 => .pop 0 0 1 9
    | 9 => .goto 6
    | 10 => .set 0 false 11
    | 11 => .set 1 false 12
    | _ => .halt

def loopSteps (records : List (List Bool)) : ℕ :=
  4 * (records.map List.length).sum + 6 * records.length + 5

def steps (records : List (List Bool)) : ℕ := loopSteps records + 2

end CountRecords

end SubexponentialSAT.SubexpSunflowerProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriorityPrimitives
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Concrete record-count and emission primitives extracted from supplied sources.
No sparsification schedule or formula evaluator is imported. Provenance is recorded
in verification/counting-draft/worker04/extraction.json. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives

open BitProgram StructuredCalls BinaryArithmetic

namespace Tuple
abbrev Data := State 13 9

def copied (src dst : Fin 9) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks src dst d.stacks⟩

def copy (src dst : Fin 9) : Cmd 13 9 :=
  .call (StackRoutines.copyProgram src dst 8 0 1)

def cleared (port : Fin 9) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks port d.stacks⟩

def clear (port : Fin 9) : Cmd 13 9 := .call (StackRoutines.clearProgram port 0 1)

def workReg (i : Fin 8) : Fin 13 := Fin.castAdd 5 i
def pairPort (left right : Fin 9) (i : Fin 2) : Fin 9 := if i = 0 then left else right

def compare (left right : Fin 9) : Cmd 13 9 :=
  .call (ProgramLinking.liftProgram BinaryCompareProgram.Compare.program workReg (pairPort left right))

end Tuple

namespace Count

open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Tuple
  (Data copied copy cleared clear )

def countReg (i : Fin 2) : Fin 13 := Fin.castAdd 11 i
def countStack (i : Fin 2) : Fin 9 := if i = 0 then 5 else 7

def countProgram := ProgramLinking.liftProgram SubexpSunflowerProgram.CountRecords.program
  countReg countStack

def counted (records : List (List Bool)) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none,
    Function.update (Function.update d.stacks 5 []) 7 (Encoding.encodeNat records.length)⟩

def reset : Cmd 13 9 :=
  .seq (RecordPrograms.atom (.set 0 false))
    (.seq (RecordPrograms.atom (.set 1 false)) (RecordPrograms.atom (.set 2 false)))

def resetState (d : Data) : Data :=
  ⟨Function.update (Function.update (Function.update d.regs 0 false) 1 false) 2 false, d.stacks⟩

def binaryReg (i : Fin 3) : Fin 13 := Fin.castAdd 10 i
def binaryStack (i : Fin 4) : Fin 9 :=
  if i = 0 then 7 else if i = 1 then 5 else if i = 2 then 6 else 8

def binaryProgram := ProgramLinking.liftProgram FrontendProgram.initializeProgram binaryReg binaryStack
def toBinary : Cmd 13 9 := .seq reset (.call binaryProgram)

def expectedPort (i : Fin 2) : Fin 9 := if i = 0 then 3 else 4

def less (left right : Fin 9) : Cmd 13 9 :=
  .seq (copy left 5) (.seq (copy right 7) (Tuple.compare 5 7))

def numericEq (expected : Fin 2) : Cmd 13 9 :=
  .seq (less 6 (expectedPort expected))
    (.seq (RecordPrograms.atom (.copy 12 0))
      (.seq (less (expectedPort expected) 6)
        (.seq (RecordPrograms.atom (.bor 4 12 0)) (RecordPrograms.atom (.bnot 4 4)))))

def countTest (expected : Fin 2) : Cmd 13 9 :=
  .seq (.call countProgram) (.seq toBinary (.seq (numericEq expected) (clear 6)))

end Count

namespace FrameWriter

def triple {α : Type*} (a b c : α) : Fin 3 → α :=
  fun i => if i = 0 then a else if i = 1 then b else c

@[simp] theorem triple_zero {α : Type*} (a b c : α) : triple a b c 0 = a := rfl
@[simp] theorem triple_one {α : Type*} (a b c : α) : triple a b c 1 = b := rfl
@[simp] theorem triple_two {α : Type*} (a b c : α) : triple a b c 2 = c := rfl

@[simp] theorem update_triple_zero {α : Type*} (a b c d : α) :
    Function.update (triple a b c) 0 d = triple d b c := by
  funext i
  fin_cases i <;> simp [triple]

@[simp] theorem update_triple_one {α : Type*} (a b c d : α) :
    Function.update (triple a b c) 1 d = triple a d c := by
  funext i
  fin_cases i <;> simp [triple]

@[simp] theorem update_triple_two {α : Type*} (a b c d : α) :
    Function.update (triple a b c) 2 d = triple a b d := by
  funext i
  fin_cases i <;> simp [triple]

def quadruple {α : Type*} (a b c d : α) : Fin 4 → α :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

@[simp] theorem quadruple_zero {α : Type*} (a b c d : α) : quadruple a b c d 0 = a := rfl
@[simp] theorem quadruple_one {α : Type*} (a b c d : α) : quadruple a b c d 1 = b := rfl
@[simp] theorem quadruple_two {α : Type*} (a b c d : α) : quadruple a b c d 2 = c := rfl
@[simp] theorem quadruple_three {α : Type*} (a b c d : α) : quadruple a b c d 3 = d := rfl

@[simp] theorem update_quadruple_zero {α : Type*} (a b c d e : α) :
    Function.update (quadruple a b c d) 0 e = quadruple e b c d := by
  funext i; fin_cases i <;> simp [quadruple]
@[simp] theorem update_quadruple_one {α : Type*} (a b c d e : α) :
    Function.update (quadruple a b c d) 1 e = quadruple a e c d := by
  funext i; fin_cases i <;> simp [quadruple]
@[simp] theorem update_quadruple_two {α : Type*} (a b c d e : α) :
    Function.update (quadruple a b c d) 2 e = quadruple a b e d := by
  funext i; fin_cases i <;> simp [quadruple]
@[simp] theorem update_quadruple_three {α : Type*} (a b c d e : α) :
    Function.update (quadruple a b c d) 3 e = quadruple a b c e := by
  funext i; fin_cases i <;> simp [quadruple]

def cfg4 {l : ℕ} (pc : Option (Fin l)) (value present operation : Bool)
    (code depth operands scratch : List Bool) : Cfg 3 4 l :=
  ⟨pc, triple value present operation, quadruple code depth operands scratch⟩

def parserRegister : Fin 2 → Fin 3 := Fin.castAdd 1
def parserStack (i : Fin 2) : Fin 4 := if i = 0 then 0 else 3
def parserLabel : Fin 7 → Fin 17 := Fin.castAdd 10

/-- The first seven labels are the actual relocated frame parser. The remaining
labels rebuild the escaped payload from its reverse and add the list cons tag. -/
def literalService : Program 3 4 17 where
  inputStack := 0
  outputStack := 2
  entry := 0
  code := Fin.addCases (motive := fun _ : Fin (7 + 10) => Instr 3 4 17)
    (fun pc : Fin 7 => ProgramLinking.relocateInstr parserRegister parserStack parserLabel
      (some 7) (ParserProgram.frameProgram.code pc))
    (fun pc : Fin 10 => match pc.val with
      | 0 => .set 0 false 8
      | 1 => .push 2 0 9
      | 2 => .pop 3 0 1 10
      | 3 => .branch 1 11 14
      | 4 => .push 2 0 12
      | 5 => .set 0 true 13
      | 6 => .push 2 0 9
      | 7 => .set 0 true 15
      | 8 => .push 2 0 16
      | _ => .halt)

@[simp] theorem literalService_code7 : literalService.code 7 = .set 0 false 8 := rfl
@[simp] theorem literalService_code8 : literalService.code 8 = .push 2 0 9 := rfl
@[simp] theorem literalService_code9 : literalService.code 9 = .pop 3 0 1 10 := rfl
@[simp] theorem literalService_code10 : literalService.code 10 = .branch 1 11 14 := rfl
@[simp] theorem literalService_code11 : literalService.code 11 = .push 2 0 12 := rfl
@[simp] theorem literalService_code12 : literalService.code 12 = .set 0 true 13 := rfl
@[simp] theorem literalService_code13 : literalService.code 13 = .push 2 0 9 := rfl
@[simp] theorem literalService_code14 : literalService.code 14 = .set 0 true 15 := rfl
@[simp] theorem literalService_code15 : literalService.code 15 = .push 2 0 16 := rfl
@[simp] theorem literalService_code16 : literalService.code 16 = .halt := rfl

/-- Escaped data without the final false delimiter. -/
def escapeBits : List Bool → List Bool
  | [] => []
  | b :: bs => true :: b :: escapeBits bs


end FrameWriter

namespace Filter

def filterState (value present selected : Bool)
    (source work output payload : List Bool) : StructuredProgram.State 3 4 :=
  ⟨FrameWriter.triple value present selected,
    FrameWriter.quadruple source work output payload⟩

/-- Enter the proved frame writer directly at its fixed encoding entry. -/
def emitRecordProgram : Program 3 4 17 :=
  { FrameWriter.literalService with inputStack := 3, entry := 7 }

def discardRecordProgram : Program 3 4 3 := StackRoutines.clearProgram 3 0 1

def resetFilterFlags : StructuredProgram.Cmd 3 4 :=
  .seq (.atom (.set 0 false)) (.seq (.atom (.set 1 true)) (.atom (.set 2 false)))

def emitIfSelected : StructuredCalls.Cmd 3 4 :=
  .seq (.ite 2 (.call emitRecordProgram) (.call discardRecordProgram))
    (.base resetFilterFlags)

def emitIfSelectedSteps (selected : Bool) (bits : List Bool) : ℕ :=
  if selected then 5 * bits.length + 11 else 2 * bits.length + 7

def emitIfSelectedProgram := StructuredCalls.compiled emitIfSelected 3 2

@[simp] theorem unread_false (records : List (List Bool)) (suffix : List Bool) :
    RecordPrograms.unread (fun _ => false) records suffix = suffix := by
  induction records with
  | nil => rfl
  | cons bits records ih => simpa [RecordPrograms.unread] using ih

structure FilterEffect {r s : ℕ} (output : Fin s) (keep : List Bool → Bool)
    (bits : List Bool) (before after : StructuredProgram.State r s) : Prop where
  output_eq : after.stacks output =
    if keep bits then true :: (Encoding.frame bits ++ before.stacks output)
    else before.stacks output


end Filter

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriorityProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Concrete components of the sharp clause/core search from Appendix A.
The guard counts actual framed literals and executes the preserving subset tester.
The complete search and its polynomial resource bound are developed separately below. -/


namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram

open OAI.Algorithms.SubexponentialSAT.BitProgram OAI.Algorithms.SubexponentialSAT.StructuredCalls

abbrev Clause := List (List Bool)
abbrev Formula := List Clause

/-- Raw-list specification of the selected family; all runtime tests are bit programs below. -/
def selectedRaw {α : Type*} [DecidableEq α] (F : List (List α)) (c : ℕ)
    (H : List α) : List (List α) :=
  F.filter fun C => decide (C.length = c) && ExecCNF.subset H C

/-- All masks have fixed length `k`; the finite control table depends only on `k`. -/
def masks : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (masks k).map (false :: ·) ++ (masks k).map (true :: ·)

@[simp] theorem mem_masks (mask : List Bool) (k : ℕ) : mask ∈ masks k ↔ mask.length = k := by
  induction k generalizing mask with
  | zero => simp [masks]
  | succ k ih =>
    cases mask with
    | nil => simp [masks]
    | cons b mask => cases b <;> simp [masks, ih]

@[simp] theorem masks_length (k : ℕ) : (masks k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [masks, ih, pow_succ, Nat.mul_comm, two_mul]

def masked {α : Type*} : List Bool → List α → List α
  | _, [] => []
  | mask, x :: xs => if mask.headD false then x :: masked mask.tail xs else masked mask.tail xs

def rawCandidates {α : Type*} (k : ℕ) (F : List (List α)) : List (ℕ × List α) :=
  F.flatMap fun C => (masks k).map fun mask => (C.length, masked mask C)

/-- A scan certificate records only tested candidates and preceding failed tests. -/
structure RawPriority {α : Type*} [DecidableEq α] (k : ℕ) (F : List (List α))
    (M c : ℕ) (H : List α) : Prop where
  candidate : (c, H) ∈ rawCandidates k F
  core_nonempty : 0 < H.length
  core_proper : H.length < c
  threshold : M ^ (c - H.length) ≤ (selectedRaw F c H).length
  minimum : ∀ d core, (d, core) ∈ rawCandidates k F → 0 < core.length → core.length < d →
    d < c → (selectedRaw F d core).length < M ^ (d - core.length)
  maximum : ∀ core, (c, core) ∈ rawCandidates k F → H.length < core.length → core.length < c →
    (selectedRaw F c core).length < M ^ (c - core.length)

namespace Guard

abbrev Data := State 13 11

def widthStack : Fin 9 → Fin 11 := ![0, 1, 2, 10, 4, 5, 6, 7, 3]
def subsetReg : Fin 12 → Fin 13 := Fin.castAdd 1
def subsetStack : Fin 10 → Fin 11 := Fin.castAdd 1

/-- Only input-sized words are copied: the clause, its width, and the core. -/
def copyClause : Cmd 13 11 := .call (StackRoutines.copyProgram 9 5 0 0 1)

def copied (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks 5 (d.stacks 9)⟩

def width : Cmd 13 11 :=
  liftCommand (SparsePriorityPrimitives.Count.countTest 0) 5 5 id widthStack

def subset : Cmd 13 11 :=
  liftCommand (ExecClauseRelationsProgram.compare 0 1) 8 9 subsetReg subsetStack

/-- The core is on stack 8, clause on 9, and exact binary width on 10.
All eight work stacks are empty at both boundaries; register 12 receives the result. -/
def command : Cmd 13 11 :=
  .seq copyClause (.seq width (.seq (.base (.atom (.copy 12 4)))
    (.seq subset (.base (.atom (.band 12 12 9))))))

end Guard

namespace Filter

abbrev Regs := Fin 16 → Bool
abbrev Data := State 16 14

def clauseCode (C : Clause) : List Bool := Encoding.encodeList id C

def formulaCode (F : Formula) : List Bool := Encoding.encodeList clauseCode F

def result (F : Formula) (H : Clause) (width : List Bool) : Formula :=
  F.filter fun C => decide (C.length = BinaryArithmetic.toNat width) && ExecCNF.subset H C

def state (regs : Regs) (core width source output payload clause : List Bool) : Data :=
  ⟨regs, ![[], [], [], [], [], [], [], [], core, clause, width, source, output, payload]⟩

def guardReg : Fin 13 → Fin 16 := Fin.castAdd 3

def guardStack : Fin 11 → Fin 14 := Fin.castAdd 3

def guard : Cmd 16 14 := liftCommand Guard.command 9 9 guardReg guardStack

def transfer (source target : Fin 14) : Cmd 16 14 :=
  .call (StackRoutines.transferProgram source target 0 1)

def flags (regs : Regs) (v p f : Bool) : Regs :=
  Function.update (Function.update (Function.update regs 13 v) 14 p) 15 f

@[simp] theorem flags_self (regs : Regs) : flags regs (regs 13) (regs 14) (regs 15) = regs := by
  funext i
  by_cases h13 : i = 13 <;> by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;>
    simp_all [flags]

def emitReg : Fin 3 → Fin 16 := ![13, 14, 15]

def emitStack : Fin 4 → Fin 14 := ![11, 9, 12, 13]

def emit : Cmd 16 14 := .call
  (ProgramLinking.liftProgram SparsePriorityPrimitives.Filter.emitIfSelectedProgram emitReg emitStack)

def callback : Cmd 16 14 := .seq (transfer 13 9) (.seq guard
  (.seq (.base (.atom (.copy 15 12))) (.seq (transfer 9 13) emit)))

def cost (H : Clause) (width bits : List Bool) : ℕ :=
  500 * ((clauseCode H).length + bits.length + width.length + 1) ^ 2

def ports : RecordPrograms.Ports 16 14 where
  tag := 13
  present := 14
  found := 15
  source := 11
  payload := 13
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

structure Ready (H : Clause) (width : List Bool) (d : Data) : Prop where
  shape : ∃ regs source output payload,
    d = state regs (clauseCode H) width source output payload []

def decodeClause (bits : List Bool) : Option Clause := do
  let (fields, rest) ← ProgramEncoding.readRecords bits
  if rest.isEmpty then some fields else none

@[simp] theorem decodeClause_clauseCode (C : Clause) : decodeClause (clauseCode C) = some C := by
  change (do
    let (fields, rest) ← ProgramEncoding.readRecords (ProgramEncoding.encodeRecords C)
    if rest.isEmpty then some fields else none) = some C
  simp

def keep (H : Clause) (width bits : List Bool) : Bool :=
  match decodeClause bits with
  | some C => decide (C.length = BinaryArithmetic.toNat width) && ExecCNF.subset H C
  | none => false

@[simp] theorem keep_clauseCode (H C : Clause) (width : List Bool) :
    keep H width (clauseCode C) =
      (decide (C.length = BinaryArithmetic.toNat width) && ExecCNF.subset H C) := by
  simp [keep]

def records (F : Formula) : List (List Bool) := F.map clauseCode

def scan : Cmd 16 14 := RecordPrograms.iterate ports callback


def startOutput : Cmd 16 14 :=
  .seq (.base (.atom (.set 0 false))) (.base (.atom (.push 12 0)))

def command : Cmd 16 14 := .seq startOutput scan


end Filter

namespace CountThreshold

abbrev Data := SparsePriorityPrimitives.Tuple.Data

def command : Cmd 13 9 :=
  .seq (.call SparsePriorityPrimitives.Count.countProgram)
    (.seq SparsePriorityPrimitives.Count.toBinary
      (.seq (SparsePriorityPrimitives.Count.less 6 4)
        (.seq (.base (.atom (.bnot 4 0))) (SparsePriorityPrimitives.Tuple.clear 6))))

end CountThreshold

namespace ThresholdPower

/-- The exponent depends only on the fixed width/core-size pass, before input quantification. -/
def command (exponent : ℕ) : Cmd 8 9 :=
  .seq (ArithmeticExpressionSupport.pushWord 1 exponent.bits)
    (.seq (.call PowerPrograms.program) (ArithmeticExpressionSupport.clearCmd 1))

end ThresholdPower

namespace Mask

abbrev Regs := Fin 8 → Bool
abbrev Data := State 8 4

def state (regs : Regs) (source mask output : List Bool) : Data :=
  ⟨regs, ![source, mask, [], output]⟩

def regPort : Fin 4 → Fin 8 := Fin.castAdd 4

def applyMask : Cmd 8 4 := liftCommand (.call CoreMaskProgram.program) 0 3 regPort id

def command (mask : List Bool) : Cmd 8 4 :=
  .seq (ArithmeticExpressionSupport.pushWord 1 mask)
    (.seq applyMask (ArithmeticExpressionSupport.clearCmd 1))

end Mask

namespace Selector

abbrev Code := Cmd 24 24

/-- The primitive word operations use one fixed empty copy buffer. -/
def copy (source target : Fin 24) : Code :=
  .call (StackRoutines.copyProgram source target 8 0 1)

def transfer (source target : Fin 24) : Code :=
  .call (StackRoutines.transferProgram source target 0 1)

def move (source target : Fin 24) : Code := .seq (transfer source 8) (transfer 8 target)

def clear (port : Fin 24) : Code := .call (StackRoutines.clearProgram port 0 1)

def atom (op : StructuredProgram.Atom 24 24) : Code := .base (.atom op)

def load (port : Fin 24) (word : List Bool) : Code :=
  liftCommand (ArithmeticExpressionSupport.pushWord port word) port port (Fin.castAdd 16) id

def maskStack : Fin 4 → Fin 24 := ![10, 11, 8, 9]

def maskCall (mask : List Bool) : Code :=
  liftCommand (Mask.command mask) 0 3 (Fin.castAdd 16) maskStack

def filterStack : Fin 14 → Fin 24 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 16, 10, 12, 11]

def filterCall : Code := liftCommand Filter.command 11 12 (Fin.castAdd 8) filterStack

def sizeStack : Fin 9 → Fin 24 := ![0, 1, 2, 20, 17, 5, 6, 7, 8]

def sizeCall : Code :=
  liftCommand (SparsePriorityPrimitives.Count.countTest 0) 5 5 (Fin.castAdd 11) sizeStack

def thresholdStack : Fin 9 → Fin 24 := ![0, 1, 2, 3, 17, 5, 6, 7, 8]

def thresholdCall : Code :=
  liftCommand CountThreshold.command 5 5 (Fin.castAdd 11) thresholdStack

def powerStack : Fin 9 → Fin 24 := ![19, 10, 17, 0, 1, 2, 3, 4, 5]

def powerCall (exponent : ℕ) : Code :=
  liftCommand (ThresholdPower.command exponent) 0 2 (Fin.castAdd 16) powerStack

/-- A failed candidate leaves both output ports empty; a successful one retains
its core and selected family. The surrounding parser owns ports 14 and 15. -/
def prepareCandidate (mask : List Bool) : Code :=
  .seq (transfer 15 10) (.seq (maskCall mask) (.seq (copy 9 5) sizeCall))

def prepareCandidateBound (C : Clause) (mask size : List Bool) : ℕ :=
  3 * (Filter.clauseCode C).length + 3 +
    (CoreMaskProgram.runtimeBound C + 4 * mask.length + 5) +
    (7 * (Filter.clauseCode (masked mask C)).length + 5) +
    (200 * ((Filter.clauseCode (masked mask C)).length + size.length + 1) ^ 2 + 1)

def checkCandidate : Code :=
  .seq (copy 18 10) (.seq filterCall (.seq (copy 12 5) thresholdCall))

def selectedFamily (F : Formula) (H : Clause) (width : List Bool) : Formula :=
  (Filter.result F H width).reverse

def checkCandidateBound (F : Formula) (H : Clause) (width threshold : List Bool) : ℕ :=
  7 * (Filter.formulaCode F).length + 5 +
    (600 * ((Filter.clauseCode H).length + (Filter.formulaCode F).length + width.length + 1) ^ 3 + 3) +
    (7 * (Filter.formulaCode (selectedFamily F H width)).length + 5) +
    (300 * ((Filter.formulaCode (selectedFamily F H width)).length + threshold.length + 1) ^ 2 + 1)

def retainCandidate : Code :=
  .seq (atom (.copy 23 4)) (.ite 23 (.base .skip) (.seq (clear 9) (clear 12)))

def resetCandidateFlags : Code := .seq (atom (.set 21 false)) (atom (.set 22 true))

def testedCandidate (mask : List Bool) : Code :=
  .seq (prepareCandidate mask)
    (.seq (.ite 4 (.seq checkCandidate retainCandidate)
      (.seq (clear 9) (atom (.set 23 false)))) resetCandidateFlags)

def accepted (F : Formula) (C : Clause) (mask width size threshold : List Bool) : Bool :=
  decide ((masked mask C).length = BinaryArithmetic.toNat size) &&
    decide (BinaryArithmetic.toNat threshold ≤ (Filter.result F (masked mask C) width).length)

def candidateBound (F : Formula) (C : Clause) (mask width size threshold : List Bool) : ℕ :=
  prepareCandidateBound C mask size + checkCandidateBound F (masked mask C) width threshold +
    4 * (Filter.clauseCode (masked mask C)).length +
    2 * (Filter.formulaCode (selectedFamily F (masked mask C) width)).length + 20


def candidate (mask : List Bool) : Code := testedCandidate mask

def ports : RecordPrograms.Ports 24 24 where
  tag := 21
  present := 22
  found := 23
  source := 14
  payload := 15
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

/-- All three parameters are encoded in finite control before the input is supplied. -/
def widthFamily (F : Formula) (width : List Bool) : Formula :=
  (Filter.result F [] width).reverse

def familyInit (width : List Bool) : Code :=
  .seq (load 9 [false]) (.seq (load 16 width) (.seq (copy 13 10)
    (.seq filterCall (.seq (clear 9) (move 12 18)))))

def familyInitBound (F : Formula) (width : List Bool) : ℕ :=
  3 + (2 * width.length + 1) + (7 * (Filter.formulaCode F).length + 5) +
    (600 * ((Filter.formulaCode F).length + width.length + 2) ^ 3 + 3) +
    5 + (6 * (Filter.formulaCode (widthFamily F width)).length + 6)

def parameterInit (exponent : ℕ) (size : List Bool) : Code :=
  .seq (load 20 size) (.seq (powerCall exponent) (copy 18 14))

def parameterInitBound (exponent : ℕ) (size base family : List Bool) : ℕ :=
  (2 * size.length + 1) +
    (PowerPrograms.runtimeBound base exponent.bits + 4 * exponent.bits.length + 4) +
    (7 * family.length + 5)

def clearMany : List (Fin 24) → Code
  | [] => .base .skip
  | port :: rest => .seq (clear port) (clearMany rest)

def eraseWords (ports : List (Fin 24)) (store : Fin 24 → List Bool) : Fin 24 → List Bool :=
  fun i => if i ∈ ports then [] else store i

def cleanup : Code := clearMany [14, 18, 16, 20, 17]


def phase (width coreSize : ℕ) (mask : List Bool) : Code :=
  .seq (familyInit width.bits)
    (.seq (parameterInit (width - coreSize) coreSize.bits)
      (.seq (RecordPrograms.iterate ports (candidate mask)) cleanup))

def passes (k : ℕ) : List (ℕ × ℕ × List Bool) :=
  (List.range (k - 1)).flatMap fun i =>
    (List.range (i + 1)).flatMap fun j =>
      (masks k).map fun mask => (i + 2, i + 1 - j, mask)


def chain (commands : List Code) : Code :=
  SparseCountProgram.Controller.firstHit 23 commands

/-- One finite ordinary Boolean-stack program for each fixed width bound.
The outstanding proof obligations concern this concrete code, not an oracle callback. -/
def command (k : ℕ) : Code :=
  .seq (atom (.set 23 false))
    (chain ((passes k).map fun p => phase p.1 p.2.1 p.2.2))

def program (k : ℕ) := compiled (command k) 13 12

abbrev Data := State 24 24

@[simp] theorem update_high_apply_low (store : Fin 24 → List Bool) (port : Fin 24)
    (word : List Bool) (i : Fin 9) (hport : 9 ≤ port.val) :
    Function.update store port word (Fin.castAdd 15 i) = store (Fin.castAdd 15 i) := by
  have hne : Fin.castAdd 15 i ≠ port := by
    intro h
    have hh := congrArg Fin.val h
    change i.val = port.val at hh
    have := i.isLt
    omega
  simp [hne]

structure ScanReady (F : Formula) (width size threshold : List Bool) (d : Data) : Prop where
  width_word : d.stacks 16 = width
  size_word : d.stacks 20 = size
  threshold_word : d.stacks 17 = threshold
  family_word : d.stacks 18 = Filter.formulaCode F
  scratch : ∀ i : Fin 13, d.stacks (Fin.castAdd 11 i) = []

def scanTest (F : Formula) (mask width size threshold bits : List Bool) : Bool :=
  match Filter.decodeClause bits with
  | some C => accepted F C mask width size threshold
  | none => false

def scanCost (F : Formula) (mask width size threshold bits : List Bool) : ℕ :=
  match Filter.decodeClause bits with
  | some C => candidateBound F C mask width size threshold
  | none => 0

structure ScanEffect (F : Formula) (mask width size threshold bits : List Bool)
    (before after : Data) : Prop where
  shape : ∃ C ∈ F, bits = Filter.clauseCode C ∧
    after.stacks = Function.update (Function.update before.stacks 9
      (if accepted F C mask width size threshold then Filter.clauseCode (masked mask C) else [])) 12
      (if accepted F C mask width size threshold then
        Filter.formulaCode (selectedFamily F (masked mask C) width) else [])

def scanVolume (F : Formula) (mask width size threshold : List Bool) : ℕ :=
  2 * (Filter.formulaCode F).length + mask.length + width.length + size.length + threshold.length + 1

structure Boundary (F : Formula) (base : List Bool) (d : Data) : Prop where
  formula_word : d.stacks 13 = Filter.formulaCode F
  parameter_word : d.stacks 19 = base
  scratch : ∀ i : Fin 24, i ≠ 13 → i ≠ 19 → d.stacks i = []

def phaseVolume (F : Formula) (base : List Bool) (c h : ℕ) (mask : List Bool) : ℕ :=
  2 * (Filter.formulaCode (widthFamily F c.bits)).length + mask.length + c.bits.length +
    h.bits.length + (1 + (c - h) * base.length) + 1

def phaseBound (F : Formula) (base : List Bool) (c h : ℕ) (mask : List Bool) : ℕ :=
  familyInitBound F c.bits +
    parameterInitBound (c - h) h.bits base (Filter.formulaCode (widthFamily F c.bits)) +
    3000 * phaseVolume F base c h mask ^ 4 + 5 * (2 * phaseVolume F base c h mask + 3)

def passCandidate (F : Formula) (M : ℕ) (p : ℕ × ℕ × List Bool) (C : Clause) : Bool :=
  decide ((masked p.2.2 C).length = p.2.1) &&
    decide (M ^ (p.1 - p.2.1) ≤ (selectedRaw F p.1 (masked p.2.2 C)).length)

def passFound (F : Formula) (M : ℕ) (p : ℕ × ℕ × List Bool) : Bool :=
  (widthFamily F p.1.bits).any (passCandidate F M p)

inductive SearchHit (F : Formula) (M : ℕ) (ps : List (ℕ × ℕ × List Bool)) (e : Data) : Prop
  | intro (before : List (ℕ × ℕ × List Bool)) (chosen : ℕ × ℕ × List Bool)
      (after : List (ℕ × ℕ × List Bool)) (clause : Clause)
      (split : ps = before ++ chosen :: after)
      (failed : ∀ p ∈ before, passFound F M p = false)
      (clause_mem : clause ∈ widthFamily F chosen.1.bits)
      (accepted : passCandidate F M chosen clause = true)
      (core_word : e.stacks 9 = Filter.clauseCode (masked chosen.2.2 clause))
      (family_word : e.stacks 12 = Filter.formulaCode (selectedRaw F chosen.1 (masked chosen.2.2 clause))) :
      SearchHit F M ps e

def chainBudget (F : Formula) (base : List Bool) (ps : List (ℕ × ℕ × List Bool)) : ℕ :=
  (ps.map fun p => phaseBound F base p.1 p.2.1 p.2.2).sum + 2 * ps.length

def inputVolume (F : Formula) (base : List Bool) : ℕ :=
  (Filter.formulaCode F).length + base.length + 1

def powerCoefficient (exponent : ℕ) : ℕ :=
  100 * (exponent + 1) ^ 2 + 20 * (exponent + 1) * (exponent.bits.length + 1) + 6

def phaseScale (c h : ℕ) (mask : List Bool) : ℕ :=
  2 + mask.length + c.bits.length + h.bits.length + (c - h) + 2

def phaseCoefficient (c h : ℕ) (mask : List Bool) : ℕ :=
  1000 * (c.bits.length + 2) ^ 3 + (powerCoefficient (c - h) + 2 * h.bits.length + 14) +
    3000 * phaseScale c h mask ^ 4 + (10 * phaseScale c h mask + 15)

def selectorCoefficient (k : ℕ) : ℕ :=
  1 + ((passes k).map fun p => phaseCoefficient p.1 p.2.1 p.2.2).sum + 2 * (passes k).length

end Selector

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_NegatedCoreProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Concrete negated singleton generation for the disjoint B child.
The fixed routine consumes a unary literal-record list on stack 0 and prepends
its negated singleton clauses to the encoded formula on stack 2. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram

open BitProgram StructuredCalls

abbrev Data := State 10 8
abbrev ports := ExecLiteralDedupProgram.ports
abbrev clauseCode := SubexpTautologyProgram.encodedClause

def formulaCode (F : List (List ℕ)) : List Bool :=
  Encoding.encodeList clauseCode F

def units (H : List ℕ) : List (List ℕ) :=
  H.reverse.map fun c => [SubexpFrontend.negateCode c]

def copyQueryProgram : Program 10 8 8 := StackRoutines.copyProgram 1 7 6 0 1
def copyQuery : Cmd 10 8 := .call copyQueryProgram
def copied (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 1 7 d.stacks⟩

def seed : Cmd 10 8 := .seq (RecordPrograms.atom (.set 0 false))
  (RecordPrograms.atom (.push 3 0))

def seeded (d : Data) : Data :=
  ⟨Function.update d.regs 0 false, Function.update d.stacks 3 (false :: d.stacks 3)⟩

def innerStack (i : Fin 4) : Fin 8 :=
  if i = 0 then 0 else if i = 1 then 6 else if i = 2 then 3 else 1

def innerProgram := ProgramLinking.liftProgram SubexpNormalizeProgram.emitRecordProgram
  ExecLiteralDedupProgram.emitReg innerStack
def innerEmit : Cmd 10 8 := .call innerProgram

def innerResult (bits : List Bool) (d : Data) : Data :=
  ⟨Function.update (Function.update d.regs 7 true) 8 false,
    Function.update (Function.update d.stacks 1 []) 3
      (true :: (Encoding.frame bits ++ d.stacks 3))⟩

def transferClauseProgram : Program 10 8 4 := StackRoutines.transferProgram 3 1 0 1
def transferClause : Cmd 10 8 := .call transferClauseProgram
def transferred (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks 3 1 d.stacks⟩

def select : Cmd 10 8 := RecordPrograms.atom (.set 9 true)
def selected (d : Data) : Data := ⟨Function.update d.regs 9 true, d.stacks⟩

def callback : Cmd 10 8 := .seq copyQuery (.seq (ExecCNFSubset.clear 1)
  (.seq SubexpTautologyProgram.negateQuery (.seq (ExecCNFSubset.clear 7)
    (.seq seed (.seq innerEmit (.seq transferClause (.seq select
      ExecLiteralDedupProgram.emitCall)))))))

def unitCode (bits : List Bool) : List Bool :=
  match Encoding.readNat bits with
  | none => []
  | some (c, _) => clauseCode [SubexpFrontend.negateCode c]

@[simp] theorem unitCode_encodeNat (c : ℕ) :
    unitCode (Encoding.encodeNat c) = clauseCode [SubexpFrontend.negateCode c] := by
  simp [unitCode]

def command : Cmd 10 8 := RecordPrograms.iterate ports callback
def program := compiled command 0 2

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointSparsifyProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! List-level outputs for the concrete disjoint splitter.
The declared variable universe is retained by the surrounding controller.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranchProgram

open OAI.Algorithms.SubexponentialSAT.SAT

/-- The iterator prepends each generated unit, so the core order is reversed. -/
def negatedUnits {α : Type*} (negate : α → α) (H : List α) : List (List α) :=
  H.reverse.map fun l => [negate l]

/-- Units are inserted before the petal routine's actual absorption pass. -/
def resultB {α : Type*} [DecidableEq α] (negate : α → α)
    (F selected : List (List α)) (H : List α) : List (List α) :=
  ExecPetalChildProgram.result (negatedUnits negate H ++ F) selected H

open BitProgram StructuredCalls

/-- The unit builder has eight scratch ports, disjoint from the retained core
and selected family. Its accumulator is the parent formula port. -/
def unitRegister (i : Fin 10) : Fin 15 := Fin.castAdd 5 i

def unitStack : Fin 8 → Fin 16 := ![0, 1, 13, 2, 3, 4, 5, 6]

def copyCore : Cmd 15 16 := .call (StackRoutines.copyProgram 9 0 10 0 1)

def prepareB : Cmd 15 16 := .seq copyCore
  (.call (ProgramLinking.liftProgram NegatedCoreProgram.program unitRegister unitStack))

def commandB : Cmd 15 16 := .seq prepareB ExecPetalChildProgram.command

def programB := compiled commandB 13 13

open ExecBranchControllerSupport

def inputFront (pending header : List Bool) (F S : List (List ℕ)) (H : List ℕ) : Front :=
  ![pending, header, [], [], ExecCoreChildProgram.formulaCode F,
    ExecCoreChildProgram.clauseCode H, ExecCoreChildProgram.formulaCode S]

def outputFront (pending header childA childB : List Bool) : Front :=
  ![pending, header, ExecWorklistProgram.record childA,
    ExecWorklistProgram.record childB, [], [], []]

def inputState (regs : Regs) (pending header : List Bool)
    (F S : List (List ℕ)) (H : List ℕ) : Data :=
  idle regs (inputFront pending header F S H)

def outputState (pending header : List Bool) (F S : List (List ℕ)) (H : List ℕ) : Data :=
  idle (fun _ => false) (outputFront pending header
    (ExecCoreChildProgram.formulaCode (ExecCoreChildProgram.result F S H))
    (ExecCoreChildProgram.formulaCode (resultB SubexpFrontend.negateCode F S H)))

def command : Cmd 15 23 :=
  .seq (buildChild ExecCoreChildProgram.program 0)
    (.seq (buildChild programB 1) (.seq cleanInputs RegisterResetProgram.all))

def program := compiled command 4 2

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranchProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseDFSProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Fixed finite control for the outer disjoint counting traversal.

The leaf command is an explicit piece of finite code chosen with `k`. Its
layout, reconstruction, input loading and output export are still
separate obligations until the concrete leaf implementation is substituted.
There is no oracle instruction or endpoint theorem in this module.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSProgram

open BitProgram StructuredCalls SubexpPostfixControl

abbrev Data := State 80 1220
abbrev Code := Cmd 80 1220

def registers (r : ℕ) (hr : r ≤ 80) : Fin r ↪ Fin 80 := Fin.castLEEmb hr

def selectorStack : Fin 24 ↪ Fin 1220 :=
  (Fin.castLEEmb (by decide : 24 ≤ 31)).trans SparseDFSBoundarySpace.rootEmbedding

def pairStack : Fin 5 ↪ Fin 1220 :=
  SparseDFSBoundarySpace.pairStack.trans SparseDFSBoundarySpace.rootEmbedding

/-- The splitter keeps the threshold outside its entire local footprint. -/
def splitterView : Fin 23 ↪ Fin 31 where
  toFun := ![24, 25, 26, 27, 13, 9, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 16, 17, 18]
  inj' := by decide

def splitterStack : Fin 23 ↪ Fin 1220 :=
  splitterView.trans SparseDFSBoundarySpace.rootEmbedding

def selectCurrent (k : ℕ) : Code :=
  .call (ProgramLinking.liftProgram (SparsePriorityProgram.Selector.program k)
    (registers 24 (by decide)) selectorStack)

def splitCurrent : Code :=
  .call (ProgramLinking.liftProgram DisjointBranchProgram.program
    (registers 15 (by decide)) splitterStack)

def pushChildren : Code :=
  .call (ProgramLinking.liftProgram SparseFrontierProgram.pushPairProgram
    (registers 4 (by decide)) pairStack)

def branch : Code := .seq splitCurrent pushChildren


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_EncodingBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Canonical count words and the conversion from encoded length to declared input size. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

@[simp] theorem countWord_zero : countWord 0 = [false] := rfl

@[simp] theorem count_empty (n : ℕ) : SAT.count (∅ : SAT.CNF (Fin n)) = 2 ^ n := by
  simp [SAT.count, SAT.satisfyingAssignments, SAT.Assignment]

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_CountDFS
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Typed refinement of the concrete streaming frontier.

Depths and derivation trees below are proof indices. The physical pending tape
contains only formula bodies, and every formula keeps the same declared `Fin n`.
The selector and leaf execution contracts must still be supplied by their actual
finite programs; this module does not postulate a final counting service.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSRefinement

open SAT SparsePriorityProgram BitProgram StructuredCalls

variable {n : ℕ}

@[simp] theorem binaryNat_eq_countWord (a : ℕ) :
    binaryNat a = OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.countWord a := rfl

structure Node (n : ℕ) where
  formula : RawCNF n
  depth : ℕ

structure Frontier (n : ℕ) where
  pending : List (Node n)
  total : ℕ

def Node.model (node : Node n) : SparseCountProgram.Entry n :=
  ⟨ExecCNF.formulaSet node.formula, node.depth⟩

def Frontier.model (s : Frontier n) : SparseCountProgram.State n :=
  ⟨s.pending.map Node.model, s.total⟩

def pendingBytes (pending : List (Node n)) : List Bool :=
  Encoding.encodeList (fun node => SparseCountProgram.encodeBody node.formula) pending

@[simp] theorem pendingBytes_nil : pendingBytes ([] : List (Node n)) = [false] := rfl

@[simp] theorem pendingBytes_cons (node : Node n) (rest : List (Node n)) :
    pendingBytes (node :: rest) =
      ExecWorklistProgram.record (SparseCountProgram.encodeBody node.formula) ++
        pendingBytes rest := by
  simp [pendingBytes, Encoding.encodeList, ExecWorklistProgram.record]

/-- Normalized syntax invariants are retained even though encountered clause
order differs from the canonical finite-set encoding. -/
structure Valid (k : ℕ) (F : RawCNF n) : Prop where
  literal_nodup : ∀ C ∈ F, C.Nodup
  clause_nodup : (F.map ExecCNF.clauseSet).Nodup
  width : ∀ C ∈ F, C.length ≤ k
  antichain : SunflowerBranch.Antichain (ExecCNF.formulaSet F)
  not_tautological : ∀ C ∈ ExecCNF.formulaSet F, ¬ SAT.Clause.IsTautology C

def childA (F : RawCNF n) (c : ℕ) (H : List (Literal (Fin n))) : RawCNF n :=
  ExecCoreChildProgram.result F (selectedRaw F c H) H

def childB (F : RawCNF n) (c : ℕ) (H : List (Literal (Fin n))) : RawCNF n :=
  DisjointBranchProgram.resultB Literal.negate F (selectedRaw F c H) H

/-- Every raw step names the actual disjoint list outputs. Leaf exact counts
here specify the semantic transition, and do not compute a runtime callback. -/
inductive Transition (k M : ℕ) : Frontier n → Frontier n → Prop
  | leaf (node : Node n) (rest : List (Node n)) (total : ℕ) :
      SparsePriority.select (ExecCNF.formulaSet node.formula) M = none →
      Transition k M ⟨node :: rest, total⟩ ⟨rest, total + rawCount node.formula⟩
  | branch (node : Node n) (rest : List (Node n)) (total c : ℕ)
      (H : List (Literal (Fin n))) : Valid k node.formula →
      RawPriority k node.formula M c H →
      Transition k M ⟨node :: rest, total⟩
        ⟨⟨childA node.formula c H, node.depth + 1⟩ ::
          ⟨childB node.formula c H, node.depth + 1⟩ :: rest, total⟩

inductive Transitions (k M : ℕ) : ℕ → Frontier n → Frontier n → Prop
  | refl (s : Frontier n) : Transitions k M 0 s s
  | cons {s t u : Frontier n} {visits : ℕ} : Transition k M s t →
      Transitions k M visits t u → Transitions k M (visits + 1) s u

/-- This proof-only tree follows the actual encountered-order children. -/
inductive Derivation (k M : ℕ) : RawCNF n → BranchTree.Tree → Prop
  | leaf {F} : SparsePriority.select (ExecCNF.formulaSet F) M = none → Derivation k M F .leaf
  | branch {F c H A B} : Valid k F → RawPriority k F M c H →
      Derivation k M (childA F c H) A → Derivation k M (childB F c H) B →
      Derivation k M F (.branch A B)

open SparseDFSProgram

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSRefinement
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_BinaryClogProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual floor and ceiling logarithm bit programs, without packing or schedule imports. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryClogProgram.Floor

open OAI.Algorithms.SubexponentialSAT.BitProgram
open OAI.Algorithms.SubexponentialSAT.CounterPrograms

/-- Consume leading zeroes and the first one of a most-significant-first word. -/
def trimTail : List Bool → List Bool
  | [] => []
  | false :: xs => trimTail xs
  | true :: xs => xs

def atoms {r s : ℕ} : List (StructuredProgram.Atom r s) → StructuredProgram.Cmd r s
  | [] => .skip
  | op :: ops => .seq (.atom op) (atoms ops)

def runAtoms {r s : ℕ} : List (StructuredProgram.Atom r s) →
    StructuredProgram.State r s → StructuredProgram.State r s
  | [], d => d
  | op :: ops, d => runAtoms ops (op.eval d)

/-- Four low bits are discarded; the two read registers are then cleared. -/
def trimProgram : Program 3 3 6 where
  inputStack := 1
  outputStack := 1
  entry := 0
  code q := match q.val with
    | 0 => .pop 1 0 1 1
    | 1 => .branch 1 2 3
    | 2 => .branch 0 3 0
    | 3 => .set 0 false 4
    | 4 => .set 1 false 5
    | _ => .halt

def trimCfg (pc : Option (Fin 6)) (b present : Bool) (xs : List Bool) : Cfg 3 3 6 :=
  ⟨pc, counterRegs b present false, lengthStacks [] xs []⟩

@[simp] theorem update_lengthStacks_one (a b c d : List Bool) :
    Function.update (lengthStacks a b c) 1 d = lengthStacks a d c := by
  funext i
  fin_cases i <;> simp [lengthStacks]

def trimCost : List Bool → ℕ
  | [] => 5
  | false :: xs => trimCost xs + 3
  | true :: _ => 6

/-! ## Concrete input reversal -/

def reverseTransfer : Program 3 3 4 := StackRoutines.transferProgram 0 1 0 1

def prepareLogProgram : Program 3 3 10 := ProgramLinking.link reverseTransfer trimProgram

/-! ## Reindex and call the checked binary word-length counter -/

def swapStacks : Equiv.Perm (Fin 3) := Equiv.swap 0 1

def swappedLengthProgram : Program 3 3 14 :=
  ProgramLinking.liftProgram lengthProgram id swapStacks

def logProgram : Program 3 3 24 := ProgramLinking.link prepareLogProgram swappedLengthProgram

def logBound (L : ℕ) : ℕ := L * (8 * L + 16) + 12

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryClogProgram.Floor

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryClogProgram.Setup

open BitProgram StructuredCalls
open CounterPrograms (value ripple)

abbrev Data := StructuredProgram.State 3 3
abbrev io (xs : List Bool) : Data := StructuredProgram.ioState 0 xs

def incrementPorts : Fin 2 → Fin 3 := ![0, 1]

def increment : Cmd 3 3 :=
  .call (ProgramLinking.liftProgram (CounterPrograms.rippleProgram true) id incrementPorts)

def logarithm : Cmd 3 3 := .call Floor.logProgram

/-- The floor binary logarithm plus one, with zero mapped to one. -/
def logSucc : Cmd 3 3 := .seq logarithm increment


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryClogProgram.Setup

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryClogProgram

open BitProgram StructuredCalls
open CounterPrograms (value ripple)

abbrev Data := StructuredProgram.State 3 3
abbrev io := Setup.io

def decrement : Cmd 3 3 :=
  .call (ProgramLinking.liftProgram (CounterPrograms.rippleProgram false)
    id Setup.incrementPorts)

def zeroPorts : CounterForPrograms.Ports 3 3 where
  register := Function.Embedding.refl _
  counter := 0
  scratch := 1
  counter_ne_scratch := by decide

def reset : Cmd 3 3 := .base (Floor.atoms
  [.set 0 false, .set 1 false, .set 2 false])

def command : Cmd 3 3 := .seq decrement
  (.seq (CounterForPrograms.zeroCmd zeroPorts)
    (.ite 2 reset (.seq reset Setup.logSucc)))

def program := compiled command 0 0


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryClogProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_DFSCompletedTree
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A completed concrete transition history determines a proof-only branch
forest backwards. This transfers the sharp tree-node bound to the actual
number of visits, without storing a tree or list of visits on the machine.
-/
namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DFSCompletedTree

open SparseDFSRefinement
variable {n : ℕ}

inductive Forest (k M : ℕ) : List (Node n) → List BranchTree.Tree → Prop
  | nil : Forest k M [] []
  | cons {node nodes tree trees} : Derivation k M node.formula tree →
      Forest k M nodes trees → Forest k M (node :: nodes) (tree :: trees)

def nodes (trees : List BranchTree.Tree) : ℕ := (trees.map BranchTree.Tree.nodeCount).sum

/-- A terminating proof measure, never a retained binary machine counter. -/
def potential (s : Frontier n) : ℕ := SparseCountProgram.potential s.model

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DFSCompletedTree
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_ParameterBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Fixed Boolean-stack arithmetic in a 19-word data bank and 13 scratch stacks. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram

open BitProgram StructuredCalls BinaryArithmetic

abbrev Regs := Fin 8 → Bool
abbrev Words := Fin 19 → List Bool
abbrev Data := StructuredProgram.State 8 32

def port (i : Fin 19) : Fin 32 := i.castAdd 13

def state (r : Regs) (w : Words) : Data :=
  ⟨r, fun i => if h : i.val < 19 then w ⟨i.val, h⟩ else []⟩

@[simp] theorem state_regs (r : Regs) (w : Words) : (state r w).regs = r := rfl

@[simp] theorem state_port (r : Regs) (w : Words) (i : Fin 19) :
    (state r w).stacks (port i) = w i := by simp [state, port]

def work (m : ℕ) (hm : m ≤ 13) : Fin m ↪ Fin 32 where
  toFun i := ⟨19 + i.val, by omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp at this
    omega

@[simp] theorem work_val (m : ℕ) (hm : m ≤ 13) (i : Fin m) :
    (work m hm i).val = 19 + i.val := rfl

@[simp] theorem work_ne_port (m : ℕ) (hm : m ≤ 13) (i : Fin m) (j : Fin 19) :
    work m hm i ≠ port j := by
  intro h
  have he : 19 + i.val = j.val := congrArg (fun x : Fin 32 => x.val) h
  have := j.isLt
  omega

@[simp] theorem port_ne_work (m : ℕ) (hm : m ≤ 13) (i : Fin m) (j : Fin 19) :
    port j ≠ work m hm i := (work_ne_port m hm i j).symm

@[simp] theorem work_inj {m : ℕ} (hm hm' : m ≤ 13) {i j : Fin m} :
    work m hm i = work m hm' j ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg (fun x : Fin 32 => x.val) h
    simpa using hv
  · rintro rfl
    rfl

def arithmeticPorts (a b o : Fin 19) (hoa : o ≠ a) (hob : o ≠ b) :
    ArithmeticCalls.Ports 32 where
  left := port a
  right := port b
  out := port o
  work := work 5 (by decide)
  out_ne_left := by intro h; exact hoa ((Fin.castAdd_injective 19 13) h)
  out_ne_right := by intro h; exact hob ((Fin.castAdd_injective 19 13) h)
  work_ne_left := fun i => work_ne_port 5 (by decide) i a
  work_ne_right := fun i => work_ne_port 5 (by decide) i b
  work_ne_out := fun i => work_ne_port 5 (by decide) i o

def addCmd (a b o : Fin 19) (hoa : o ≠ a) (hob : o ≠ b) : Cmd 8 32 :=
  ArithmeticCalls.addAt (arithmeticPorts a b o hoa hob)

def multiplyCmd (a b o : Fin 19) (hoa : o ≠ a) (hob : o ≠ b) : Cmd 8 32 :=
  ArithmeticCalls.multiplyAt (arithmeticPorts a b o hoa hob)

def loadCmd (o : Fin 19) (word : List Bool) : Cmd 8 32 :=
  ArithmeticExpressionSupport.pushWord (port o) word




def copyCmd (a o : Fin 19) : Cmd 8 32 :=
  ArithmeticCalls.copyAt (port a) (port o) (work 1 (by decide) 0)


def clearCmd (a : Fin 19) : Cmd 8 32 :=
  ArithmeticExpressionSupport.clearCmd (port a)

def logRegisters : Fin 3 → Fin 8 := Fin.castAdd 5

def logStacks (a : Fin 19) : Fin 3 → Fin 32 :=
  ![port a, work 2 (by decide) 0, work 2 (by decide) 1]

/-- Reset the local logarithm program's three Boolean registers. -/
def resetLogRegisters : Cmd 8 32 :=
  .seq (.base (.atom (.set 0 false)))
    (.seq (.base (.atom (.set 1 false))) (.base (.atom (.set 2 false))))

/-- The input word is preserved and the logarithm overwrites its fresh copy. -/
def clogCmd (a o : Fin 19) : Cmd 8 32 :=
  .seq (copyCmd a o) (.seq resetLogRegisters
    (.call (ProgramLinking.liftProgram
      OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryClogProgram.program logRegisters (logStacks o))))

def zeroLogRegs (r : Regs) : Regs :=
  Function.update (Function.update (Function.update r 0 false) 1 false) 2 false

def compareStacks (a b : Fin 19) : Fin 2 → Fin 32 := ![port a, port b]

/-- Consumes both selected words and returns their strict comparison in register zero. -/
def compareCmd (a b : Fin 19) : Cmd 8 32 :=
  .call (ProgramLinking.liftProgram OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryCompareProgram.Compare.program id
    (compareStacks a b))


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseBudgetProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Concrete finite-control construction of the Appendix A dyadic search.
The input budget is `1 / s`; the search uses only exact binary arithmetic.
This file separates command construction from theorems about its execution.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram

open BitProgram StructuredCalls BinaryArithmetic
open ParametersProgram
open scoped BigOperators

@[simp] theorem bits_three_length : (3 : ℕ).bits.length = 2 := by
  rw [Nat.bit1_bits 1, Nat.one_bits]
  rfl

@[simp] theorem bits_four_length : (4 : ℕ).bits.length = 3 := by
  rw [Nat.bit0_bits 2 (by decide), Nat.bit0_bits 1 (by decide), Nat.one_bits]
  rfl

@[simp] theorem bits_sixteen_length : (16 : ℕ).bits.length = 5 := by
  rw [Nat.bit0_bits 8 (by decide), Nat.bit0_bits 4 (by decide),
    Nat.bit0_bits 2 (by decide), Nat.bit0_bits 1 (by decide), Nat.one_bits]
  rfl

inductive Arithmetic where
  | add
  | multiply

def Arithmetic.value : Arithmetic → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .multiply => (· * ·)

def Arithmetic.command (op : Arithmetic) (a b o : Fin 19)
    (hoa : o ≠ a) (hob : o ≠ b) : Cmd 8 32 :=
  match op with
  | .add => addCmd a b o hoa hob
  | .multiply => multiplyCmd a b o hoa hob

/-- The temporary is emptied before returning; the destination may be an operand. -/
def replaceCmd (op : Arithmetic) (a b o tmp : Fin 19)
    (hta : tmp ≠ a) (htb : tmp ≠ b) : Cmd 8 32 :=
  .seq (op.command a b tmp hta htb)
    (.seq (clearCmd o) (.seq (copyCmd tmp o) (clearCmd tmp)))

/-- One Horner step for `sum (3*M)^j`, using data 12 for `3*M` and data 5 for one. -/
def hornerStep : Cmd 8 32 :=
  .seq (replaceCmd .multiply 2 12 2 3 (by decide) (by decide))
    (replaceCmd .add 2 5 2 3 (by decide) (by decide))

def horner : ℕ → Cmd 8 32
  | 0 => .base .skip
  | j + 1 => .seq (horner j) hornerStep

/-- Computes `clog 2 (4*C*M)`, multiplies by Gamma and s, and tests `M < Gamma*h*s`.
Horner evaluation and all arithmetic are finite binary programs. -/
def budgetTest (k : ℕ) : Cmd 8 32 :=
  .seq (multiplyCmd 1 4 12 (by decide) (by decide))
    (.seq (horner (k - 1))
    (.seq (replaceCmd .multiply 2 6 2 3 (by decide) (by decide))
    (.seq (replaceCmd .multiply 2 1 2 3 (by decide) (by decide))
    (.seq (clogCmd 2 10)
    (.seq (multiplyCmd 10 7 11 (by decide) (by decide))
    (.seq (multiplyCmd 11 0 9 (by decide) (by decide))
    (.seq (copyCmd 1 8)
    (.seq (clearCmd 2)
    (.seq (clearCmd 10)
    (.seq (clearCmd 11)
    (.seq (clearCmd 12) (compareCmd 8 9))))))))))))

def prepared (k : ℕ) (s M : List Bool) : Words :=
  fun i => if i = 0 then s else if i = 1 then M else if i = 4 then (3 : ℕ).bits
    else if i = 5 then [true] else if i = 6 then (16 : ℕ).bits
    else if i = 7 then (SparseCharging.rightConstant k).bits else []

def candidateWidth (k : ℕ) (s M : List Bool) : ℕ :=
  (k - 1) * (M.length + 6) + M.length + s.length +
    (SparseCharging.rightConstant k).bits.length + 20

/-- First test the constant lower bound; the expensive logarithm is evaluated only
when `M >= Gamma`. Both branches return with every temporary word empty. -/
def test (k : ℕ) : Cmd 8 32 :=
  .seq (copyCmd 1 8) (.seq (copyCmd 7 9)
    (.seq (compareCmd 8 9) (.ite 0 (.base .skip) (budgetTest k))))

def dyadicWord : ℕ → List Bool
  | 0 => [true]
  | e + 1 => false :: dyadicWord e

@[simp] theorem dyadicWord_value (e : ℕ) : toNat (dyadicWord e) = 2 ^ e := by
  induction e with
  | zero => simp [dyadicWord, BinaryArithmetic.toNat, BinaryArithmetic.bitVal]
  | succ e ih =>
      simp [dyadicWord, BinaryArithmetic.bitVal, ih, pow_succ,
        Nat.mul_comm]

@[simp] theorem dyadicWord_length (e : ℕ) : (dyadicWord e).length = e + 1 := by
  induction e with
  | zero => rfl
  | succ e ih => simp [dyadicWord, ih]

def double : Cmd 8 32 :=
  .seq (.base (.atom (.set 0 false))) (.base (.atom (.push (port 1) 0)))

/-- These constants are part of the fixed instruction table chosen from k. -/
def initCmd (k : ℕ) : Cmd 8 32 :=
  .seq (loadCmd 1 [true]) (.seq (loadCmd 4 (3 : ℕ).bits)
    (.seq (loadCmd 5 [true]) (.seq (loadCmd 6 (16 : ℕ).bits)
      (loadCmd 7 (SparseCharging.rightConstant k).bits))))

def inputWords (s : List Bool) : Words := fun i => if i = 0 then s else []

/-- The actual dyadic search. The natural-number minimizer appears only in its
specification, never as a machine instruction or a supplied runtime service. -/
def search (k : ℕ) : Cmd 8 32 :=
  .seq (initCmd k) (.seq (test k) (.while 0 (.seq double (test k))))

def searchCost (k : ℕ) (s : List Bool) : ℕ :=
  let N := SparseBudget.chooseExponent k 1 (toNat s) (by decide)
  (N + 3) * (12000 * (k + 1) * candidateWidth k s (dyadicWord N) ^ 2 +
    2 * (SparseCharging.rightConstant k).bits.length + 21)

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseSelectorRefinement
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual root selector call and its typed Appendix A certificates.
The success and terminal conclusions, return instruction, and every-prefix
storage estimate all describe the same concrete execution. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseSelectorRefinement

open BitProgram StructuredCalls SparseDFSProgram SparsePriorityProgram

variable {n : ℕ}

def literalWord (l : SAT.Literal (Fin n)) : List Bool :=
  Encoding.encodeNat (Encoding.literalCode l)

def inputVolume (F : RawCNF n) (base : List Bool) : ℕ :=
  (SparseCountProgram.encodeBody F).length + base.length + 1

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseSelectorRefinement
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNormalizationCorrectness
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!+# Canonical-input correctness of the encoded normalizer

The program consumes the body left by the separate header parser. The output
is exactly the typed sparsifier's ordered normalized input. The declared
variable universe is retained, so unused coordinates require no renaming.
-/

namespace SubexponentialSAT.SubexpNormalizationCorrectness

open BitProgram
open SubexpNormalizationProgram (Data Ready formulaCode program)

def normalizedFormula {n : ℕ} (F : SAT.CNF (Fin n)) : ExecSparsifyWorklist.Formula n :=
  ExecSparsifyWorklist.normalizedInput (ExecQuantitativeSparsify.formulaList F)

def normalizedBody {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  ExecQuantitativeSparsify.encodeRawFormula (normalizedFormula F)

end SubexponentialSAT.SubexpNormalizationCorrectness

end OAI.Algorithms
end


