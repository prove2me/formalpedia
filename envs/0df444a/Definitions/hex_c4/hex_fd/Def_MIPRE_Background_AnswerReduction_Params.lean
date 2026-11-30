-- Prove2me | Definitions.hex_c4.hex_fd.Def_MIPRE_Background_AnswerReduction_Params
-- name    : MIPRE_Background_AnswerReduction_Params
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T06:14:41.464518+00:00
-- url     : https://prove2.me/theorems/c4fd9fa4-f8cd-4c6c-92ff-89626e4773a8
-- title:
--   Definitions of Params: The PCP parameters of answer reduction, and the routine computing them Pieces AR-3d and AR-3f of…
-- statement:
--   The definitions of the module `MIPRE.Background.AnswerReduction.Params` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The PCP parameters of answer reduction, and the routine computing them. Pieces AR-3d and AR-3f of `planning/answer-reduction.md`. At index `n`, with the parameters `(λ, μ, σ)`, answer reduction runs the PCP of a `PcpDecider` at `pcpparams(n, T, Q, σ)` with `Q = (λn + 1)^μ` the input sampler's budget and `T = 2^{(Q + 5)(μ + 1)}` (`tPcp`): an input decider within its budget `2^Q (|d| + 1)^μ` accepts honest answers, of length at most `2^Q`, within `T` steps, which is what the PCP's completeness asks. `m` and `m'` are powers of two, so this is a `PcpFamily` (`family`). The routine `parProg`…
--
--   **Definitions** (23): `MIPRE.AnswerReduction.ParRoutine.budCore` (**The budgets' routine**, on `((λ, μ, σ), n)`: `(Q, T)` in binary.); `MIPRE.AnswerReduction.ParRoutine.core` (**The routine's core**, on `((λ, μ, σ), n)`: the budgets, the PCP's parameters, then `k`, `m`, `s` in unary.); `MIPRE.AnswerReduction.ParRoutine.hD` (The hardcoded `(λ, μ, σ)`.); `MIPRE.AnswerReduction.ParRoutine.logU` (`log₂` of a power of two, from its binary encoding, in unary.); `MIPRE.AnswerReduction.ParRoutine.paramsP` (The PCP's parameters `(k, m, s)`, from `((Q, T), (λ, μ, σ), n)`.); `MIPRE.AnswerReduction.ParRoutine.post1`; `MIPRE.AnswerReduction.ParRoutine.post2`; `MIPRE.AnswerReduction.ParRoutine.post6` (Stage 6's post-processing: the parameters `pd n`.); `MIPRE.AnswerReduction.ParRoutine.postBud`; `MIPRE.AnswerReduction.ParRoutine.postKeep`; `MIPRE.AnswerReduction.ParRoutine.pre1` (Stage 1: `λ` in unary, or `0` at the index `0`, where `λ` is not needed and may be arbitrarily large.); `MIPRE.AnswerReduction.ParRoutine.pre2` (Stage 2: `n` in unary; then the base `λn + 1` and the exponent `μ`.); `MIPRE.AnswerReduction.ParRoutine.pre3` (Stage 3: `Q = (λn + 1)^μ` in unary, kept in front of the input.); `MIPRE.AnswerReduction.ParRoutine.pre4` (Stages 4, 5, 6: `k`, `m`, `s` in unary.); `MIPRE.AnswerReduction.ParRoutine.pre5`; `MIPRE.AnswerReduction.ParRoutine.pre6`; `MIPRE.AnswerReduction.ParRoutine.preMu` (Stage 4: `μ` in unary; then `(Q, T)` in binary, `T = 2^{(Q + 5)(μ + 1)}`.); and -19 more.
--
--   **Embedded lemmas** (3): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `arPar_hk`, `pow_size_sub_one`, `size_sub_one_le`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Background.AnswerReduction.Params` (`MIPRE/Background/AnswerReduction/Params.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 165 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Background/AnswerReduction/Params.lean; blueprint lem:ar-typed-sampler

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/AnswerReduction/Params.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_d9.hex_5d.Def_MIPRE_Background_LIDT_Game
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_a4.hex_49.Def_MIPRE_Background_LIDT_CLGame
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_3c.hex_dd.Def_MIPRE_Background_LIDT_Presentation
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_fb.hex_7b.Def_MIPRE_Foundations_SAT_Cnf
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_d7.hex_f7.Def_MIPRE_Foundations_SAT_Succinct
import Definitions.hex_f2.hex_0c.Def_MIPRE_Foundations_SAT_Decoupled
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_6e.hex_f4.Def_MIPRE_Foundations_SAT_Pcp
import Definitions.hex_f4.hex_e7.Def_MIPRE_Background_AnswerReduction_PcpPresentation
import Definitions.hex_74.hex_07.Def_MIPRE_Foundations_OracularGame
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_dd.hex_51.Def_MIPRE_Foundations_PerfectStrategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_b0.hex_9e.Def_MIPRE_Foundations_OracularSound
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_0d.hex_25.Def_MIPRE_Foundations_POVMMix
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_98.hex_c7.Def_MIPRE_Foundations_RegisterReindex
import Definitions.hex_74.hex_eb.Def_MIPRE_Foundations_OracularTensor
import Definitions.hex_69.hex_95.Def_MIPRE_Foundations_OracularComplete
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_73.hex_94.Def_MIPRE_Foundations_OracularTyped
import Definitions.hex_18.hex_d0.Def_MIPRE_Foundations_CL_Product
import Definitions.hex_4f.hex_e0.Def_MIPRE_Foundations_CL_Downsize
import Definitions.hex_a2.hex_39.Def_MIPRE_Foundations_CL_TypedSampler
import Definitions.hex_2a.hex_54.Def_MIPRE_Foundations_CL_ProductSampler
import Definitions.hex_20.hex_da.Def_MIPRE_Background_LIDT_PresentationQueries
import Definitions.hex_91.hex_32.Def_MIPRE_Foundations_LowDegree_BinaryRepresentation
import Definitions.hex_c4.hex_67.Def_MIPRE_Foundations_LowDegree_BinaryPolynomial
import Definitions.hex_b7.hex_4a.Def_MIPRE_Foundations_LowDegree_BinaryConstants
import Definitions.hex_c8.hex_52.Def_MIPRE_Foundations_LowDegree_BinaryPower
import Definitions.hex_ad.hex_fc.Def_MIPRE_Foundations_LowDegree_BinaryQuotient
import Definitions.hex_c0.hex_0d.Def_MIPRE_Foundations_LowDegree_BinaryNormalize
import Definitions.hex_8f.hex_72.Def_MIPRE_Foundations_LowDegree_BinaryDivision
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_f0.hex_4f.Def_MIPRE_Foundations_LowDegree_BinaryLinear
import Definitions.hex_e9.hex_28.Def_MIPRE_Foundations_LowDegree_BinaryElimination
import Definitions.hex_da.hex_b5.Def_MIPRE_Foundations_LowDegree_BinaryBasisProg
import Definitions.hex_45.hex_77.Def_MIPRE_Foundations_LowDegree_BinaryEchelon
import Definitions.hex_f3.hex_94.Def_MIPRE_Foundations_LowDegree_BinaryBasis
import Definitions.hex_eb.hex_d0.Def_MIPRE_Foundations_LowDegree_BinarySolve
import Definitions.hex_87.hex_38.Def_MIPRE_Foundations_LowDegree_BinaryMatrixSolve
import Definitions.hex_6f.hex_d0.Def_MIPRE_Foundations_Cost_Iterates
import Definitions.hex_18.hex_da.Def_MIPRE_Foundations_LowDegree_BinaryCirculantProg
import Definitions.hex_86.hex_a7.Def_MIPRE_Foundations_LowDegree_BinaryKernel
import Definitions.hex_45.hex_c6.Def_MIPRE_Foundations_LowDegree_BinaryGroupAlgebra
import Definitions.hex_03.hex_a4.Def_MIPRE_Foundations_LowDegree_FiniteReducedComponents
import Definitions.hex_fa.hex_aa.Def_MIPRE_Foundations_LowDegree_IdempotentSplit
import Definitions.hex_a8.hex_c7.Def_MIPRE_Foundations_LowDegree_BinaryComponents
import Definitions.hex_0a.hex_ab.Def_MIPRE_Foundations_LowDegree_BinaryComponentsProg
import Definitions.hex_9a.hex_0d.Def_MIPRE_Foundations_LowDegree_BinaryQuotientFrobenius
import Definitions.hex_c6.hex_58.Def_MIPRE_Foundations_LowDegree_BinaryQuotientComponents
import Definitions.hex_ff.hex_e9.Def_MIPRE_Foundations_LowDegree_BinaryQuotientFactors
import Definitions.hex_52.hex_09.Def_MIPRE_Foundations_LowDegree_BinaryGCD
import Definitions.hex_f6.hex_c0.Def_MIPRE_Foundations_LowDegree_BinaryFactorization
import Definitions.hex_97.hex_77.Def_MIPRE_Foundations_LowDegree_BinaryCyclotomicSeed
import Definitions.hex_80.hex_fe.Def_MIPRE_Foundations_LowDegree_BinarySubstitution
import Definitions.hex_ca.hex_54.Def_MIPRE_Foundations_LowDegree_BinaryNonresidueLoop
import Definitions.hex_09.hex_ff.Def_MIPRE_Foundations_LowDegree_BinaryNonresidueCorrectness
import Definitions.hex_16.hex_7c.Def_MIPRE_Foundations_LowDegree_BinaryQuotientOrbit
import Definitions.hex_85.hex_4f.Def_MIPRE_Foundations_LowDegree_BinaryTraceBits
import Definitions.hex_2a.hex_69.Def_MIPRE_Foundations_LowDegree_BinaryOrbitPolynomial
import Definitions.hex_31.hex_51.Def_MIPRE_Foundations_LowDegree_BinaryOrbitDescent
import Definitions.hex_47.hex_03.Def_MIPRE_Foundations_LowDegree_BinaryQuotientPolynomial
import Definitions.hex_5e.hex_fd.Def_MIPRE_Foundations_LowDegree_BinaryQuotientTranslation
import Definitions.hex_2e.hex_4b.Def_MIPRE_Foundations_LowDegree_BinaryCoprimeDegree
import Definitions.hex_0c.hex_54.Def_MIPRE_Foundations_LowDegree_BinaryComposedSumPolynomial
import Definitions.hex_0b.hex_c7.Def_MIPRE_Foundations_LowDegree_BinaryComposedSumProg
import Definitions.hex_de.hex_72.Def_MIPRE_Foundations_LowDegree_BinaryOddPrimeProgram
import Definitions.hex_70.hex_8f.Def_MIPRE_Foundations_LowDegree_BinaryPrimePowerTrace
import Definitions.hex_a7.hex_62.Def_MIPRE_Foundations_LowDegree_BinaryArtinSchreier
import Definitions.hex_fc.hex_da.Def_MIPRE_Foundations_LowDegree_BinaryArtinSchreierProg
import Definitions.hex_c2.hex_6b.Def_MIPRE_Foundations_LowDegree_BinaryArtinSchreierTower
import Definitions.hex_e1.hex_f5.Def_MIPRE_Foundations_LowDegree_BinaryArtinSchreierLoop
import Definitions.hex_be.hex_8b.Def_MIPRE_Foundations_LowDegree_UnaryDegreeArithmetic
import Definitions.hex_63.hex_94.Def_MIPRE_Foundations_LowDegree_UnaryPrimality
import Definitions.hex_74.hex_87.Def_MIPRE_Foundations_LowDegree_UnaryPrimePower
import Definitions.hex_29.hex_0d.Def_MIPRE_Foundations_LowDegree_BinaryDegreeFactors
import Definitions.hex_4b.hex_86.Def_MIPRE_Foundations_LowDegree_BinaryDegreeDecomposition
import Definitions.hex_59.hex_ec.Def_MIPRE_Foundations_LowDegree_BinaryPrimePowerDispatch
import Definitions.hex_2f.hex_ed.Def_MIPRE_Foundations_LowDegree_BinaryIrreducibleAssembly
import Definitions.hex_77.hex_71.Def_MIPRE_Foundations_LowDegree_BinaryIrreducibleConstructor
import Definitions.hex_76.hex_19.Def_MIPRE_Foundations_LowDegree_Shoup
import Definitions.hex_2c.hex_76.Def_MIPRE_Foundations_LowDegree_ShoupCoefficients
import Definitions.hex_2a.hex_90.Def_MIPRE_Foundations_SAT_QuotientField
import Definitions.hex_d6.hex_c0.Def_MIPRE_Foundations_SAT_FieldTrace
import Definitions.hex_08.hex_8a.Def_MIPRE_Foundations_SAT_FieldCoordinates
import Definitions.hex_76.hex_83.Def_MIPRE_Background_AnswerReduction_Layout
import Definitions.hex_7d.hex_bb.Def_MIPRE_Background_AnswerReduction_Family
import Definitions.hex_39.hex_0f.Def_MIPRE_Background_AnswerReduction_Stages
import Definitions.hex_e1.hex_84.Def_MIPRE_Background_AnswerReduction_StageLists
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_f1.hex_61.Def_MIPRE_Foundations_Introspection_SeedSelectorProg
import Definitions.hex_1b.hex_5d.Def_MIPRE_Foundations_LowDegree_BinaryFold
import Definitions.hex_ba.hex_09.Def_MIPRE_Foundations_SAT_NormalElementProg
import Definitions.hex_d8.hex_d2.Def_MIPRE_Foundations_LowDegree_BinaryInverse
import Definitions.hex_0a.hex_9e.Def_MIPRE_Foundations_Introspection_LineRepresentativeProg
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_fe.hex_4b.Def_MIPRE_Foundations_Introspection_SeededLineProg
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_83.hex_82.Def_MIPRE_Foundations_CL_DetypingProgFinite
import Definitions.hex_aa.hex_18.Def_MIPRE_Foundations_CL_DetypingProgParse
import Definitions.hex_64.hex_8f.Def_MIPRE_Foundations_Introspection_BinaryBlockProg
import Definitions.hex_a9.hex_ce.Def_MIPRE_Background_AnswerReduction_StageProg
import Definitions.hex_f4.hex_a8.Def_MIPRE_Background_LIDT_Adapter_Geometry
import Definitions.hex_6b.hex_32.Def_MIPRE_Background_AnswerReduction_StageCorrect
import Definitions.hex_47.hex_48.Def_MIPRE_Foundations_CL_DetypingQueries
import Definitions.hex_66.hex_b7.Def_MIPRE_Foundations_CL_DetypingProgBits
import Definitions.hex_7d.hex_85.Def_MIPRE_Foundations_CL_DetypingProgCall
import Definitions.hex_23.hex_73.Def_MIPRE_Foundations_CL_DetypingProgRoute
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_eb.hex_b4.Def_MIPRE_Foundations_CL_ProductSamplerProg
import Definitions.hex_f5.hex_96.Def_MIPRE_Foundations_Cost_FiniteEncoding
import Definitions.hex_20.hex_fb.Def_MIPRE_Background_AnswerReduction_PcpSampler
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_33.hex_a5.Def_MIPRE_Foundations_Pipeline_Budget
import Definitions.hex_d0.hex_42.Def_MIPRE_Foundations_Cost_While
import Definitions.hex_8d.hex_80.Def_MIPRE_Foundations_Pipeline_UnaryArith
import Definitions.hex_2c.hex_d0.Def_MIPRE_Foundations_Pipeline_AnswerReduction
import Theorems.hex_d7.hex_a8.Thm_MIPRE_Cost_encode_injective
import Theorems.hex_73.hex_93.Thm_MIPRE_Cost_hardcode_time
import Theorems.hex_44.hex_3f.Thm_MIPRE_Cost_hardcode_wellScoped

/-!
# The PCP parameters of answer reduction, and the routine computing them

Pieces AR-3d and AR-3f of `planning/answer-reduction.md`. At index `n`, with the parameters
`(λ, μ, σ)`, answer reduction runs the PCP of a `PcpDecider` at `pcpparams(n, T, Q, σ)` with
`Q = (λn + 1)^μ` the input sampler's budget and `T = 2^{(Q + 5)(μ + 1)}` (`tPcp`): an input
decider within its budget `2^Q (|d| + 1)^μ` accepts honest answers, of length at most `2^Q`,
within `T` steps, which is what the PCP's completeness asks. `m` and `m'` are powers of two, so
this is a `PcpFamily` (`family`).

The routine `parProg` computes the family's parameters `pd n` from `n`, with `(λ, μ, σ)`
hardcoded. Its budgets' routine `budCore` computes `(Q, T)`: `λ` and `n` in unary (`λ` replaced
by `0` at the index `0`, where it is not needed, so that no step is longer than `Q`), `Q` by a
power loop, `μ` in unary and `T` from both. Then the PCP's parameter program gives `(k, m, s)`,
and `k, m, s` are written in unary. `parProg_runs` is its correctness.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Cost Cost.PolyTimeFun CL.Detyping.Program Pipeline SAT StageProg

variable (PD : PcpDecider) (lam mu sigma : ℕ)

/-- The input sampler's budget `Q = (λn + 1)^μ`. -/
abbrev arQ (n : ℕ) : ℕ := (lam * n + 1) ^ mu

/-- The PCP's time bound `T = 2^{(Q + 5)(μ + 1)}`: an input decider running within
`2^Q (|d| + 1)^μ` on inputs of answers at most `2^Q` long accepts within `T`. -/
abbrev tPcp (n : ℕ) : ℕ := 2 ^ ((arQ lam mu n + 5) * (mu + 1))

/-- **The PCP parameters at index `n`**: `pcpparams(n, T, Q, σ)`. -/
def arPar (n : ℕ) : PcpParams := PD.params n (tPcp lam mu n) (arQ lam mu n) sigma

theorem arPar_hk (n : ℕ) : 1 ≤ (arPar PD lam mu sigma n).k :=
  (PD.odd_k _ _ _ _).pos

theorem pow_size_sub_one {m : ℕ} (h : ∃ j, m = 2 ^ j) : m = 2 ^ (m.size - 1) := by
  obtain ⟨j, rfl⟩ := h
  rw [Nat.size_pow, Nat.add_sub_cancel]

theorem size_sub_one_le {m k : ℕ} (h : ∃ j, m = 2 ^ j) (hd : m ∣ 2 ^ k) : m.size - 1 ≤ k := by
  rw [pow_size_sub_one h] at hd
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hd

/-- **The family of PCP parameters** of answer reduction. -/
def family : PcpFamily where
  par := arPar PD lam mu sigma
  hk := arPar_hk PD lam mu sigma
  jm n := (arPar PD lam mu sigma n).m.size - 1
  jm' n := (arPar PD lam mu sigma n).m'.size - 1
  m_eq n := pow_size_sub_one (PD.m_isPow _ _ _ _)
  m'_eq n := pow_size_sub_one (PD.m'_isPow _ _ _ _)
  jm_le n := size_sub_one_le (PD.m_isPow _ _ _ _) (PD.m_dvd_q _ _ _ _)
  jm'_le n := size_sub_one_le (PD.m'_isPow _ _ _ _) (PD.m'_dvd_q _ _ _ _)

/-! ## The routine -/

namespace ParRoutine

/-- The hardcoded `(λ, μ, σ)`. -/
def hD : PolyTimeFun Data Data := treeHead

/-- Stage 1: `λ` in unary, or `0` at the index `0`, where `λ` is not needed and may be
arbitrarily large. The input is `X₀ = (λ, μ, σ), n`. -/
def pre1 : PolyTimeFun Data Data :=
  ap₂ treePair (ite (ap₂ treeEq treeTail (const Data.nil)) (const (encode (0 : ℕ)))
    (treeHead.comp hD)) (PolyTimeFun.id Data)
def post1 : PolyTimeFun (Data × Data) Data := ap₂ treePair snd fst

/-- Stage 2: `n` in unary; then the base `λn + 1` and the exponent `μ`. -/
def pre2 : PolyTimeFun Data Data := ap₂ treePair (treeTail.comp treeTail) (PolyTimeFun.id Data)
def post2 : PolyTimeFun (Data × Data) Data :=
  ap₂ treePair (ap₂ treePair (encoded.comp ((const ()).cons
      (LowDegree.DegreeArithmetic.mulUnaryProg.comp ((readUnary.comp (treeHead.comp fst)).pair
        (readUnary.comp snd)))))
      (treeHead.comp (treeTail.comp (treeHead.comp (treeTail.comp fst)))))
    (treeTail.comp fst)

/-- Stage 3: `Q = (λn + 1)^μ` in unary, kept in front of the input. -/
def pre3 : PolyTimeFun Data Data := PolyTimeFun.id Data

/-- Stage 4: `μ` in unary; then `(Q, T)` in binary, `T = 2^{(Q + 5)(μ + 1)}`. -/
def preMu : PolyTimeFun Data Data :=
  ap₂ treePair (treeHead.comp (treeTail.comp (treeHead.comp (treeTail.comp (PolyTimeFun.id Data)))))
    (PolyTimeFun.id Data)
def postBud : PolyTimeFun (Data × Data) Data :=
  let Q := readUnary.comp (treeHead.comp fst)
  let E := LowDegree.DegreeArithmetic.mulUnaryProg.comp
    ((ap₂ append Q (const (unary 5))).pair ((const ()).cons (readUnary.comp snd)))
  encoded.comp ((addUnary.comp ((const 0).pair Q)).pair
    (bitsValue.comp (ap₂ append ((map (const false)).comp E) (const [true]))))

/-- Stages 4, 5, 6: `k`, `m`, `s` in unary. -/
def pre4 : PolyTimeFun Data Data := ap₂ treePair treeHead (PolyTimeFun.id Data)
def pre5 : PolyTimeFun Data Data :=
  ap₂ treePair (treeHead.comp (treeTail.comp treeTail)) (PolyTimeFun.id Data)
def pre6 : PolyTimeFun Data Data :=
  ap₂ treePair (treeTail.comp (treeTail.comp (treeTail.comp treeTail))) (PolyTimeFun.id Data)
def postKeep : PolyTimeFun (Data × Data) Data := ap₂ treePair snd fst

/-- **The budgets' routine**, on `((λ, μ, σ), n)`: `(Q, T)` in binary. -/
def budCore : Prog :=
  seqProg (stageProg pre1 toUnaryProg post1) <|
  seqProg (stageProg pre2 toUnaryProg post2) <|
  seqProg (stageProg pre3 powProg postKeep) (stageProg preMu toUnaryProg postBud)

/-- The PCP's parameters `(k, m, s)`, from `((Q, T), (λ, μ, σ), n)`. -/
def paramsP : PolyTimeFun Data Data :=
  let n := readNat.comp (treeTail.comp treeTail)
  let Q := readNat.comp (treeHead.comp treeHead)
  let T := readNat.comp (treeTail.comp treeHead)
  let σ := readNat.comp (treeTail.comp (treeTail.comp (treeHead.comp treeTail)))
  encoded.comp (PD.paramsProg.comp (n.pair (T.pair (Q.pair σ))))

/-- `log₂` of a power of two, from its binary encoding, in unary. -/
def logU : PolyTimeFun ℕ Unary := tail.comp ((map (const ())).comp (readBits.comp encoded))

/-- `c` copies of a unary numeral. -/
def timesU : ℕ → PolyTimeFun Unary Unary
  | 0 => const []
  | c + 1 => ap₂ append (timesU c) (PolyTimeFun.id Unary)

/-- Stage 6's post-processing: the parameters `pd n`. The context is `(m, k, (k, m, s))` in unary
and binary, the answer `s` in unary. -/
def post6 : PolyTimeFun (Data × Data) Data :=
  let us := readUnary.comp snd
  let um := readUnary.comp (treeHead.comp fst)
  let uk := readUnary.comp (treeHead.comp (treeTail.comp fst))
  let m := readNat.comp (treeHead.comp (treeTail.comp (treeTail.comp (treeTail.comp fst))))
  let um' := ap₂ append (ap₂ append ((timesU 5).comp um) (const (unary 5))) us
  let jm := logU.comp m
  let jm' := logU.comp (addUnary.comp ((const 0).pair um'))
  let d (c : ℕ) : PolyTimeFun (Data × Data) Desc :=
    if c < 5 then ((timesU c).comp um).pair (um.pair (jm.pair (const (unary c))))
    else (const []).pair (um'.pair (jm'.pair (const (unary c))))
  encoded.comp (uk.pair (um'.pair (listOf ((List.range 6).map d))))

/-- **The routine's core**, on `((λ, μ, σ), n)`: the budgets, the PCP's parameters, then `k`,
`m`, `s` in unary. -/
def core : Prog :=
  seqProg (stageProg (ap₂ treePair (PolyTimeFun.id Data) (PolyTimeFun.id Data)) budCore postKeep) <|
  seqProg (paramsP PD).code <|
  seqProg (stageProg pre4 toUnaryProg postKeep) <|
  seqProg (stageProg pre5 toUnaryProg postKeep) (stageProg pre6 toUnaryProg post6)

end ParRoutine

open ParRoutine in
/-- **The parameter routine** of answer reduction, with `(λ, μ, σ)` hardcoded. -/
def parProg : Prog := hardcode (core PD) (encode (lam, mu, sigma))

end MIPRE.AnswerReduction

end


