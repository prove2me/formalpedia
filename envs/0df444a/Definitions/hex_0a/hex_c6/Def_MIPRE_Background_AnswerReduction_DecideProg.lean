-- Prove2me | Definitions.hex_0a.hex_c6.Def_MIPRE_Background_AnswerReduction_DecideProg
-- name    : MIPRE_Background_AnswerReduction_DecideProg
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T06:17:11.720223+00:00
-- url     : https://prove2.me/theorems/0ac60030-c073-43b7-be7b-0bef20fa81e0
-- title:
--   Definitions of DecideProg: The answer-reduced decision, as a program Piece AR-3e of `planning/answer-reduction.md`: polynomial-time functions…
-- statement:
--   The definitions of the module `MIPRE.Background.AnswerReduction.DecideProg` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The answer-reduced decision, as a program. Piece AR-3e of `planning/answer-reduction.md`: polynomial-time functions computing the decision on blocks of `MIPRE/Background/AnswerReduction/DecideSpec`, each with the law that it computes its specification (`verdictP_apply` for the whole). The type-dependent control is a finite table of the type pair (`PolyTimeFun.finiteFunction`); the field arithmetic is the introspection stage programs'.
--
--   **Definitions** (50): `MIPRE.AnswerReduction.LdIn` (Width, copy, test type, the two runs of blocks, polynomials and values.); `MIPRE.AnswerReduction.LvpIn` (The line, the point, the polynomials and the values.); `MIPRE.AnswerReduction.SideIn` (The parameters, the game check's verdict, the types, the blocks of the questions and of the answers.); `MIPRE.AnswerReduction.VerdictIn` (The parameters, the two game checks' verdicts, the types, the blocks of the questions and the answers.); `MIPRE.AnswerReduction.aS`; `MIPRE.AnswerReduction.ansV`; `MIPRE.AnswerReduction.bS`; `MIPRE.AnswerReduction.baseLd`; `MIPRE.AnswerReduction.blocksVP`; `MIPRE.AnswerReduction.cL`; `MIPRE.AnswerReduction.chkS`; `MIPRE.AnswerReduction.chksV`; `MIPRE.AnswerReduction.chunksProg` (**Cutting into runs**, as a program: `(n, w, l) ↦ chunks w n l`.); `MIPRE.AnswerReduction.cntP` (`cntB`, in unary, as a program.); `MIPRE.AnswerReduction.dL`; `MIPRE.AnswerReduction.decodeAmong` (Reading a value among a list of candidates, by comparing encodings; the default otherwise.); `MIPRE.AnswerReduction.descsS`; `MIPRE.AnswerReduction.dirLd`; `MIPRE.AnswerReduction.eqPart`; `MIPRE.AnswerReduction.isτL`; `MIPRE.AnswerReduction.jwL`; `MIPRE.AnswerReduction.kL`; `MIPRE.AnswerReduction.kS`; `MIPRE.AnswerReduction.ldBP` (`ldB`, as a program.); `MIPRE.AnswerReduction.ldPart`; `MIPRE.AnswerReduction.lvpBP` (`lvpB`, as a program.); `MIPRE.AnswerReduction.m'S`; `MIPRE.AnswerReduction.oL`; `MIPRE.AnswerReduction.onTys`; `MIPRE.AnswerReduction.parV`; and 16 more.
--
--   **Embedded lemmas** (8): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `chunksProg_apply`, `cntP_apply`, `decodeAmong_encode`, `ldBP_apply`, `lvpBP_apply`, `readFinite_encode`, `chunkStep_apply`, `chunkStep_fold`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Background.AnswerReduction.DecideProg` (`MIPRE/Background/AnswerReduction/DecideProg.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 195 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Background/AnswerReduction/DecideProg.lean

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/AnswerReduction/DecideProg.lean (definition bundle: declarations the uploaded statements rest on);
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
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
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
import Mathlib.Tactic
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
import Definitions.hex_f9.hex_b8.Def_MIPRE_Background_AnswerReduction_Predicate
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
import Definitions.hex_eb.hex_2c.Def_MIPRE_Background_AnswerReduction_AnswerFormat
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
import Definitions.hex_2b.hex_93.Def_MIPRE_Background_AnswerReduction_TypedGame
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
import Definitions.hex_bf.hex_9e.Def_MIPRE_Foundations_Introspection_FieldPolynomialProg
import Definitions.hex_9c.hex_e3.Def_MIPRE_Foundations_Introspection_FieldLineCheckProg
import Definitions.hex_a8.hex_5f.Def_MIPRE_Foundations_Introspection_PauliStageProg
import Definitions.hex_80.hex_09.Def_MIPRE_Foundations_Introspection_FieldQuestionProg
import Definitions.hex_8e.hex_bb.Def_MIPRE_Background_AnswerReduction_DecideSpec
import Definitions.hex_4c.hex_88.Def_MIPRE_Foundations_Cost_SizeProgram
import Definitions.hex_a5.hex_a2.Def_MIPRE_Foundations_SAT_PcpFormat
import Definitions.hex_8f.hex_7f.Def_MIPRE_Foundations_Halting_Lists_B
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_4f.hex_d9.Def_MIPRE_Foundations_Repeat_Prims
import Definitions.hex_27.hex_87.Def_MIPRE_Foundations_Repeat_MapLoop
import Definitions.hex_06.hex_2c.Def_MIPRE_Foundations_Repeat_Sampler
import Definitions.hex_e0.hex_49.Def_MIPRE_Foundations_CL_Repeat
import Definitions.hex_7f.hex_2c.Def_MIPRE_Foundations_Repeat_Bits
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_33.hex_a5.Def_MIPRE_Foundations_Pipeline_Budget
import Definitions.hex_05.hex_f3.Def_MIPRE_Foundations_Pipeline_Repetition
import Definitions.hex_62.hex_97.Def_MIPRE_Foundations_Repeat_RepSampler
import Definitions.hex_fb.hex_6d.Def_MIPRE_Foundations_Repeat_Dom
import Definitions.hex_8e.hex_42.Def_MIPRE_Foundations_Repeat_SamplerCost
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_CL_DetypingProgQueries
import Definitions.hex_37.hex_30.Def_MIPRE_Foundations_CL_DetypingProgSampler
import Definitions.hex_fb.hex_40.Def_MIPRE_Foundations_CL_DetypingProgCost
import Definitions.hex_a0.hex_b5.Def_MIPRE_Foundations_OracularSampler
import Definitions.hex_6a.hex_53.Def_MIPRE_Foundations_CL_DetypingDeciderRoute
import Definitions.hex_b9.hex_e1.Def_MIPRE_Foundations_CL_DetypingDeciderProg
import Definitions.hex_77.hex_a3.Def_MIPRE_Foundations_CL_DetypingDecider
import Definitions.hex_bd.hex_d5.Def_MIPRE_Foundations_CL_DetypingDeciderGame
import Definitions.hex_80.hex_33.Def_MIPRE_Foundations_Halting_Serial
import Definitions.hex_03.hex_d1.Def_MIPRE_Foundations_Cost_Kleene_B
import Definitions.hex_a1.hex_8c.Def_MIPRE_Foundations_OracularDecider
import Theorems.hex_d7.hex_a8.Thm_MIPRE_Cost_encode_injective
import Theorems.hex_d1.hex_12.Thm_MIPRE_Cost_unary_add

/-!
# The answer-reduced decision, as a program

Piece AR-3e of `planning/answer-reduction.md`: polynomial-time functions computing the decision on
blocks of `MIPRE/Background/AnswerReduction/DecideSpec`, each with the law that it computes its
specification (`verdictP_apply` for the whole). The type-dependent control is a finite table of
the type pair (`PolyTimeFun.finiteFunction`); the field arithmetic is the introspection stage
programs'.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Cost Cost.PolyTimeFun StageProg Pcp Introspection.FieldLineCheck Introspection.FieldQuestionProgram Introspection.SeededLineProgram Introspection.LineProgram CL.Detyping.Program

/-! ## Cutting a list into runs -/

def chunkStep :
    PolyTimeFun ((List BitStr × List (List BitStr)) × Unary) (List BitStr × List (List BitStr)) :=
  (drop.comp ((fst.comp fst).pair snd)).pair
    (cons (take.comp ((fst.comp fst).pair snd)) (snd.comp fst))

theorem chunkStep_apply (v : List BitStr) (vs : List (List BitStr)) (w : Unary) :
    chunkStep ((v, vs), w) = (v.drop w.length, v.take w.length :: vs) := rfl

theorem chunkStep_fold (n : ℕ) (w : Unary) (v : List BitStr) (vs : List (List BitStr)) :
    ((List.replicate n w).foldl chunkStep.step (v, vs)).2 =
      (chunks w.length n v).reverse ++ vs := by
  induction n generalizing v vs with
  | zero => simp [chunks]
  | succ n ih =>
    change ((List.replicate n w).foldl chunkStep.step
      (v.drop w.length, v.take w.length :: vs)).2 = _
    rw [ih]
    simp [chunks, List.append_assoc]

/-- **Cutting into runs**, as a program: `(n, w, l) ↦ chunks w n l`. -/
def chunksProg : PolyTimeFun (Unary × Unary × List BitStr) (List (List BitStr)) :=
  let scan := foldlAdd chunkStep 2 (by
    rintro ⟨v, vs⟩ w
    have he := esize_list_append (v.take w.length) (v.drop w.length)
    rw [List.take_append_drop] at he
    simp only [chunkStep_apply, esize_prod, esize_list_cons, Polynomial.eval_ofNat]
    omega)
  congr ((PolyTimeFun.reverse.comp snd).comp (scan.comp
    ((replicate.comp (fst.pair (fst.comp snd))).pair ((snd.comp snd).pair (const [])))))
    (fun p => chunks p.2.1.length p.1.length p.2.2) (by
      rintro ⟨n, w, v⟩
      change (((List.replicate n.length w).foldl chunkStep.step (v, [])).2).reverse = _
      rw [chunkStep_fold, List.append_nil, List.reverse_reverse])

@[simp] theorem chunksProg_apply (n w : Unary) (l : List BitStr) :
    chunksProg (n, w, l) = chunks w.length n.length l := rfl

/-! ## Reading a finite type -/

section Finite

variable {α : Type*} [SizedEncoding α] [Inhabited α]

/-- Reading a value among a list of candidates, by comparing encodings; the default otherwise. -/
def decodeAmong : List α → PolyTimeFun Data α
  | [] => const default
  | a :: as => ite (ap₂ treeEq (PolyTimeFun.id Data) (const (encode a))) (const a) (decodeAmong as)

theorem decodeAmong_encode (l : List α) (a : α) (h : a ∈ l) : decodeAmong l (encode a) = a := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [decodeAmong, PolyTimeFun.ite_apply, ap₂_apply, treeEq_apply, id_apply, const_apply]
    by_cases hb : a = b
    · subst hb; simp
    · have : (encode a : Data) ≠ encode b := fun he => hb (encode_injective he)
      simp only [this, decide_false, Bool.false_eq_true, if_false]
      exact ih ((List.mem_cons.mp h).resolve_left hb)

variable [Fintype α]

/-- **Reading a value of a finite type** off any datum. -/
def readFinite : PolyTimeFun Data α := decodeAmong Finset.univ.toList

@[simp] theorem readFinite_encode (a : α) : (readFinite : PolyTimeFun Data α) (encode a) = a :=
  decodeAmong_encode _ a (by simp)

end Finite

/-! ## The line-versus-point check -/

/-- The line, the point, the polynomials and the values. -/
abbrev LvpIn := (Unary × List BitStr × List BitStr × List BitStr) × List (List BitStr) × List BitStr

/-- `lvpB`, as a program. -/
def lvpBP : PolyTimeFun LvpIn Bool :=
  let item : PolyTimeFun ((List BitStr × BitStr) × (Unary × List BitStr × List BitStr ×
      List BitStr)) Bool := lineCheckProg.comp (snd.pair ((fst.comp fst).pair (snd.comp fst)))
  SAT.allBoolProg.comp ((mapWith item).comp ((zip.comp snd).pair fst))

@[simp] theorem lvpBP_apply (kU : Unary) (base dir pt : List BitStr) (polys : List (List BitStr))
    (vals : List BitStr) : lvpBP ((kU, base, dir, pt), polys, vals) = lvpB kU base dir pt polys vals := by
  simp only [lvpBP, comp_apply, pair_apply, fst_apply, snd_apply, mapWith_apply, zip_apply,
    SAT.allBoolProg_apply, lvpB, List.all_map]
  rfl

/-! ## The low-degree subtest of a copy -/

/-- Width, copy, test type, the two runs of blocks, polynomials and values. -/
abbrev LdIn := Unary × Desc × ℕ × Blocks × Blocks × List (List BitStr) × List BitStr

section Ld

def kL : PolyTimeFun LdIn Unary := fst
def dL : PolyTimeFun LdIn Desc := fst.comp snd
def τL : PolyTimeFun LdIn ℕ := fst.comp (snd.comp snd)
def xL : PolyTimeFun LdIn Blocks := fst.comp (snd.comp (snd.comp snd))
def yL : PolyTimeFun LdIn Blocks := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def polysL : PolyTimeFun LdIn (List (List BitStr)) :=
  fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
def valsL : PolyTimeFun LdIn (List BitStr) :=
  snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))

def oL : PolyTimeFun LdIn Unary := fst.comp dL
def szL : PolyTimeFun LdIn Unary := fst.comp (snd.comp dL)
def jwL : PolyTimeFun LdIn Unary := fst.comp (snd.comp (snd.comp dL))
def cL : PolyTimeFun LdIn Unary := snd.comp (snd.comp (snd.comp dL))

def sliceLd (l : PolyTimeFun LdIn (List BitStr)) : PolyTimeFun LdIn (List BitStr) :=
  sliceP.comp (oL.pair (szL.pair l))

def seedLd : PolyTimeFun LdIn BitStr :=
  (headD []).comp (drop.comp ((snd.comp (snd.comp yL)).pair cL))

def isτL (t : ℕ) : PolyTimeFun LdIn Bool := ap₂ SAT.ArrayProg.eqNat τL (const t)

def dirLd : PolyTimeFun LdIn (List BitStr) :=
  ite (isτL 1) (axisDirectionProg.comp ((kL.pair (jwL.pair szL)).pair seedLd))
    (selectedDirectionProg.comp ((kL.pair (jwL.pair seedLd)).pair
      (sliceLd (fst.comp (snd.comp yL)))))

def baseLd : PolyTimeFun LdIn (List BitStr) :=
  ite (isτL 1) (axisRepresentativeProg.comp ((kL.pair (jwL.pair seedLd)).pair
      (sliceLd (fst.comp yL))))
    (ite (isτL 2) (lineRepresentativeProg.comp (kL.pair ((sliceLd (fst.comp yL)).pair dirLd)))
      (sliceLd (fst.comp yL)))

/-- `ldB`, as a program. -/
def ldBP : PolyTimeFun LdIn Bool :=
  lvpBP.comp ((kL.pair (baseLd.pair (dirLd.pair (sliceLd (fst.comp xL))))).pair
    (polysL.pair valsL))

@[simp] theorem ldBP_apply (kU : Unary) (d : Desc) (τ : ℕ) (X Y : Blocks)
    (polys : List (List BitStr)) (vals : List BitStr) :
    ldBP (kU, d, τ, X, Y, polys, vals) = ldB kU d τ X Y polys vals := by
  simp only [ldBP, comp_apply, pair_apply, lvpBP_apply, ldB, kL, polysL, valsL, fst_apply,
    snd_apply, baseLd, dirLd, PolyTimeFun.ite_apply, isτL, ap₂_apply, SAT.ArrayProg.eqNat_apply,
    const_apply, decide_eq_true_eq, τL, jwL, szL, dL, seedLd, cL, yL, xL, sliceLd, sliceP_apply,
    oL, headD_apply, drop_apply, ptMapL, dirB, selDirL, seedOf]

end Ld

/-! ## The bounded parse -/

/-- The blocks a serialized answer lists, whether or not it is well formed. -/
def rawBlocks (s : BitStr) : List BitStr := (rawList (Data.parse s)).map readBits

/-- **The bounded parse**, as a program: `(k, c, s)` to whether `s` parses to `c` blocks of `k`
bits, and the blocks. -/
def parseBP : PolyTimeFun (Unary × Unary × BitStr) (Bool × List BitStr) :=
  let d := OracleDecider.parseF.comp (snd.comp snd)
  let bs := (map readBits).comp (rawListP.comp d)
  (OracleDecider.andB (OracleDecider.eqD d (encoded.comp bs))
    (OracleDecider.andB (OracleDecider.eqD (encoded.comp (length.comp bs)) (encoded.comp (fst.comp snd)))
      (SAT.widthsProg.comp ((unaryToBin.comp fst).pair bs)))).pair bs

/-! ## The number of elements -/

/-- `cntB`, in unary, as a program. -/
def cntP : PolyTimeFun ((Unary × Unary) × PcpTy) Unary :=
  let small := (finiteFunction fun t : PcpTy => decide ((t.1 : ℕ) < 5)).comp snd
  let ty (τ : LIDT.CL.Ty) := (finiteFunction fun t : PcpTy => decide (t.2 = τ)).comp snd
  let m := fst.comp fst
  let m' := snd.comp fst
  let mul (a b : PolyTimeFun ((Unary × Unary) × PcpTy) Unary) :=
    LowDegree.DegreeArithmetic.mulUnaryProg.comp (a.pair b)
  let succ (a : PolyTimeFun ((Unary × Unary) × PcpTy) Unary) := ap₂ append a (const (unary 1))
  let dm := succ (mul m (const (unary dPcp)))
  let dm' := succ (mul m' (const (unary dPcp)))
  let m6 := ap₂ append m' (const (unary 6))
  ite small (ite (ty .point) (const (unary 1)) (ite (ty .aline) (const (unary (dPcp + 1))) dm))
    (ite (ty .point) m6 (ite (ty .aline) (mul m6 (const (unary (dPcp + 1)))) (mul m6 dm')))

@[simp] theorem cntP_apply (mU m'U : Unary) (t : PcpTy) :
    cntP ((mU, m'U), t) = unary (cntB mU.length m'U.length t) := by
  obtain ⟨i, τ⟩ := t
  by_cases hi : (i : ℕ) < 5 <;> cases τ <;>
    simp [cntP, cntB, hi, ← unary_add]
  all_goals rw [unary_add, unary_length]

/-! ## One side -/

/-- The parameters, the game check's verdict, the types, the blocks of the questions and of the
answers. -/
abbrev SideIn := (Unary × Unary × List Desc) × Bool × (ArTy × ArTy) × (Blocks × Blocks) ×
  (List BitStr × List BitStr)

section Side

def kS : PolyTimeFun SideIn Unary := fst.comp fst
def m'S : PolyTimeFun SideIn Unary := fst.comp (snd.comp fst)
def descsS : PolyTimeFun SideIn (List Desc) := snd.comp (snd.comp fst)
def chkS : PolyTimeFun SideIn Bool := fst.comp snd
def tysS : PolyTimeFun SideIn (ArTy × ArTy) := fst.comp (snd.comp snd)
def xS : PolyTimeFun SideIn Blocks := fst.comp (fst.comp (snd.comp (snd.comp snd)))
def yS : PolyTimeFun SideIn Blocks := snd.comp (fst.comp (snd.comp (snd.comp snd)))
def aS : PolyTimeFun SideIn (List BitStr) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def bS : PolyTimeFun SideIn (List BitStr) := snd.comp (snd.comp (snd.comp (snd.comp snd)))

def onTys {β : Type*} [SizedEncoding β] (f : ArTy × ArTy → β) : PolyTimeFun SideIn β :=
  (finiteFunction f).comp tysS

def eqPart : PolyTimeFun SideIn Bool :=
  let idx := onTys fun pq => (eqPlan pq.1 pq.2).getD (0, 0)
  ite (onTys fun pq => (eqPlan pq.1 pq.2).isSome)
    (ap₂ SAT.ArrayProg.eqBits ((SAT.ArrayProg.getD []).comp ((fst.comp idx).pair aS))
      ((SAT.ArrayProg.getD []).comp ((snd.comp idx).pair bS)))
    (const true)

def widthP : PolyTimeFun SideIn Unary :=
  ite (onTys fun pq => decide (pq.2.2.2 = .aline)) (const (unary (dPcp + 1)))
    (ap₂ append (LowDegree.DegreeArithmetic.mulUnaryProg.comp (m'S.pair (const (unary dPcp))))
      (const (unary 1)))

def ldPart : PolyTimeFun SideIn Bool :=
  let idx := onTys fun pq => (ldPlan pq.1 pq.2).getD (0, false)
  let polys := ite (snd.comp idx)
    (chunksProg.comp ((ap₂ append m'S (const (unary 6))).pair (widthP.pair bS)))
    (cons bS (const []))
  ite (onTys fun pq => (ldPlan pq.1 pq.2).isSome)
    (ldBP.comp (kS.pair (((SAT.ArrayProg.getD default).comp ((fst.comp idx).pair descsS)).pair
      ((onTys fun pq => tyNat pq.2.2.2).pair (xS.pair (yS.pair (polys.pair aS)))))))
    (const true)

/-- `sideB`, as a program. -/
def sideBP : PolyTimeFun SideIn Bool :=
  OracleDecider.andB (OracleDecider.andB eqPart ldPart)
    (ite (onTys fun pq => chkPlan pq.1) chkS (const true))

end Side

/-! ## The predicate -/

/-- The parameters, the two game checks' verdicts, the types, the blocks of the questions and
the answers. -/
abbrev VerdictIn := (Unary × Unary × List Desc) × (Bool × Bool) × (ArTy × ArTy) ×
  (Blocks × Blocks) × (BitStr × BitStr)

section Verdict

def parV : PolyTimeFun VerdictIn (Unary × Unary × List Desc) := fst
def chksV : PolyTimeFun VerdictIn (Bool × Bool) := fst.comp snd
def tysV : PolyTimeFun VerdictIn (ArTy × ArTy) := fst.comp (snd.comp snd)
def blocksVP : PolyTimeFun VerdictIn (Blocks × Blocks) := fst.comp (snd.comp (snd.comp snd))
def ansV : PolyTimeFun VerdictIn (BitStr × BitStr) := snd.comp (snd.comp (snd.comp snd))

/-- The parse of one answer, at the type the selector names. -/
def parseV (ty : PolyTimeFun VerdictIn ArTy) (s : PolyTimeFun VerdictIn BitStr) :
    PolyTimeFun VerdictIn (Bool × List BitStr) :=
  let m := fst.comp (snd.comp ((SAT.ArrayProg.getD default).comp ((const 0).pair
    (snd.comp (snd.comp parV)))))
  parseBP.comp ((fst.comp parV).pair
    ((cntP.comp ((m.pair (fst.comp (snd.comp parV))).pair (snd.comp ty))).pair s))

/-- **`verdictB`, as a program.** -/
def verdictP : PolyTimeFun VerdictIn Bool :=
  let pa := parseV (fst.comp tysV) (fst.comp ansV)
  let pb := parseV (snd.comp tysV) (snd.comp ansV)
  let sideIn (sw : Bool) : PolyTimeFun VerdictIn SideIn :=
    let chk := if sw then snd.comp chksV else fst.comp chksV
    let tys := if sw then (snd.comp tysV).pair (fst.comp tysV) else tysV
    let bl := if sw then (snd.comp blocksVP).pair (fst.comp blocksVP) else blocksVP
    let an := if sw then (snd.comp pb).pair (snd.comp pa) else (snd.comp pa).pair (snd.comp pb)
    parV.pair (chk.pair (tys.pair (bl.pair an)))
  let sameTy := (finiteFunction fun pq : ArTy × ArTy => decide (pq.1 = pq.2)).comp tysV
  let eqAns := ite sameTy
    (OracleDecider.eqD (encoded.comp (snd.comp pa)) (encoded.comp (snd.comp pb))) (const true)
  OracleDecider.andB (fst.comp pa) (OracleDecider.andB (fst.comp pb)
    (OracleDecider.andB (OracleDecider.andB eqAns (sideBP.comp (sideIn false)))
      (sideBP.comp (sideIn true))))

end Verdict

end MIPRE.AnswerReduction

end


