-- Prove2me | Definitions.hex_20.hex_fb.Def_MIPRE_Background_AnswerReduction_PcpSampler
-- name    : MIPRE_Background_AnswerReduction_PcpSampler
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T06:11:52.056924+00:00
-- url     : https://prove2.me/theorems/20fb1921-fe9c-4f4d-93a0-ee77dabba58d
-- title:
--   Definitions of PcpSampler: The PCP sampler as a directly answered sampler Piece AR-3d of `planning/answer-reduction.md`: the downsized PCP half of…
-- statement:
--   The definitions of the module `MIPRE.Background.AnswerReduction.PcpSampler` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The PCP sampler as a directly answered sampler. Piece AR-3d of `planning/answer-reduction.md`: the downsized PCP half of the answer-reduced sampler as a `CL.DirectSampler` (`MIPRE/Foundations/CL/ProductSamplerProg`), for a family of PCP parameters whose `m` and `m'` are powers of two (`PcpFamily`), with the effective seed selectors: the high bits of the seed (`PcpFamily.sel`), the selectors the introspection sampler uses. * The queries of the downsized presentation, in bits, are the queries of the presentation over `F_q` in Shoup bits (`toBits_eval_truncate_pcpCl`, `toBits_mapOfPrefix_pcpCl`,…
--
--   **Definitions** (27): `MIPRE.AnswerReduction.PcpFamily` (**A family of PCP parameters** whose `m` and `m'` are powers of two, `2^{jm}` and `2^{jm'}`, with `jm, jm' ≤ k`: what the effective seed…); `MIPRE.AnswerReduction.PcpFamily.cl` (The downsized PCP presentation at index `n`.); `MIPRE.AnswerReduction.PcpFamily.desc` (The description of a copy: offset, length, selector width, seed.); `MIPRE.AnswerReduction.PcpFamily.directSampler` (**The PCP sampler**, directly answered, given a routine computing its parameters.); `MIPRE.AnswerReduction.PcpFamily.pd` (**The parameters at index `n`**: `k`, `m'` and the six copies' descriptions, in unary.); `MIPRE.AnswerReduction.PcpFamily.sel` (The selector of the first five copies.); `MIPRE.AnswerReduction.PcpFamily.sel'` (The selector of the sixth copy.); `MIPRE.AnswerReduction.answerProg` (**The answer program** of the PCP sampler: the copy program on the copy the type names.); `MIPRE.AnswerReduction.assemble` (The copy program's input, read off a direct query.); `MIPRE.AnswerReduction.descP`; `MIPRE.AnswerReduction.descsP`; `MIPRE.AnswerReduction.dimProg` (The dimension program: `(2m' + 6) k` in unary.); `MIPRE.AnswerReduction.instSizedEncodingTy`; `MIPRE.AnswerReduction.jA`; `MIPRE.AnswerReduction.kP`; `MIPRE.AnswerReduction.kindA`; `MIPRE.AnswerReduction.mP`; `MIPRE.AnswerReduction.pdI`; `MIPRE.AnswerReduction.powSel` (**The effective seed selector**: the high `jw` bits of the seed, for blocks of size `sz = 2^jw`.); and -4 more.
--
--   **Embedded lemmas** (21): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `answerProg_apply`, `answer_factor`, `answer_linear`, `answer_marginal`, `desc_ge`, `desc_lt`, `dimProg_pd`, `exists_flatBits_of_toBits`, `le_lt`, `neZero_m`, ….
--
--   **Formalization Note** The bundle is the module `MIPRE.Background.AnswerReduction.PcpSampler` (`MIPRE/Background/AnswerReduction/PcpSampler.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 159 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Background/AnswerReduction/PcpSampler.lean; blueprint lem:ar-typed-sampler

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/AnswerReduction/PcpSampler.lean (definition bundle: declarations the uploaded statements rest on);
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
import Theorems.hex_7a.hex_c4.Thm_MIPRE_AnswerReduction_Pcp_bitIndex_symm
import Theorems.hex_35.hex_02.Thm_MIPRE_AnswerReduction_Pcp_exists_flatBits
import Theorems.hex_1f.hex_da.Thm_MIPRE_AnswerReduction_Pcp_regs6_eq
import Theorems.hex_a2.hex_c8.Thm_MIPRE_AnswerReduction_Pcp_regs_eq
import Theorems.hex_fb.hex_9f.Thm_MIPRE_AnswerReduction_Pcp_toBits_pcp
import Theorems.hex_c9.hex_a4.Thm_MIPRE_AnswerReduction_StageProg_copyAnswer_factor
import Theorems.hex_f8.hex_52.Thm_MIPRE_AnswerReduction_StageProg_copyAnswer_linear
import Theorems.hex_3c.hex_ad.Thm_MIPRE_AnswerReduction_StageProg_copyAnswer_marginal
import Theorems.hex_ce.hex_8c.Thm_MIPRE_AnswerReduction_StageProg_copyProg_apply
import Theorems.hex_d0.hex_19.Thm_MIPRE_AnswerReduction_pcpCl_exactlyOn
import Theorems.hex_3d.hex_23.Thm_MIPRE_CL_CLFun_eval_reindex
import Theorems.hex_83.hex_40.Thm_MIPRE_CL_CLFun_eval_truncate_downsize
import Theorems.hex_d3.hex_66.Thm_MIPRE_CL_CLFun_factorOfPrefix_downsize
import Theorems.hex_61.hex_10.Thm_MIPRE_CL_CLFun_factorOfPrefix_reindex
import Theorems.hex_8a.hex_fe.Thm_MIPRE_CL_CLFun_mapOfPrefix_downsize
import Theorems.hex_ea.hex_c4.Thm_MIPRE_CL_CLFun_mapOfPrefix_reindex
import Theorems.hex_45.hex_42.Thm_MIPRE_CL_CLFun_truncate_reindex
import Theorems.hex_51.hex_a5.Thm_MIPRE_CL_Detyping_Program_readNat_encode
import Theorems.hex_ec.hex_32.Thm_MIPRE_Introspection_SeedProgram_card_selector_fiber

/-!
# The PCP sampler as a directly answered sampler

Piece AR-3d of `planning/answer-reduction.md`: the downsized PCP half of the answer-reduced
sampler as a `CL.DirectSampler` (`MIPRE/Foundations/CL/ProductSamplerProg`), for a family of PCP
parameters whose `m` and `m'` are powers of two (`PcpFamily`), with the effective seed selectors:
the high bits of the seed (`PcpFamily.sel`), the selectors the introspection sampler uses.

* The queries of the downsized presentation, in bits, are the queries of the presentation over
  `F_q` in Shoup bits (`toBits_eval_truncate_pcpCl`, `toBits_mapOfPrefix_pcpCl`,
  `indicatorBits_factorOfPrefix_pcpCl`).
* The parameters at an index (`PcpFamily.pd`) are `k`, `m'` and the six copies' descriptions, in
  unary; a routine computes them. The answer function (`answerProg`) reads the copy and the test
  type off the type and runs the copy's program (`MIPRE/Background/AnswerReduction/StageProg`).
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL MIPRE.CL.CLFun SAT Pcp Cost Cost.PolyTimeFun StageProg CL.Detyping.Program

/-! ## The type encoding -/

/-- A test type from its number. -/
def tyOfNat : ℕ → Option LIDT.CL.Ty
  | 0 => some .point
  | 1 => some .aline
  | 2 => some .dline
  | _ => none

instance : SizedEncoding LIDT.CL.Ty where
  encode τ := encode (tyNat τ)
  decode d := (decode d : Option ℕ).bind tyOfNat
  decode_encode τ := by cases τ <;> simp [SizedEncoding.decode_encode, tyNat, tyOfNat]

/-! ## The downsized presentation in bits -/

section Bits

variable (P : PcpParams) (hk : 1 ≤ P.k) [NeZero P.m] {hm : P.m ∣ Fintype.card (Fq P hk)}
  {hm' : P.m' ∣ Fintype.card (Fq P hk)} (S : LIDT.CL.Sel (Fq P hk) P.m hm)
  (S' : LIDT.CL.Sel (Fq P hk) P.m' hm')

theorem ofBits_flatBits (v : Coord P → Fq P hk) :
    ofBits (pcpDim P * P.k) (flatBits P hk v) =
      reindexEquiv (bitIndex P P.k) (downsizeEquiv (basis P hk) v) := by
  rw [← toBits_pcp, ofBits_toBits]

theorem toBits_eval_truncate_pcpCl (t : PcpTy) (j : ℕ) (v : Coord P → Fq P hk) :
    toBits (((pcpCl P hk S S' t).truncate j).eval (ofBits _ (flatBits P hk v))) =
      flatBits P hk (((Pcp.pres P S S' t).truncate j).eval v) := by
  rw [ofBits_flatBits, pcpCl, truncate_reindex, eval_reindex, pcpBin, eval_truncate_downsize,
    toBits_pcp]

theorem toBits_mapOfPrefix_pcpCl (t : PcpTy) (j : ℕ) (u y : Coord P → Fq P hk) :
    toBits ((pcpCl P hk S S' t).mapOfPrefix j (ofBits _ (flatBits P hk u))
      (ofBits _ (flatBits P hk y))) =
      flatBits P hk ((Pcp.pres P S S' t).mapOfPrefix j u y) := by
  rw [ofBits_flatBits, ofBits_flatBits, pcpCl, mapOfPrefix_reindex, pcpBin,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, mapOfPrefix_downsize, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.restrictScalars_apply, toBits_pcp]

theorem indicatorBits_factorOfPrefix_pcpCl (t : PcpTy) (j : ℕ) (u : Coord P → Fq P hk) :
    indicatorBits ((pcpCl P hk S S' t).factorOfPrefix j (ofBits _ (flatBits P hk u))) =
      flatInd P P.k ((Pcp.pres P S S' t).factorOfPrefix j u) := by
  rw [ofBits_flatBits, pcpCl, factorOfPrefix_reindex, pcpBin, factorOfPrefix_downsize,
    indicatorBits, flatInd, List.ofFn_mul]
  congr 1
  apply List.ofFn_inj.mpr
  funext r
  rw [← List.ofFn_const]
  apply List.ofFn_inj.mpr
  funext j'
  congr 1
  rw [Finset.mem_map_equiv, bitIndex_symm, Finset.mem_product]
  simp

end Bits

/-! ## Selectors of power-of-two blocks -/

section Sel

open Introspection.SeedProgram

variable (k : ℕ) (hk : 1 ≤ k) (sz jw : ℕ) (hsz : sz = 2 ^ jw) (hjw : jw ≤ k)

include hsz hjw in
theorem pow_dvd_card : sz ∣ Fintype.card (shoupBinField k hk).carrier := by
  rw [(shoupBinField k hk).card_carrier, hsz]
  exact Nat.pow_dvd_pow 2 hjw

variable [NeZero sz]

/-- **The effective seed selector**: the high `jw` bits of the seed, for blocks of size
`sz = 2^jw`. -/
def powSel : LIDT.CL.Sel (shoupBinField k hk).carrier sz (pow_dvd_card k hk sz jw hsz hjw) :=
  LIDT.CL.Sel.ofSelector _ (fun a => Fin.cast hsz.symm (selector (shoupBinField k hk) jw hjw a))
    (by
      intro i
      rw [Finset.filter_congr (q := fun a => selector (shoupBinField k hk) jw hjw a =
          Fin.cast hsz i) (fun a _ => by simp only [Fin.ext_iff, Fin.val_cast]),
        ← Fintype.card_subtype, card_selector_fiber, (shoupBinField k hk).card_carrier, hsz,
        Nat.pow_div hjw (by norm_num)])

theorem powSel_χ (a : (shoupBinField k hk).carrier) :
    ((powSel k hk sz jw hsz hjw).χ a : ℕ) = (selector (shoupBinField k hk) jw hjw a : ℕ) := rfl

end Sel

/-! ## Families of PCP parameters -/

/-- **A family of PCP parameters** whose `m` and `m'` are powers of two, `2^{jm}` and `2^{jm'}`,
with `jm, jm' ≤ k`: what the effective seed selectors need. -/
structure PcpFamily where
  /-- The parameters at each index. -/
  par : ℕ → PcpParams
  hk : ∀ n, 1 ≤ (par n).k
  /-- `log₂ m`. -/
  jm : ℕ → ℕ
  /-- `log₂ m'`. -/
  jm' : ℕ → ℕ
  m_eq : ∀ n, (par n).m = 2 ^ jm n
  m'_eq : ∀ n, (par n).m' = 2 ^ jm' n
  jm_le : ∀ n, jm n ≤ (par n).k
  jm'_le : ∀ n, jm' n ≤ (par n).k

namespace PcpFamily

variable (F : PcpFamily) (n : ℕ)

instance neZero_m : NeZero (F.par n).m := ⟨by rw [F.m_eq]; positivity⟩

/-- The selector of the first five copies. -/
def sel : LIDT.CL.Sel (Fq (F.par n) (F.hk n)) (F.par n).m
    (pow_dvd_card _ _ _ _ (F.m_eq n) (F.jm_le n)) :=
  powSel (F.par n).k (F.hk n) (F.par n).m (F.jm n) (F.m_eq n) (F.jm_le n)

/-- The selector of the sixth copy. -/
def sel' : LIDT.CL.Sel (Fq (F.par n) (F.hk n)) (F.par n).m'
    (pow_dvd_card _ _ _ _ (F.m'_eq n) (F.jm'_le n)) :=
  powSel (F.par n).k (F.hk n) (F.par n).m' (F.jm' n) (F.m'_eq n) (F.jm'_le n)

/-- The downsized PCP presentation at index `n`. -/
def cl (t : PcpTy) : CLFun 𝔽₂ (Fin (pcpDim (F.par n) * (F.par n).k)) 3 :=
  pcpCl (F.par n) (F.hk n) (F.sel n) (F.sel' n) t

/-- The description of a copy: offset, length, selector width, seed. -/
def desc (c : Fin 6) : Desc :=
  if (c : ℕ) < 5 then (unary (c * (F.par n).m), unary (F.par n).m, unary (F.jm n), unary c)
  else (unary 0, unary (F.par n).m', unary (F.jm' n), unary c)

/-- **The parameters at index `n`**: `k`, `m'` and the six copies' descriptions, in unary. -/
def pd : Data :=
  encode ((unary (F.par n).k, unary (F.par n).m', List.ofFn (F.desc n)) :
    Unary × Unary × List Desc)

end PcpFamily

/-! ## Reading the parameters -/

/-- A list's elements' encodings. -/
def rawListP : PolyTimeFun Data (List Data) := ofEncodeEq rawList encode_rawList

theorem rawList_encode {α : Type*} [SizedEncoding α] (l : List α) :
    rawList (encode l) = l.map encode := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [encode_list_cons]; simp only [rawList, ih, List.map_cons]

/-- A unary numeral. -/
def readU : PolyTimeFun Data Unary := (map (const ())).comp rawListP

theorem readU_encode (u : Unary) : readU (encode u) = u := by
  change (rawList (encode u)).map (fun _ => ()) = u
  rw [rawList_encode, List.map_map]
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.map_cons, ih]

/-- A copy's description. -/
def readDesc : PolyTimeFun Data Desc :=
  (readU.comp treeHead).pair ((readU.comp (treeHead.comp treeTail)).pair
    ((readU.comp (treeHead.comp (treeTail.comp treeTail))).pair
      (readU.comp (treeTail.comp (treeTail.comp treeTail)))))

theorem readDesc_encode (d : Desc) : readDesc (encode d) = d := by
  obtain ⟨a, b, c, e⟩ := d
  simp only [readDesc, pair_apply, comp_apply, encode_prod, treeHead_cons, treeTail_cons,
    readU_encode]

/-! ## The answer program -/

section Answer

def pdI : PolyTimeFun DirectInput Data := fst
def tagI : PolyTimeFun DirectInput Data := fst.comp snd
def kP : PolyTimeFun DirectInput Unary := readU.comp (treeHead.comp pdI)
def mP : PolyTimeFun DirectInput Unary := readU.comp (treeHead.comp (treeTail.comp pdI))
def descsP : PolyTimeFun DirectInput (List Data) :=
  rawListP.comp (treeTail.comp (treeTail.comp pdI))
def descP : PolyTimeFun DirectInput Desc :=
  readDesc.comp ((ArrayProg.getD Data.nil).comp ((readNat.comp (treeHead.comp tagI)).pair descsP))
def τP : PolyTimeFun DirectInput ℕ := readNat.comp (treeTail.comp tagI)

def kindA : PolyTimeFun DirectInput ℕ := fst.comp (snd.comp snd)
def jA : PolyTimeFun DirectInput ℕ := fst.comp (snd.comp (snd.comp snd))
def uA : PolyTimeFun DirectInput BitStr := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def yA : PolyTimeFun DirectInput BitStr := snd.comp (snd.comp (snd.comp (snd.comp snd)))

/-- The copy program's input, read off a direct query. -/
def assemble : PolyTimeFun DirectInput Input :=
  kP.pair (descP.pair (τP.pair (mP.pair (kindA.pair (jA.pair (uA.pair yA))))))

/-- **The answer program** of the PCP sampler: the copy program on the copy the type names. -/
def answerProg : PolyTimeFun DirectInput BitStr := copyProg.comp assemble

/-- The dimension program: `(2m' + 6) k` in unary. -/
def dimProg : PolyTimeFun Data Unary :=
  LowDegree.DegreeArithmetic.mulUnaryProg.comp
    ((ap₂ append (readU.comp (treeHead.comp treeTail)) (ap₂ append
      (readU.comp (treeHead.comp treeTail)) (const (unary 6)))).pair (readU.comp treeHead))

end Answer

namespace PcpFamily

variable (F : PcpFamily) (n : ℕ)

theorem answerProg_apply (t : PcpTy) (kind j : ℕ) (u y : BitStr) :
    answerProg (F.pd n, encode t, kind, j, u, y) =
      copyAnswer (unary (F.par n).k) (F.desc n t.1) (tyNat t.2) (unary (F.par n).m') kind j u y := by
  obtain ⟨i, τ⟩ := t
  rw [answerProg, comp_apply, ← copyProg_apply]
  congr 1
  have hi : readNat (encode i) = (i : ℕ) := readNat_encode (i : ℕ)
  have hτ : readNat (encode τ) = tyNat τ := readNat_encode (tyNat τ)
  simp only [assemble, pair_apply, kP, mP, descP, descsP, τP, pdI, tagI, kindA, jA, uA, yA,
    comp_apply, fst_apply, snd_apply, pd, encode_prod, treeHead_cons, treeTail_cons,
    readU_encode, ArrayProg.getD_apply, hi, hτ]
  simp only [rawListP, ofEncodeEq_apply, rawList_encode, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_ofFn, i.isLt, dif_pos, Fin.eta, Option.map_some,
    Option.getD_some, readDesc_encode]

theorem dimProg_pd : (dimProg (F.pd n)).length = pcpDim (F.par n) * (F.par n).k := by
  simp only [dimProg, comp_apply, pair_apply, ap₂_apply, append_apply, const_apply, pd,
    encode_prod, treeHead_cons, treeTail_cons, readU_encode,
    LowDegree.DegreeArithmetic.mulUnaryProg_apply, length_unary, List.length_append, pcpDim]

theorem le_lt (t : PcpTy) (h : (t.1 : ℕ) < 5) :
    (t.1 : ℕ) * (F.par n).m + (F.par n).m ≤ (F.par n).m' := regs_le (F.par n) ⟨t.1, h⟩

theorem pres_lt (t : PcpTy) (h : (t.1 : ℕ) < 5) :
    Pcp.pres (F.par n) (F.sel n) (F.sel' n) t =
      (regsAt (F.par n) (t.1 * (F.par n).m) (F.par n).m t.1 (F.le_lt n t h)).pres (F.sel n) t.2 := by
  unfold Pcp.pres
  rw [dif_pos h, regs_eq]
  rfl

theorem pres_ge (t : PcpTy) (h : ¬ (t.1 : ℕ) < 5) :
    Pcp.pres (F.par n) (F.sel n) (F.sel' n) t =
      (regsAt (F.par n) 0 (F.par n).m' t.1 (by simp)).pres (F.sel' n) t.2 := by
  unfold Pcp.pres
  rw [dif_neg h, regs6_eq]
  have h5 : t.1 = 5 := Fin.ext (by have := t.1.isLt; simp; omega)
  rw [h5]

theorem desc_lt (c : Fin 6) (h : (c : ℕ) < 5) :
    F.desc n c = (unary (c * (F.par n).m), unary (F.par n).m, unary (F.jm n), unary c) := by
  simp [desc, h]

theorem desc_ge (c : Fin 6) (h : ¬ (c : ℕ) < 5) :
    F.desc n c = (unary 0, unary (F.par n).m', unary (F.jm' n), unary c) := by
  simp [desc, h]

/-- **The marginals**, by the copy the type names. -/
theorem answer_marginal (t : PcpTy) {j : ℕ} (hj : 1 ≤ j) (v : Coord (F.par n) → Fq (F.par n) (F.hk n)) :
    answerProg (F.pd n, encode t, 1, j, flatBits (F.par n) (F.hk n) v, []) =
      flatBits (F.par n) (F.hk n)
        (((Pcp.pres (F.par n) (F.sel n) (F.sel' n) t).truncate j).eval v) := by
  rw [answerProg_apply]
  by_cases h : (t.1 : ℕ) < 5
  · rw [F.pres_lt n t h, F.desc_lt n t.1 h]
    exact copyAnswer_marginal (F.hk n) _ _ _ t.1 (F.sel n) (F.jm_le n)
      (powSel_χ _ _ _ _ _ _) (F.par n) _ t.2 hj v []
  · rw [F.pres_ge n t h, F.desc_ge n t.1 h]
    exact copyAnswer_marginal (F.hk n) _ _ _ t.1 (F.sel' n) (F.jm'_le n)
      (powSel_χ _ _ _ _ _ _) (F.par n) _ t.2 hj v []

/-- **The stage maps**, by the copy the type names. -/
theorem answer_linear (t : PcpTy) {j : ℕ} (hj : 1 ≤ j)
    (u y : Coord (F.par n) → Fq (F.par n) (F.hk n)) :
    answerProg (F.pd n, encode t, 2, j, flatBits (F.par n) (F.hk n) u,
        flatBits (F.par n) (F.hk n) y) =
      flatBits (F.par n) (F.hk n)
        ((Pcp.pres (F.par n) (F.sel n) (F.sel' n) t).mapOfPrefix (j - 1) u y) := by
  rw [answerProg_apply]
  by_cases h : (t.1 : ℕ) < 5
  · rw [F.pres_lt n t h, F.desc_lt n t.1 h]
    exact copyAnswer_linear (F.hk n) _ _ _ t.1 (F.sel n) (F.jm_le n)
      (powSel_χ _ _ _ _ _ _) (F.par n) _ t.2 hj u y
  · rw [F.pres_ge n t h, F.desc_ge n t.1 h]
    exact copyAnswer_linear (F.hk n) _ _ _ t.1 (F.sel' n) (F.jm'_le n)
      (powSel_χ _ _ _ _ _ _) (F.par n) _ t.2 hj u y

/-- **The factor spaces**, by the copy the type names. -/
theorem answer_factor (t : PcpTy) {j : ℕ} (hj : 1 ≤ j) (u : Coord (F.par n) → Fq (F.par n) (F.hk n)) :
    answerProg (F.pd n, encode t, 3, j, flatBits (F.par n) (F.hk n) u, []) =
      flatInd (F.par n) (F.par n).k
        ((Pcp.pres (F.par n) (F.sel n) (F.sel' n) t).factorOfPrefix (j - 1) u) := by
  rw [answerProg_apply]
  by_cases h : (t.1 : ℕ) < 5
  · rw [F.pres_lt n t h, F.desc_lt n t.1 h]
    exact copyAnswer_factor (F.hk n) _ _ _ t.1 (F.sel n) (F.jm_le n)
      (powSel_χ _ _ _ _ _ _) (F.par n) _ t.2 hj u []
  · rw [F.pres_ge n t h, F.desc_ge n t.1 h]
    exact copyAnswer_factor (F.hk n) _ _ _ t.1 (F.sel' n) (F.jm'_le n)
      (powSel_χ _ _ _ _ _ _) (F.par n) _ t.2 hj u []

theorem exists_flatBits_of_toBits {j : ℕ} (t : PcpTy)
    (x : Fin (pcpDim (F.par n) * (F.par n).k) → 𝔽₂) :
    ∃ u, toBits (((F.cl n t).truncate j).eval x) = flatBits (F.par n) (F.hk n) u :=
  exists_flatBits (F.par n) (F.hk n) (length_toBits _)

/-- **The PCP sampler**, directly answered, given a routine computing its parameters. -/
def directSampler (pp : Prog) (hpp : pp.WellScoped 1)
    (hruns : ∀ n, ∃ t, pp.Runs (encode n) (F.pd n) t) : DirectSampler 3 PcpTy where
  parProg := pp
  parProg_closed := hpp
  pd := F.pd
  parProg_runs := hruns
  dim n := pcpDim (F.par n) * (F.par n).k
  cl := F.cl
  cl_exactlyOn n t := pcpCl_exactlyOn _ _ _ _ t
  dimProg := dimProg
  dimProg_eq := F.dimProg_pd
  answer := answerProg
  answer_marginal n t j z hj hz := by
    obtain ⟨v, rfl⟩ := exists_flatBits (F.par n) (F.hk n) hz
    rw [F.answer_marginal n t hj v]
    exact (toBits_eval_truncate_pcpCl _ _ _ _ t j v).symm
  answer_linear n t j u y hj hu hy := by
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨u', hu'⟩ := F.exists_flatBits_of_toBits n (j := j - 1) t x
    obtain ⟨y', rfl⟩ := exists_flatBits (F.par n) (F.hk n) hy
    rw [hu', F.answer_linear n t hj u' y']
    exact (toBits_mapOfPrefix_pcpCl _ _ _ _ t (j - 1) u' y').symm
  answer_factor n t j u hj hu := by
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨u', hu'⟩ := F.exists_flatBits_of_toBits n (j := j - 1) t x
    rw [hu', F.answer_factor n t hj u']
    exact (indicatorBits_factorOfPrefix_pcpCl _ _ _ _ t (j - 1) u').symm

end PcpFamily

end MIPRE.AnswerReduction

end


