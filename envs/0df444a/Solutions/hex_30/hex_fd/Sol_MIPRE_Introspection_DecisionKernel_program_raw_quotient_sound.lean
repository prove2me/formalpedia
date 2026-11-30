-- Prove2me | solution 1 for MIPRE.Introspection.DecisionKernel.program_raw_quotient_sound
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T07:45:33.612991+00:00
-- url     : https://prove2.me/submissions/37911243-1e68-4a18-b548-b1c80a6770a5

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/Introspection/DecisionKernelAuxiliary.lean (solution of MIPRE.Introspection.DecisionKernel.program_raw_quotient_sound);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import Mathlib.Data.Matrix.Basic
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
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Fin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_d9.hex_5d.Def_MIPRE_Background_LIDT_Game
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_a4.hex_49.Def_MIPRE_Background_LIDT_CLGame
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_fb.hex_7b.Def_MIPRE_Foundations_SAT_Cnf
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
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
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_dd.hex_51.Def_MIPRE_Foundations_PerfectStrategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_26.hex_fb.Def_MIPRE_Foundations_CrossConsistency_B
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_8b.hex_2e.Def_MIPRE_Foundations_Expanded
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
import Definitions.hex_19.hex_15.Def_MIPRE_Foundations_Weyl
import Definitions.hex_20.hex_9a.Def_MIPRE_Foundations_Parseval
import Definitions.hex_c6.hex_1c.Def_MIPRE_Foundations_Linearity
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_a6.hex_42.Def_MIPRE_Foundations_Pasting
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_98.hex_c7.Def_MIPRE_Foundations_RegisterReindex
import Definitions.hex_eb.hex_bf.Def_MIPRE_Foundations_RegisterReindex_B
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_4f.hex_e0.Def_MIPRE_Foundations_CL_Downsize
import Definitions.hex_a2.hex_39.Def_MIPRE_Foundations_CL_TypedSampler
import Definitions.hex_91.hex_32.Def_MIPRE_Foundations_LowDegree_BinaryRepresentation
import Definitions.hex_c4.hex_67.Def_MIPRE_Foundations_LowDegree_BinaryPolynomial
import Definitions.hex_b7.hex_4a.Def_MIPRE_Foundations_LowDegree_BinaryConstants
import Definitions.hex_c8.hex_52.Def_MIPRE_Foundations_LowDegree_BinaryPower
import Definitions.hex_22.hex_19.Def_MIPRE_Foundations_LowDegree_BinaryTrace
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
import Definitions.hex_44.hex_c2.Def_MIPRE_Foundations_LowDegree_BinaryEchelon_B
import Definitions.hex_f3.hex_94.Def_MIPRE_Foundations_LowDegree_BinaryBasis
import Definitions.hex_eb.hex_d0.Def_MIPRE_Foundations_LowDegree_BinarySolve
import Definitions.hex_c6.hex_ba.Def_MIPRE_Foundations_LowDegree_BinarySolve_B
import Definitions.hex_87.hex_38.Def_MIPRE_Foundations_LowDegree_BinaryMatrixSolve
import Definitions.hex_d3.hex_19.Def_MIPRE_Foundations_LowDegree_BinaryMatrixSolve_B
import Definitions.hex_78.hex_12.Def_MIPRE_Foundations_LowDegree_BinaryMatrixInverse
import Definitions.hex_80.hex_ad.Def_MIPRE_Foundations_LowDegree_SelfDualize
import Definitions.hex_a6.hex_10.Def_MIPRE_Foundations_LowDegree_BinarySquareRoot
import Definitions.hex_15.hex_3f.Def_MIPRE_Foundations_LowDegree_BinaryCirculant
import Definitions.hex_6f.hex_d0.Def_MIPRE_Foundations_Cost_Iterates
import Definitions.hex_18.hex_da.Def_MIPRE_Foundations_LowDegree_BinaryCirculantProg
import Definitions.hex_9f.hex_77.Def_MIPRE_Foundations_LowDegree_BinaryCirculantProg_B
import Definitions.hex_86.hex_a7.Def_MIPRE_Foundations_LowDegree_BinaryKernel
import Definitions.hex_45.hex_c6.Def_MIPRE_Foundations_LowDegree_BinaryGroupAlgebra
import Definitions.hex_7c.hex_db.Def_MIPRE_Foundations_LowDegree_BinaryGroupAlgebra_B
import Definitions.hex_03.hex_a4.Def_MIPRE_Foundations_LowDegree_FiniteReducedComponents
import Definitions.hex_fa.hex_aa.Def_MIPRE_Foundations_LowDegree_IdempotentSplit
import Definitions.hex_a8.hex_c7.Def_MIPRE_Foundations_LowDegree_BinaryComponents
import Definitions.hex_97.hex_1e.Def_MIPRE_Foundations_LowDegree_BinaryComponents_B
import Definitions.hex_0a.hex_ab.Def_MIPRE_Foundations_LowDegree_BinaryComponentsProg
import Definitions.hex_23.hex_15.Def_MIPRE_Foundations_LowDegree_BinaryComponentsProg_B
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
import Definitions.hex_72.hex_21.Def_MIPRE_Foundations_SAT_FieldTrace_B
import Definitions.hex_08.hex_8a.Def_MIPRE_Foundations_SAT_FieldCoordinates
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_f1.hex_61.Def_MIPRE_Foundations_Introspection_SeedSelectorProg
import Definitions.hex_8a.hex_88.Def_MIPRE_Foundations_SAT_TraceGram
import Definitions.hex_c8.hex_aa.Def_MIPRE_Foundations_LowDegree_SelfDual
import Definitions.hex_09.hex_65.Def_MIPRE_Foundations_LowDegree_NormalBasis
import Definitions.hex_15.hex_96.Def_MIPRE_Foundations_SAT_NormalGram
import Definitions.hex_1f.hex_12.Def_MIPRE_Foundations_SAT_FrobeniusAction
import Definitions.hex_97.hex_f0.Def_MIPRE_Foundations_SAT_NormalElement
import Definitions.hex_33.hex_b4.Def_MIPRE_Foundations_SAT_FrobeniusMatrix
import Definitions.hex_84.hex_78.Def_MIPRE_Foundations_SAT_FrobeniusActionProg
import Definitions.hex_1b.hex_5d.Def_MIPRE_Foundations_LowDegree_BinaryFold
import Definitions.hex_ba.hex_09.Def_MIPRE_Foundations_SAT_NormalElementProg
import Definitions.hex_15.hex_d2.Def_MIPRE_Foundations_SAT_NormalElementProg_B
import Definitions.hex_d8.hex_d2.Def_MIPRE_Foundations_LowDegree_BinaryInverse
import Definitions.hex_0a.hex_9e.Def_MIPRE_Foundations_Introspection_LineRepresentativeProg
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_fe.hex_4b.Def_MIPRE_Foundations_Introspection_SeededLineProg
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_83.hex_82.Def_MIPRE_Foundations_CL_DetypingProgFinite
import Definitions.hex_aa.hex_18.Def_MIPRE_Foundations_CL_DetypingProgParse
import Definitions.hex_fc.hex_c9.Def_MIPRE_Foundations_SAT_BasisTransport
import Definitions.hex_39.hex_61.Def_MIPRE_Foundations_SAT_EffectiveSelfDual
import Definitions.hex_c6.hex_40.Def_MIPRE_Foundations_SAT_EffectiveNormalBasis
import Definitions.hex_96.hex_e9.Def_MIPRE_Foundations_Introspection_BasisProg
import Definitions.hex_64.hex_8f.Def_MIPRE_Foundations_Introspection_BinaryBlockProg
import Definitions.hex_d7.hex_83.Def_MIPRE_Foundations_Introspection_BinaryBlockProg_B
import Definitions.hex_f4.hex_a8.Def_MIPRE_Background_LIDT_Adapter_Geometry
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
import Definitions.hex_f5.hex_96.Def_MIPRE_Foundations_Cost_FiniteEncoding
import Definitions.hex_bf.hex_9e.Def_MIPRE_Foundations_Introspection_FieldPolynomialProg
import Definitions.hex_9c.hex_e3.Def_MIPRE_Foundations_Introspection_FieldLineCheckProg
import Definitions.hex_a8.hex_5f.Def_MIPRE_Foundations_Introspection_PauliStageProg
import Definitions.hex_07.hex_7a.Def_MIPRE_Foundations_Introspection_PauliStageProg_B
import Definitions.hex_80.hex_09.Def_MIPRE_Foundations_Introspection_FieldQuestionProg
import Definitions.hex_4c.hex_88.Def_MIPRE_Foundations_Cost_SizeProgram
import Definitions.hex_a5.hex_a2.Def_MIPRE_Foundations_SAT_PcpFormat
import Definitions.hex_5d.hex_aa.Def_MIPRE_Foundations_Cost_FiniteChoice
import Definitions.hex_8f.hex_7f.Def_MIPRE_Foundations_Halting_Lists_B
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_5d.hex_bf.Def_MIPRE_Foundations_Halting_Arith_B
import Definitions.hex_4f.hex_d9.Def_MIPRE_Foundations_Repeat_Prims
import Definitions.hex_e0.hex_49.Def_MIPRE_Foundations_CL_Repeat
import Definitions.hex_7f.hex_2c.Def_MIPRE_Foundations_Repeat_Bits
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_33.hex_a5.Def_MIPRE_Foundations_Pipeline_Budget
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_CL_DetypingProgQueries
import Definitions.hex_37.hex_30.Def_MIPRE_Foundations_CL_DetypingProgSampler
import Definitions.hex_fb.hex_40.Def_MIPRE_Foundations_CL_DetypingProgCost
import Definitions.hex_6a.hex_53.Def_MIPRE_Foundations_CL_DetypingDeciderRoute
import Definitions.hex_b9.hex_e1.Def_MIPRE_Foundations_CL_DetypingDeciderProg
import Definitions.hex_6b.hex_a9.Def_MIPRE_Foundations_CL_DetypingClock
import Definitions.hex_2c.hex_01.Def_MIPRE_Foundations_Pipeline_Introspection
import Definitions.hex_2a.hex_a3.Def_MIPRE_Foundations_Halting_PolyBounded
import Definitions.hex_aa.hex_28.Def_MIPRE_Foundations_Introspection_ClockArithmetic
import Definitions.hex_28.hex_a4.Def_MIPRE_Foundations_Introspection_ParserBits
import Definitions.hex_dd.hex_7b.Def_MIPRE_Foundations_Introspection_ParserAnswers
import Definitions.hex_30.hex_bf.Def_MIPRE_Foundations_Introspection_DynamicParserSlice
import Definitions.hex_73.hex_f7.Def_MIPRE_Foundations_Introspection_DynamicParser
import Definitions.hex_e7.hex_9c.Def_MIPRE_Foundations_Introspection_SourceCompilerParams
import Definitions.hex_8f.hex_ad.Def_MIPRE_Foundations_Introspection_PauliSamplerParams
import Definitions.hex_98.hex_8a.Def_MIPRE_Foundations_Introspection_Clock
import Definitions.hex_01.hex_26.Def_MIPRE_Foundations_Introspection_ClockCost
import Definitions.hex_ff.hex_5a.Def_MIPRE_Foundations_Introspection_ClockSimulation
import Definitions.hex_ff.hex_bc.Def_MIPRE_Foundations_Introspection_ClockCompiler
import Definitions.hex_67.hex_12.Def_MIPRE_Foundations_Introspection_ClockSimulationCost
import Definitions.hex_c4.hex_64.Def_MIPRE_Foundations_Introspection_SourceCompilerParamsCost
import Definitions.hex_b6.hex_ae.Def_MIPRE_Foundations_Introspection_PauliSamplerParamsCost
import Definitions.hex_d4.hex_d4.Def_MIPRE_Foundations_Introspection_SourceCompilerGuard
import Definitions.hex_ee.hex_65.Def_MIPRE_Foundations_Introspection_ParserGuard
import Definitions.hex_b4.hex_28.Def_MIPRE_Foundations_Introspection_SourceCompiler
import Definitions.hex_30.hex_54.Def_MIPRE_Foundations_Introspection_SourceCompilerCost
import Definitions.hex_d0.hex_85.Def_MIPRE_Foundations_Introspection_DecisionPreparation
import Definitions.hex_31.hex_23.Def_MIPRE_LCS_Basic
import Definitions.hex_3c.hex_05.Def_MIPRE_LCS_Common
import Definitions.hex_bb.hex_08.Def_MIPRE_LCS_Measurement
import Definitions.hex_72.hex_95.Def_MIPRE_LCS_Observable
import Definitions.hex_79.hex_ba.Def_MIPRE_LCS_Strategy_ObservableToProjector
import Definitions.hex_0a.hex_36.Def_MIPRE_LCS_NonlocalGame
import Definitions.hex_f4.hex_df.Def_MIPRE_LCS_Pauli
import Definitions.hex_63.hex_d1.Def_MIPRE_LCS_MagicSquare_Strategy
import Definitions.hex_07.hex_e6.Def_MIPRE_LCS_MagicSquare_Game
import Definitions.hex_56.hex_5a.Def_MIPRE_Background_QLD_Game
import Definitions.hex_18.hex_bc.Def_MIPRE_Background_QLD_CLPresentation
import Definitions.hex_00.hex_6c.Def_MIPRE_Background_QLD_CLBinary
import Definitions.hex_2d.hex_22.Def_MIPRE_Background_QLD_CLExplicitSeed
import Definitions.hex_e3.hex_2e.Def_MIPRE_Background_QLD_PauliStagePrograms
import Definitions.hex_fe.hex_32.Def_MIPRE_Background_QLD_TypeEncoding
import Definitions.hex_80.hex_da.Def_MIPRE_Foundations_Introspection_FieldAnswerParserProg
import Definitions.hex_94.hex_f0.Def_MIPRE_Background_QLD_PauliAnswerPrograms
import Definitions.hex_9d.hex_10.Def_MIPRE_Foundations_Introspection_FieldIndicatorProg
import Definitions.hex_76.hex_05.Def_MIPRE_Foundations_Introspection_FieldTableProg
import Definitions.hex_93.hex_31.Def_MIPRE_Background_QLD_PauliAnswerCoding
import Definitions.hex_05.hex_c3.Def_MIPRE_Background_QLD_PauliBranchPrograms
import Definitions.hex_e0.hex_0a.Def_MIPRE_Foundations_Introspection_FieldGammaProg
import Definitions.hex_e8.hex_58.Def_MIPRE_Background_QLD_PauliArithmeticPrograms
import Definitions.hex_5c.hex_be.Def_MIPRE_Background_QLD_PauliBooleanPrograms
import Definitions.hex_5c.hex_f6.Def_MIPRE_Background_QLD_BinaryBlocks
import Definitions.hex_52.hex_75.Def_MIPRE_Foundations_Introspection_PauliRowsProg
import Definitions.hex_60.hex_e0.Def_MIPRE_Background_QLD_PauliBinaryPrograms
import Definitions.hex_67.hex_b1.Def_MIPRE_Background_QLD_PauliBooleanCorrect
import Definitions.hex_40.hex_58.Def_MIPRE_Background_QLD_PauliBooleanSymmetry
import Definitions.hex_c1.hex_03.Def_MIPRE_Background_QLD_PauliBooleanDispatch
import Definitions.hex_eb.hex_17.Def_MIPRE_Background_QLD_PauliAnswerRoundtrip
import Definitions.hex_2f.hex_4a.Def_MIPRE_Foundations_WeylEPR
import Definitions.hex_09.hex_f7.Def_MIPRE_Foundations_WeylBinary
import Definitions.hex_09.hex_ef.Def_MIPRE_Background_QLD_PauliFullAnswerPrograms
import Definitions.hex_25.hex_33.Def_MIPRE_Background_QLD_PauliFullAnswerCorrect
import Definitions.hex_98.hex_33.Def_MIPRE_Background_QLD_PauliBinaryInterface
import Definitions.hex_9a.hex_ac.Def_MIPRE_Foundations_Introspection_Types
import Definitions.hex_07.hex_59.Def_MIPRE_Foundations_Introspection_SamplingPrefix
import Definitions.hex_3b.hex_f7.Def_MIPRE_Foundations_Introspection_TwirlDistance
import Definitions.hex_c3.hex_dc.Def_MIPRE_Foundations_Introspection_LinearMeasurement
import Definitions.hex_a9.hex_84.Def_MIPRE_Foundations_Introspection_CommutatorParseval
import Definitions.hex_8c.hex_83.Def_MIPRE_Foundations_Introspection_BlockTwirl
import Definitions.hex_96.hex_68.Def_MIPRE_Foundations_Introspection_BlockPOVM
import Definitions.hex_c9.hex_dd.Def_MIPRE_Foundations_Introspection_EPR
import Definitions.hex_d3.hex_09.Def_MIPRE_Foundations_Introspection_BlockRetention
import Definitions.hex_fc.hex_53.Def_MIPRE_Foundations_Introspection_PauliMixing
import Definitions.hex_df.hex_2a.Def_MIPRE_Foundations_Introspection_RegisterTransport
import Definitions.hex_9e.hex_b8.Def_MIPRE_Foundations_Introspection_RegisterEPR
import Definitions.hex_d7.hex_eb.Def_MIPRE_Foundations_Introspection_RegisterMixing
import Definitions.hex_b1.hex_fc.Def_MIPRE_Foundations_Introspection_RegisterCoordinates
import Definitions.hex_a1.hex_30.Def_MIPRE_Foundations_Introspection_AuxiliaryChecks
import Definitions.hex_c1.hex_77.Def_MIPRE_Foundations_Introspection_TypedPredicate
import Definitions.hex_88.hex_10.Def_MIPRE_Foundations_Introspection_AuxiliaryReadProgram
import Definitions.hex_6c.hex_74.Def_MIPRE_Background_Introspection_DecisionKernelInput
import Definitions.hex_79.hex_5e.Def_MIPRE_Foundations_Introspection_ClockedQueryProgram
import Definitions.hex_10.hex_e5.Def_MIPRE_Foundations_Introspection_AuxiliarySamplingProgram
import Definitions.hex_ee.hex_c9.Def_MIPRE_Foundations_Introspection_Readout
import Definitions.hex_34.hex_51.Def_MIPRE_Foundations_Introspection_FinalExtraction
import Definitions.hex_24.hex_34.Def_MIPRE_Foundations_Introspection_TypeGraph
import Definitions.hex_e2.hex_cd.Def_MIPRE_Foundations_Introspection_HonestCore
import Definitions.hex_ec.hex_9a.Def_MIPRE_Foundations_Introspection_SourcePadding
import Definitions.hex_78.hex_f8.Def_MIPRE_Foundations_Introspection_AuxiliaryRegisterBits
import Definitions.hex_b9.hex_64.Def_MIPRE_Foundations_Introspection_AuxiliarySamplingCorrect
import Definitions.hex_c9.hex_5f.Def_MIPRE_Foundations_Introspection_ClockedSourceChecks
import Definitions.hex_72.hex_08.Def_MIPRE_Foundations_Introspection_ConditionalNormalizer
import Definitions.hex_9f.hex_0a.Def_MIPRE_Foundations_Introspection_HonestFirstHide
import Definitions.hex_49.hex_61.Def_MIPRE_Foundations_Introspection_HonestAdaptive
import Definitions.hex_1e.hex_9b.Def_MIPRE_Foundations_Introspection_HonestRead
import Definitions.hex_92.hex_c7.Def_MIPRE_Foundations_Introspection_HonestXCoordinates
import Definitions.hex_34.hex_d5.Def_MIPRE_Foundations_Introspection_HonestHidingStep
import Definitions.hex_9c.hex_6e.Def_MIPRE_Foundations_Introspection_HonestHiding
import Definitions.hex_56.hex_31.Def_MIPRE_Foundations_Introspection_HonestLabelSupport
import Definitions.hex_1b.hex_eb.Def_MIPRE_Foundations_Introspection_TypedPresentation
import Definitions.hex_d1.hex_59.Def_MIPRE_Foundations_Introspection_TypedEstimates
import Definitions.hex_3d.hex_9f.Def_MIPRE_Foundations_Introspection_HidingRigidity
import Definitions.hex_30.hex_7a.Def_MIPRE_Foundations_Introspection_HonestHidingChecks
import Definitions.hex_c0.hex_ee.Def_MIPRE_Foundations_Introspection_HonestHidingAcceptance
import Definitions.hex_89.hex_84.Def_MIPRE_Foundations_Introspection_HidingMaps
import Definitions.hex_3e.hex_f1.Def_MIPRE_Foundations_Introspection_ConditionalNormalizerIdeal
import Definitions.hex_e7.hex_72.Def_MIPRE_Foundations_Introspection_AdaptivePrefixFactor
import Definitions.hex_f0.hex_9e.Def_MIPRE_Foundations_Introspection_TypedPrefixChain
import Definitions.hex_d4.hex_77.Def_MIPRE_Foundations_Introspection_ReadChainMaps
import Definitions.hex_fc.hex_5c.Def_MIPRE_Foundations_Introspection_AdaptiveResidual
import Definitions.hex_dd.hex_e8.Def_MIPRE_Foundations_Introspection_AuxiliaryPrefixSolve
import Definitions.hex_0a.hex_af.Def_MIPRE_Foundations_Introspection_AuxiliaryMaskProgram
import Definitions.hex_0e.hex_81.Def_MIPRE_Foundations_Introspection_AuxiliaryCanonicalProgram
import Definitions.hex_1c.hex_a5.Def_MIPRE_Foundations_Introspection_AuxiliaryDualProgram
import Definitions.hex_9a.hex_a1.Def_MIPRE_Foundations_Introspection_AuxiliaryDualKernel
import Definitions.hex_21.hex_ec.Def_MIPRE_Foundations_Introspection_AuxiliaryQuotientProgram
import Definitions.hex_5a.hex_6f.Def_MIPRE_Foundations_Introspection_AuxiliaryDualDecode
import Definitions.hex_f7.hex_94.Def_MIPRE_Foundations_Introspection_AuxiliaryQuotientChecks
import Definitions.hex_ac.hex_4b.Def_MIPRE_Foundations_Introspection_AuxiliaryHidingCoreProgram
import Definitions.hex_b6.hex_ca.Def_MIPRE_Foundations_Introspection_AuxiliarySourceQueries
import Definitions.hex_6e.hex_4b.Def_MIPRE_Foundations_Introspection_AuxiliaryScanStage
import Definitions.hex_b0.hex_b5.Def_MIPRE_Foundations_Introspection_AuxiliaryScanProgram
import Definitions.hex_8d.hex_99.Def_MIPRE_Foundations_Introspection_AuxiliaryScanCorrect
import Definitions.hex_1c.hex_32.Def_MIPRE_Foundations_Introspection_AuxiliaryRegisterProgram
import Definitions.hex_3a.hex_61.Def_MIPRE_Foundations_Introspection_AuxiliaryHidingNextProgram
import Definitions.hex_07.hex_bc.Def_MIPRE_Foundations_Introspection_AuxiliaryHidingBoundaryProgram
import Definitions.hex_b4.hex_06.Def_MIPRE_Foundations_Introspection_SourcePaddingQueries
import Definitions.hex_38.hex_4c.Def_MIPRE_Foundations_Introspection_SourcePaddingQueryProg
import Definitions.hex_5b.hex_b9.Def_MIPRE_Foundations_Introspection_AuxiliaryDecisionProgram
import Definitions.hex_ba.hex_78.Def_MIPRE_Foundations_Introspection_SourcePaddingQueryCorrect
import Definitions.hex_71.hex_51.Def_MIPRE_Foundations_Introspection_PrefixGuard
import Definitions.hex_3c.hex_77.Def_MIPRE_Foundations_Introspection_AuxiliaryPrefixGuardProgram
import Definitions.hex_34.hex_ac.Def_MIPRE_Foundations_Introspection_GuardedAuxiliaryProgram
import Definitions.hex_fd.hex_54.Def_MIPRE_Background_Introspection_DecisionKernel
import Definitions.hex_99.hex_c8.Def_MIPRE_Foundations_Introspection_AuxiliaryDecisionCorrect
import Definitions.hex_91.hex_d3.Def_MIPRE_Background_Introspection_DecisionKernelCanonical
import Definitions.hex_39.hex_22.Def_MIPRE_Foundations_Introspection_TypedQuotientPredicate
import Definitions.hex_a3.hex_ea.Def_MIPRE_Foundations_Introspection_AuxiliaryAnswerCoding
import Definitions.hex_16.hex_fa.Def_MIPRE_Foundations_Introspection_AuxiliaryDecisionSoundness
import Definitions.hex_06.hex_dc.Def_MIPRE_Foundations_Introspection_ParsedPauliTransport
import Definitions.hex_01.hex_ce.Def_MIPRE_Foundations_Introspection_BoundedAnswerCoding
import Definitions.hex_7c.hex_42.Def_MIPRE_Background_Introspection_DecisionKernelAnswers
import Definitions.hex_40.hex_63.Def_MIPRE_Background_Introspection_DecisionKernelAuxiliary
import Theorems.hex_51.hex_a5.Thm_MIPRE_CL_Detyping_Program_readNat_encode
import Theorems.hex_28.hex_dc.Thm_MIPRE_CL_Detyping_toBits_zero
import Theorems.hex_ac.hex_fb.Thm_MIPRE_Introspection_AuxiliaryDecision_check_raw_sound
import Theorems.hex_32.hex_f0.Thm_MIPRE_Introspection_AuxiliaryDecision_guarded_iff
import Theorems.hex_28.hex_ee.Thm_MIPRE_Introspection_AuxiliaryProgram_equal_iff
import Theorems.hex_76.hex_ec.Thm_MIPRE_Introspection_DecisionKernel_program_auxiliary_facts
import Theorems.hex_df.hex_cc.Thm_MIPRE_Introspection_SourceCompiler_bounded_dimensionResult
import Theorems.hex_8d.hex_1c.Thm_MIPRE_LowDegree_BinaryLinear_groupComponentsProg_correct
import Theorems.hex_35.hex_ce.Thm_MIPRE_LowDegree_BinaryLinear_inverseRootMatrixProg_correct
import Theorems.hex_52.hex_33.Thm_MIPRE_LowDegree_BinaryLinear_mulBits_matrixBits
import Theorems.hex_f9.hex_30.Thm_MIPRE_LowDegree_BinaryLinear_transposeBits_matrixBits
import Theorems.hex_d9.hex_9d.Thm_MIPRE_LowDegree_BinaryLinear_xorBits_vectorBits
import Theorems.hex_49.hex_5b.Thm_MIPRE_QLD_PauliAnswerProgram_answerRows_decodeRows
import Theorems.hex_5a.hex_d5.Thm_MIPRE_QLD_PauliBooleanProgram_program_correct_formatted
import Theorems.hex_fd.hex_01.Thm_MIPRE_QLD_PauliCL_binaryVectorEquiv_bits
import Theorems.hex_a3.hex_a4.Thm_MIPRE_SAT_BinField_width_vecBits
import Theorems.hex_a3.hex_bb.Thm_MIPRE_SAT_shoupActionProg_correct
import Theorems.hex_8a.hex_4b.Thm_MIPRE_SAT_shoupBinField_finrank
import Theorems.hex_07.hex_d5.Thm_MIPRE_SAT_shoupBinField_toBits_ofBits
import Theorems.hex_a9.hex_05.Thm_MIPRE_SAT_shoupInBasisProg_correct
import Theorems.hex_63.hex_41.Thm_MIPRE_SAT_shoupMulProg_encoding
import Theorems.hex_c2.hex_cb.Thm_MIPRE_SAT_shoupNormalBasis_normal
import Theorems.hex_fe.hex_a9.Thm_MIPRE_SAT_shoupTraceGramProg_correct

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
theorem ofBool_injective : Function.Injective (ofBool : Bool → ZMod 2) := by
  intro a b h
  have := congrArg bit h
  simpa using this
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
theorem ofBool_xor (a b : Bool) :
    (ofBool (a ^^ b) : ZMod 2) = ofBool a + ofBool b := by
  cases a <;> cases b <;> decide
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
theorem ofBool_and (a b : Bool) :
    (ofBool (a && b) : ZMod 2) = ofBool a * ofBool b := by
  cases a <;> cases b <;> decide
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
theorem ofBool_fold_dotStep (l : List (Bool × Bool)) (b : Bool) :
    (ofBool (l.foldl dotStep b) : ZMod 2) =
      ofBool b + (l.map (fun p => (ofBool p.1 : ZMod 2) * ofBool p.2)).sum := by
  induction l generalizing b with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons, ih]
    simp only [dotStep, ofBool_xor, ofBool_and, List.map_cons, List.sum_cons]
    ring
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
theorem ofBool_dotBits (a b : BitStr) :
    (ofBool (dotBits a b) : ZMod 2) =
      ((a.zip b).map (fun p => (ofBool p.1 : ZMod 2) * ofBool p.2)).sum := by
  rw [dotBits, ofBool_fold_dotStep]
  simp [ofBool]
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
theorem zip_vectorBits {n : ℕ} (v w : Fin n → ZMod 2) :
    (vectorBits v).zip (vectorBits w) = List.ofFn (fun i => (bit (v i), bit (w i))) := by
  apply List.ext_getElem
  · simp [vectorBits]
  · intro i hi hj
    simp [vectorBits]
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
/-- The raw parity circuit computes the exact binary dot product. -/
theorem dotBits_vectorBits {n : ℕ} (v w : Fin n → ZMod 2) :
    dotBits (vectorBits v) (vectorBits w) = bit (∑ i, v i * w i) := by
  apply ofBool_injective
  rw [ofBool_dotBits, zip_vectorBits, ofBool_bit]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, ofBool_bit]
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
/-- Executable matrix application agrees with the usual binary matrix-vector product. -/
theorem applyBits_matrixBits {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) :
    applyBits (matrixBits A) (vectorBits v) = vectorBits (A.mulVec v) := by
  simp only [applyBits, matrixBits, List.map_ofFn, vectorBits]
  apply congrArg List.ofFn
  funext i
  exact dotBits_vectorBits (A i) v
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
theorem unitBits_eq_vectorBits {n : ℕ} (j : Fin n) :
    unitBits n j = vectorBits (Pi.single j 1 : Fin n → ZMod 2) := by
  apply List.ext_getElem
  · simp [unitBits, vectorBits]
  · intro i hi hj
    simp only [unitBits, vectorBits, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    by_cases he : i = j
    · simp [bit, Pi.single_apply, Fin.ext_iff, he]
    · simp [bit, Pi.single_apply, Fin.ext_iff, he]
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
noncomputable section
open Cost
attribute [local instance] MIPRE.LowDegree.BinaryLinear.instFactPrimeOfNatNat_mIPRE_2
theorem vectorBits_injective {k : ℕ} : Function.Injective (vectorBits (n := k)) := by
  intro v w h
  have he := congrArg (vectorValue k) h
  simpa using he
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.SAT
noncomputable section
open Cost LowDegree LowDegree.BinaryPolynomial LowDegree.BinaryLinear
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_1
/-- Canonical field encodings and canonical linear coordinates coincide exactly. -/
theorem shoupCoordinateEquiv_encoding (k : ℕ) (hk : 1 ≤ k)
    (a : (shoupBinField k hk).carrier) :
    vectorBits (shoupCoordinateEquiv k hk a) = (shoupBinField k hk).toBits a :=
  vectorBits_vectorValue k _ ((shoupBinField k hk).length_toBits a)
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost LowDegree LowDegree.BinaryPolynomial LowDegree.BinaryLinear
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_1
/-- Standard unit vectors encode the corresponding polynomial-basis elements. -/
theorem shoupPowerBasis_encoding (k : ℕ) (hk : 1 ≤ k) (j : Fin k) :
    (shoupBinField k hk).toBits (shoupPowerBasis k hk j) = unitBits k j := by
  rw [← shoupCoordinateEquiv_encoding, shoupPowerBasis, Module.Basis.coe_ofEquivFun,
    LinearEquiv.apply_symm_apply, unitBits_eq_vectorBits]
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost LowDegree LowDegree.BinaryLinear LowDegree.BinaryPolynomial
theorem shoupSquareProg_correct (k : ℕ) (hk : 1 ≤ k)
    (a : (shoupBinField k hk).carrier) :
    shoupSquareProg (unary k, (shoupBinField k hk).toBits a) =
      (shoupBinField k hk).toBits (shoupFrobeniusLinear k hk a) := by
  change shoupMulProg (unary k, (shoupBinField k hk).toBits a,
    (shoupBinField k hk).toBits a) = _
  rw [shoupMulProg_encoding, shoupFrobeniusLinear_apply, pow_two]
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial
theorem shoupSquareStateProg_iterate_correct (k : ℕ) (hk : 1 ≤ k)
    (a : (shoupBinField k hk).carrier) (n : ℕ) :
    ((shoupSquareStateProg : (Unary × BitStr) → (Unary × BitStr))^[n]
      (unary k, (shoupBinField k hk).toBits a)) =
    (unary k, (shoupBinField k hk).toBits (a ^ (2 ^ n))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change (unary k, shoupSquareProg (unary k, (shoupBinField k hk).toBits (a ^ (2 ^ n)))) = _
    rw [shoupSquareProg_correct, shoupFrobeniusLinear_apply, ← pow_mul, ← pow_succ]
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial
theorem shoupOrbitProg_correct (k : ℕ) (hk : 1 ≤ k) (a : (shoupBinField k hk).carrier) :
    shoupOrbitProg (unary k, (shoupBinField k hk).toBits a) =
      List.ofFn (fun i : Fin k => (shoupBinField k hk).toBits (a ^ (2 ^ i.val))) := by
  change (recordIterates (shoupSquareStateProg : (Unary × BitStr) → (Unary × BitStr))
    (unary k) (unary k, (shoupBinField k hk).toBits a)).map Prod.snd = _
  simp only [recordIterates, length_unary, List.map_ofFn, shoupSquareStateProg_iterate_correct]
  rfl
end
end MIPRE.SAT

namespace MIPRE.LowDegree.BinaryPolynomial
section
open Cost Cost.PolyTimeFun Polynomial
theorem arithmeticFold_cons (mul : Bool) (p a b : BitStr) (l : List BitStr) :
    arithmeticFold mul p a (b :: l) =
      arithmeticFold mul p (if mul then mulReduce p a b else xorBits a b) l := rfl
end
end MIPRE.LowDegree.BinaryPolynomial

namespace MIPRE.SAT
noncomputable section
open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_6
theorem shoupZeroProg_correct (k : ℕ) (hk : 1 ≤ k) :
    shoupZeroProg (unary k) = (shoupBinField k hk).toBits 0 := by
  rw [← shoupCoordinateEquiv_encoding, map_zero]
  change (unary k).map (fun _ => false) = vectorBits (0 : Fin k → ZMod 2)
  apply List.ext_getElem
  · simp [vectorBits]
  · intro i hi hj
    simp [vectorBits, bit]
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_6
theorem shoupNonzeroRow_correct (k : ℕ) (hk : 1 ≤ k) (a : (shoupBinField k hk).carrier) :
    nonzeroRow ((shoupBinField k hk).toBits a) = decide (a ≠ 0) := by
  rw [← shoupCoordinateEquiv_encoding]
  unfold nonzeroRow
  rw [zeroRow_vectorBits, ← (shoupCoordinateEquiv k hk).map_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact not_congr ((vectorBits_injective (k := k)).eq_iff.trans
    (shoupCoordinateEquiv k hk).injective.eq_iff)
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_6
theorem shoupXorBits_correct (k : ℕ) (hk : 1 ≤ k) (a b : (shoupBinField k hk).carrier) :
    BinaryPolynomial.xorBits ((shoupBinField k hk).toBits a) ((shoupBinField k hk).toBits b) =
      (shoupBinField k hk).toBits (a + b) := by
  simp only [← shoupCoordinateEquiv_encoding, xorBits_vectorBits, map_add]
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_6
theorem firstNonzeroBitsProg_correct (k : ℕ) (hk : 1 ≤ k)
    (l : List (shoupBinField k hk).carrier) :
    firstNonzeroBitsProg (l.map (shoupBinField k hk).toBits, (shoupBinField k hk).toBits 0) =
      (shoupBinField k hk).toBits (firstNonzero l) := by
  change (l.map (shoupBinField k hk).toBits).foldr
    (fun a s => if nonzeroRow a then a else s) _ = _
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons, shoupNonzeroRow_correct, ih]
    by_cases ha : a = 0 <;> simp [ha, firstNonzero]
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_6
theorem shoupProjectionImagesProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (e : AddMonoidAlgebra (ZMod 2) (Fin k)) :
    shoupProjectionImagesProg (unary k, vectorBits (groupCoordinates k e)) =
      List.ofFn (fun j => (shoupBinField k hk).toBits
        (shoupFrobeniusAction k hk e (shoupPowerBasis k hk j))) := by
  have hu : identityBits k = List.ofFn (fun j => (shoupBinField k hk).toBits (shoupPowerBasis k hk j)) := by
    apply List.ext_getElem
    · simp [identityBits]
    · intro j hj hj'
      have hjk : j < k := by simpa [identityBits] using hj
      simp only [identityBits, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact (shoupPowerBasis_encoding k hk (⟨j, hjk⟩ : Fin k)).symm
  change (identityBits (unary k).length).map
    (fun a => shoupActionProg (unary k, vectorBits (groupCoordinates k e), a)) = _
  rw [length_unary, hu, List.map_ofFn]
  congr 1
  funext j
  exact shoupActionProg_correct k hk e _
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_6
theorem shoupProjectedVectorProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (e : AddMonoidAlgebra (ZMod 2) (Fin k)) :
    shoupProjectedVectorProg (unary k, vectorBits (groupCoordinates k e)) =
      (shoupBinField k hk).toBits (shoupProjectedVector k hk e) := by
  change firstNonzeroBitsProg
    (shoupProjectionImagesProg (unary k, vectorBits (groupCoordinates k e)),
      shoupZeroProg (unary k)) = _
  rw [shoupProjectionImagesProg_correct k hk, shoupZeroProg_correct k hk]
  rw [show List.ofFn (fun j => (shoupBinField k hk).toBits
      (shoupFrobeniusAction k hk e (shoupPowerBasis k hk j))) =
    (List.ofFn (fun j => shoupFrobeniusAction k hk e (shoupPowerBasis k hk j))).map
      (shoupBinField k hk).toBits by rw [List.map_ofFn]; rfl]
  exact firstNonzeroBitsProg_correct k hk _
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_6
theorem shoupArithmeticFold_add_correct (k : ℕ) (hk : 1 ≤ k)
    (l : List (shoupBinField k hk).carrier) (a : (shoupBinField k hk).carrier) (p : BitStr) :
    BinaryPolynomial.arithmeticFold false p ((shoupBinField k hk).toBits a)
      (l.map (shoupBinField k hk).toBits) = (shoupBinField k hk).toBits (a + l.sum) := by
  induction l generalizing a with
  | nil => simp [BinaryPolynomial.arithmeticFold]
  | cons b l ih =>
    rw [List.map_cons, BinaryPolynomial.arithmeticFold_cons]
    simp only [Bool.false_eq_true, if_false]
    rw [shoupXorBits_correct, ih, List.sum_cons, add_assoc]
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_6
theorem shoupSumProg_correct (k : ℕ) (hk : 1 ≤ k) (l : List (shoupBinField k hk).carrier) :
    shoupSumProg (unary k, l.map (shoupBinField k hk).toBits) =
      (shoupBinField k hk).toBits l.sum := by
  change BinaryPolynomial.arithmeticFold false (shoupZeroProg (unary k))
    (shoupZeroProg (unary k)) (l.map (shoupBinField k hk).toBits) = _
  rw [shoupZeroProg_correct k hk, shoupArithmeticFold_add_correct, zero_add]
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_6
theorem shoupNormalElementProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] :
    shoupNormalElementProg (unary k) = (shoupBinField k hk).toBits (shoupNormalElement k hk) := by
  change shoupSumProg (unary k, (groupComponentsProg (unary k)).map
    (fun e => shoupProjectedVectorProg (unary k, e))) = _
  rw [groupComponentsProg_correct, List.map_map]
  simp only [Function.comp_def, shoupProjectedVectorProg_correct k hk]
  rw [show (groupComponents k).map (fun e => (shoupBinField k hk).toBits (shoupProjectedVector k hk e)) =
    ((groupComponents k).map (shoupProjectedVector k hk)).map (shoupBinField k hk).toBits by
      rw [List.map_map]; rfl, shoupSumProg_correct]
  congr 1
  simp [shoupNormalElement, List.get_eq_getElem]
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_6
theorem shoupNormalBasisProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) :
    shoupNormalBasisProg (unary k) =
      List.ofFn (fun i => (shoupBinField k hk).toBits (shoupNormalBasis k hk hodd i)) := by
  change shoupOrbitProg (unary k, shoupNormalElementProg (unary k)) = _
  rw [shoupNormalElementProg_correct k hk, shoupOrbitProg_correct]
  simp only [shoupNormalBasis_apply]
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost LowDegree LowDegree.BinaryLinear
/-- The supplied basis vectors are exactly the columns of the change-of-basis matrix. -/
theorem shoupBasisMatrix_encoding (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier) :
    transposeBits k (List.ofFn (fun i => (shoupBinField k hk).toBits (b i))) =
      matrixBits (shoupBasisMatrix k hk b) := by
  have hc : List.ofFn (fun i => (shoupBinField k hk).toBits (b i)) =
      matrixBits (shoupBasisMatrix k hk b).transpose := by
    apply congrArg List.ofFn
    funext j
    rw [← shoupCoordinateEquiv_encoding]
    congr 1
    funext i
    exact (LinearMap.toMatrix_apply b (shoupPowerBasis k hk) LinearMap.id i j).symm
  rw [hc, transposeBits_matrixBits, Matrix.transpose_transpose]
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost LowDegree LowDegree.BinaryLinear
/-- Matrix application sends the new coordinates to the original coordinates. -/
theorem shoupBasisMatrix_mulVec (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (a : (shoupBinField k hk).carrier) :
    (shoupBasisMatrix k hk b).mulVec (b.equivFun a) = shoupCoordinateEquiv k hk a :=
  LinearMap.toMatrix_mulVec_repr b (shoupPowerBasis k hk) LinearMap.id a
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost LowDegree LowDegree.BinaryLinear
theorem shoupSelfDualBasis_apply (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (hb : IsNormalBasis b) (i : Fin k) :
    shoupSelfDualBasis k hk hodd b hb i = shoupSelfDualVectors k hk b i := by
  rw [shoupSelfDualBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost LowDegree LowDegree.BinaryLinear
/-- Polynomial-basis coordinates of the changed family are the matrix product columns. -/
theorem shoupChangedVectors_encoding (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (H : Matrix (Fin k) (Fin k) (ZMod 2)) (j : Fin k) :
    (shoupBinField k hk).toBits (shoupChangedVectors k hk b H j) =
      vectorBits ((shoupBasisMatrix k hk b * H).col j) := by
  rw [← shoupCoordinateEquiv_encoding]
  congr 1
  funext i
  simp only [shoupChangedVectors, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.col_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [shoupBasisMatrix, LinearMap.toMatrix_apply]
  exact mul_comm _ _
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost LowDegree LowDegree.BinaryLinear
/-- Every output vector is the canonical encoding of the constructed self-dual normal basis. -/
theorem shoupSelfDualizeProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (hb : IsNormalBasis b) :
    shoupSelfDualizeProg (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i))) =
      List.ofFn (fun i => (shoupBinField k hk).toBits (shoupSelfDualBasis k hk hodd b hb i)) := by
  change transposeBits (unary k).length (mulBits (unary k).length
    (transposeBits (unary k).length (List.ofFn (fun i => (shoupBinField k hk).toBits (b i))))
    (inverseRootMatrixProg (unary k, shoupTraceGramProg
      (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i)))))) = _
  rw [length_unary, shoupBasisMatrix_encoding, shoupTraceGramProg_correct,
    inverseRootMatrixProg_correct hodd, mulBits_matrixBits, transposeBits_matrixBits]
  apply congrArg List.ofFn
  funext i
  rw [shoupSelfDualBasis_apply]
  exact (shoupChangedVectors_encoding k hk b _ i).symm
end
end MIPRE.SAT

namespace MIPRE.SAT
noncomputable section
open Cost LowDegree LowDegree.BinaryLinear
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_7
theorem shoupSelfDualNormalBasisProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) :
    shoupSelfDualNormalBasisProg (unary k) =
      List.ofFn (fun i => (shoupBinField k hk).toBits (shoupSelfDualNormalBasis k hk hodd i)) := by
  change shoupSelfDualizeProg (unary k, shoupNormalBasisProg (unary k)) = _
  rw [shoupNormalBasisProg_correct k hk hodd,
    shoupSelfDualizeProg_correct k hk hodd _ (shoupNormalBasis_normal k hk hodd)]
  rfl
end
end MIPRE.SAT

namespace MIPRE.Introspection.BasisProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT LowDegree.BinaryLinear Polynomial
theorem fromBasisProg_correct (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (a : (shoupBinField k hk).carrier) :
    fromBasisProg (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i)),
      vectorBits (b.equivFun a)) = (shoupBinField k hk).toBits a := by
  change applyBits (transposeBits (unary k).length
    (List.ofFn fun i => (shoupBinField k hk).toBits (b i))) (vectorBits (b.equivFun a)) = _
  rw [length_unary, shoupBasisMatrix_encoding, applyBits_matrixBits,
    shoupBasisMatrix_mulVec, shoupCoordinateEquiv_encoding]
end
end MIPRE.Introspection.BasisProgram

namespace MIPRE.Introspection.BasisProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT LowDegree.BinaryLinear Polynomial
theorem toSelfDualProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (a : (shoupBinField k hk).carrier) :
    toSelfDualProg (unary k, (shoupBinField k hk).toBits a) =
      vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun a) := by
  change shoupInBasisProg (unary k, shoupSelfDualNormalBasisProg (unary k),
    (shoupBinField k hk).toBits a) = _
  rw [shoupSelfDualNormalBasisProg_correct k hk hodd, shoupInBasisProg_correct]
end
end MIPRE.Introspection.BasisProgram

namespace MIPRE.Introspection.BasisProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT LowDegree.BinaryLinear Polynomial
theorem fromSelfDualProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (a : (shoupBinField k hk).carrier) :
    fromSelfDualProg (unary k,
      vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun a)) =
      (shoupBinField k hk).toBits a := by
  change fromBasisProg (unary k, shoupSelfDualNormalBasisProg (unary k),
    vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun a)) = _
  rw [shoupSelfDualNormalBasisProg_correct k hk hodd, fromBasisProg_correct]
end
end MIPRE.Introspection.BasisProgram

namespace MIPRE.Introspection.BasisProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT LowDegree.BinaryLinear Polynomial
theorem toSelfDualRowsProg_apply (k : Unary) (vs : List BitStr) :
    toSelfDualRowsProg (k, vs) = vs.map (fun v => toSelfDualProg (k, v)) := rfl
end
end MIPRE.Introspection.BasisProgram

namespace MIPRE.Introspection.BasisProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT LowDegree.BinaryLinear Polynomial
theorem fromSelfDualRowsProg_apply (k : Unary) (vs : List BitStr) :
    fromSelfDualRowsProg (k, vs) = vs.map (fun v => fromSelfDualProg (k, v)) := rfl
end
end MIPRE.Introspection.BasisProgram

namespace MIPRE.Introspection.BasisProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT LowDegree.BinaryLinear Polynomial
theorem toSelfDualRowsProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    {n : ℕ} (u : Fin n → (shoupBinField k hk).carrier) :
    toSelfDualRowsProg (unary k, (shoupBinField k hk).vecBits u) =
      List.ofFn (fun i => vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun (u i))) := by
  simp only [toSelfDualRowsProg_apply, BinField.vecBits, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact toSelfDualProg_correct k hk hodd (u i)
end
end MIPRE.Introspection.BasisProgram

namespace MIPRE.Introspection.BasisProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT LowDegree.BinaryLinear Polynomial
theorem fromSelfDualRowsProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    {n : ℕ} (u : Fin n → (shoupBinField k hk).carrier) :
    fromSelfDualRowsProg (unary k,
      List.ofFn (fun i => vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun (u i)))) =
      (shoupBinField k hk).vecBits u := by
  simp only [fromSelfDualRowsProg_apply, BinField.vecBits, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact fromSelfDualProg_correct k hk hodd (u i)
end
end MIPRE.Introspection.BasisProgram

namespace MIPRE.Introspection.BinaryBlock
noncomputable section
open Cost Cost.PolyTimeFun Polynomial SAT LowDegree.BinaryLinear BasisProgram
theorem splitBlocks_length (n k : ℕ) (v : BitStr) : (splitBlocks n k v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [splitBlocks, ih]
end
end MIPRE.Introspection.BinaryBlock

namespace MIPRE.Introspection.BinaryBlock
noncomputable section
open Cost Cost.PolyTimeFun Polynomial SAT LowDegree.BinaryLinear BasisProgram
theorem flattenProg_apply (vs : List BitStr) : flattenProg vs = vs.flatten := rfl
end
end MIPRE.Introspection.BinaryBlock

namespace MIPRE.Introspection.BinaryBlock
noncomputable section
open Cost Cost.PolyTimeFun Polynomial SAT LowDegree.BinaryLinear BasisProgram
theorem splitBlocks_flatten (k : ℕ) (vs : List BitStr)
    (hv : ∀ v ∈ vs, v.length = k) : splitBlocks vs.length k vs.flatten = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hlen := hv v (by simp)
    have ht : (v ++ vs.flatten).take k = v := by rw [← hlen, List.take_left]
    have hd : (v ++ vs.flatten).drop k = vs.flatten := by rw [← hlen, List.drop_left]
    simp only [List.length_cons, splitBlocks, List.flatten_cons, ht, hd]
    rw [ih (fun w hw => hv w (by simp [hw]))]
end
end MIPRE.Introspection.BinaryBlock

namespace MIPRE.Introspection.BinaryBlock
noncomputable section
open Cost Cost.PolyTimeFun Polynomial SAT LowDegree.BinaryLinear BasisProgram
theorem decodeBlocksProg_apply (n k : Unary) (v : BitStr) :
    decodeBlocksProg (n, k, v) = fromSelfDualRowsProg (k, splitBlocks n.length k.length v) := rfl
end
end MIPRE.Introspection.BinaryBlock

namespace MIPRE.Introspection.BinaryBlock
noncomputable section
open Cost Cost.PolyTimeFun Polynomial SAT LowDegree.BinaryLinear BasisProgram
theorem encodeBlocksProg_apply (k : Unary) (vs : List BitStr) :
    encodeBlocksProg (k, vs) = (toSelfDualRowsProg (k, vs)).flatten := rfl
end
end MIPRE.Introspection.BinaryBlock

namespace MIPRE.Introspection.BinaryBlock
noncomputable section
open Cost Cost.PolyTimeFun Polynomial SAT LowDegree.BinaryLinear BasisProgram
theorem encodeBlocksProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    {n : ℕ} (u : Fin n → (shoupBinField k hk).carrier) :
    encodeBlocksProg (unary k, (shoupBinField k hk).vecBits u) =
      (List.ofFn (fun i => vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun (u i)))).flatten := by
  rw [encodeBlocksProg_apply, toSelfDualRowsProg_correct k hk hodd]
end
end MIPRE.Introspection.BinaryBlock

namespace MIPRE.Introspection.BinaryBlock
noncomputable section
open Cost Cost.PolyTimeFun Polynomial SAT LowDegree.BinaryLinear BasisProgram
theorem decodeBlocksProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    {n : ℕ} (u : Fin n → (shoupBinField k hk).carrier) :
    decodeBlocksProg (unary n, unary k,
      (List.ofFn (fun i => vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun (u i)))).flatten) =
      (shoupBinField k hk).vecBits u := by
  rw [decodeBlocksProg_apply, length_unary, length_unary]
  have he := splitBlocks_flatten k
    (List.ofFn fun i => vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun (u i))) (by
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      simp [vectorBits])
  simp only [List.length_ofFn] at he
  rw [he, fromSelfDualRowsProg_correct k hk hodd]
end
end MIPRE.Introspection.BinaryBlock

namespace MIPRE.CL
section
variable {k s : ℕ}
theorem finProdFinEquiv_val (i : Fin k) (j : Fin s) :
    ((finProdFinEquiv (i, j) : Fin (k * s)) : ℕ) = j + s * i := rfl
end
end MIPRE.CL

namespace MIPRE.CL
section
variable {k s : ℕ}
/-- A list indexed by `Fin (k s)` is the concatenation of its `k` blocks of `s`. -/
theorem ofFn_eq_flatten_blocks {α : Type*} (f : Fin (k * s) → α) :
    List.ofFn f =
      (List.ofFn fun i : Fin k => List.ofFn fun j : Fin s => f (finProdFinEquiv (i, j))).flatten := by
  rw [List.ofFn_mul]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => congrArg List.ofFn
    (funext fun j => congrArg f (Fin.ext ?_))))
  change (i : ℕ) * s + j = _
  rw [finProdFinEquiv_val]
  ring
end
end MIPRE.CL

namespace MIPRE.Introspection.FieldAnswerParser
noncomputable section
open Cost Cost.PolyTimeFun Polynomial BinaryBlock DynamicParser SAT
theorem length_flatten_of_width (rows : List BitStr) (k : ℕ)
    (hw : ∀ row ∈ rows, row.length = k) : rows.flatten.length = rows.length * k := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have hr := hw row (by simp)
    have ht := ih (fun r h => hw r (by simp [h]))
    simp only [List.flatten_cons, List.length_append, List.length_cons, hr, ht, Nat.add_mul, one_mul]
    omega
end
end MIPRE.Introspection.FieldAnswerParser

namespace MIPRE.Introspection.FieldAnswerParser
noncomputable section
open Cost Cost.PolyTimeFun Polynomial BinaryBlock DynamicParser SAT
theorem splitBlocks_exact (n k : ℕ) (bs : BitStr) (hlen : bs.length = n * k) :
    (splitBlocks n k bs).flatten = bs ∧
      ∀ row ∈ splitBlocks n k bs, row.length = k := by
  induction n generalizing bs with
  | zero =>
    have hb : bs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    simp [splitBlocks, hb]
  | succ n ih =>
    have hk : k ≤ bs.length := by rw [hlen, Nat.succ_mul]; omega
    have hd : (bs.drop k).length = n * k := by
      rw [List.length_drop, hlen, Nat.succ_mul]
      omega
    obtain ⟨hf, hw⟩ := ih (bs.drop k) hd
    constructor
    · simpa only [splitBlocks, List.flatten_cons, hf] using List.take_append_drop k bs
    · intro row hrow
      rcases List.mem_cons.mp hrow with rfl | hrow
      · simpa only [List.length_take] using Nat.min_eq_left hk
      · exact hw row hrow
end
end MIPRE.Introspection.FieldAnswerParser

namespace MIPRE.Introspection.FieldAnswerParser
noncomputable section
open Cost Cost.PolyTimeFun Polynomial BinaryBlock DynamicParser SAT
theorem readyProg_spec (n : ℕ) (k : Unary) (bs : BitStr) :
    readyProg (n, k, bs) = true ↔
      0 < k.length ∧ (rowsProg (n, k, bs)).length = n ∧
      (∀ row ∈ rowsProg (n, k, bs), row.length = k.length) ∧
      (rowsProg (n, k, bs)).flatten = bs := by
  simp [readyProg, flattenProg_apply, Nat.succ_le_iff]
end
end MIPRE.Introspection.FieldAnswerParser

namespace MIPRE.Introspection.FieldAnswerParser
noncomputable section
open Cost Cost.PolyTimeFun Polynomial BinaryBlock DynamicParser SAT
theorem readyProg_iff_length (n : ℕ) (k : Unary) (bs : BitStr) :
    readyProg (n, k, bs) = true ↔ 0 < k.length ∧ bs.length = n * k.length := by
  rw [readyProg_spec]
  constructor
  · rintro ⟨hk, hn, hw, he⟩
    refine ⟨hk, ?_⟩
    rw [← he, length_flatten_of_width _ _ hw, hn]
  · rintro ⟨hk, hlen⟩
    have hn : n ≤ bs.length := by rw [hlen]; nlinarith
    have hr : rowsProg (n, k, bs) = splitBlocks n k.length bs := by
      rw [rowsProg_apply, Nat.min_eq_left hn]
    obtain ⟨he, hw⟩ := splitBlocks_exact n k.length bs hlen
    exact ⟨hk, by rw [hr, splitBlocks_length], by rwa [hr], by rwa [hr]⟩
end
end MIPRE.Introspection.FieldAnswerParser

namespace MIPRE.Introspection.FieldAnswerParser
noncomputable section
open Cost Cost.PolyTimeFun Polynomial BinaryBlock DynamicParser SAT
theorem parserProg_flatten (rows : List BitStr) (k : ℕ) (hk : 0 < k)
    (hw : ∀ row ∈ rows, row.length = k) :
    parserProg (rows.length, unary k, rows.flatten) = (true, rows) := by
  have hn : rows.length ≤ rows.flatten.length := by
    rw [length_flatten_of_width rows k hw]
    nlinarith
  have hr : rowsProg (rows.length, unary k, rows.flatten) = rows := by
    rw [rowsProg_apply, length_unary, Nat.min_eq_left hn, splitBlocks_flatten k rows hw]
  have ready : readyProg (rows.length, unary k, rows.flatten) = true := by
    rw [readyProg_iff_length]
    exact ⟨by simpa using hk, by simpa using length_flatten_of_width rows k hw⟩
  change (readyProg _, rowsProg _) = _
  rw [ready, hr]
end
end MIPRE.Introspection.FieldAnswerParser

namespace MIPRE.Introspection.FieldAnswerParser
noncomputable section
open Cost Cost.PolyTimeFun Polynomial BinaryBlock DynamicParser SAT
/-- Canonically encoded field vectors are returned exactly, without padding or loss. -/
theorem parserProg_vecBits {n k : ℕ} (E : BinField k) (hk : 0 < k)
    (v : Fin n → E.carrier) :
    parserProg (n, unary k, (E.vecBits v).flatten) = (true, E.vecBits v) := by
  simpa using parserProg_flatten (E.vecBits v) k hk (fun _ h => E.width_vecBits v h)
end
end MIPRE.Introspection.FieldAnswerParser

namespace MIPRE.Introspection.FieldAnswerParser
noncomputable section
open Cost Cost.PolyTimeFun Polynomial BinaryBlock DynamicParser SAT
theorem fullPauliParserProg_vecBits {m k : ℕ} (E : BinField k) (hk : 0 < k)
    (v : Fin (2 ^ m) → E.carrier) :
    fullPauliParserProg (unary m, unary k, (E.vecBits v).flatten) = (true, E.vecBits v) := by
  change parserProg (1 * 2 ^ (unary m).length, unary k, (E.vecBits v).flatten) = _
  simpa using parserProg_vecBits E hk v
end
end MIPRE.Introspection.FieldAnswerParser

namespace MIPRE.QLD.PauliAnswerProgram
noncomputable section
open Cost Cost.PolyTimeFun Polynomial SAT Introspection.FieldAnswerParser
theorem countProg_apply (T : Ty) (m k d : Unary) (bs : BitStr) :
    countProg (T, m, k, d, bs) = count T m.length d.length := by
  cases T <;> simp [countProg, isKind, kind, shape, count, degree, dimension,
    productUnary_length]
end
end MIPRE.QLD.PauliAnswerProgram

namespace MIPRE.QLD.PauliAnswerProgram
noncomputable section
open Cost Cost.PolyTimeFun Polynomial SAT Introspection.FieldAnswerParser
theorem widthProg_length (T : Ty) (m k d : Unary) (bs : BitStr) :
    (widthProg (T, m, k, d, bs)).length = width T k.length := by
  cases T <;> simp [widthProg, shape, fieldWidth, width]
end
end MIPRE.QLD.PauliAnswerProgram

namespace MIPRE.QLD.PauliAnswerProgram
noncomputable section
open Cost SAT LowDegree LowDegree.BinaryLinear Introspection.FieldTableProgram
theorem decodeRows_format {k m d : ℕ} (E : BinField k) (q : Question E.carrier m)
    (rows : List BitStr) : q.fmtOk (decodeRows E m d q.ty rows) = true := by
  cases q <;> rfl
end
end MIPRE.QLD.PauliAnswerProgram

namespace MIPRE.QLD.PauliBranchProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT
theorem selectProg_apply (r : Route) (checks : List Bool) :
    selectProg (r, checks) = checks.getD r.1 true := rfl
end
end MIPRE.QLD.PauliBranchProgram

namespace MIPRE.QLD.PauliBranchProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT
theorem formatGuard_apply (ha hb result : Bool) :
    formatGuard (ha, hb, result) = (ha && hb && result) := by
  cases ha <;> cases hb <;> rfl
end
end MIPRE.QLD.PauliBranchProgram

namespace MIPRE.QLD.PauliBooleanProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT LowDegree LowDegree.BinaryLinear Introspection.PauliStageProgram Introspection.FieldLineCheck Introspection.FieldGammaProgram PauliArithmeticProgram
open LCS.MagicSquare
theorem program_apply (input : Input) : program input =
    ((leftParser input).1 && (rightParser input).1 &&
      [consistency input, axisCheck input, diagonalCheck input, tableCheck input,
        pairCheck input, probeCheck input, magicCheck input, magicProbeCheck input].getD
          (route input).1 true) := by
  simp only [program, comp_apply, pair_apply, fst_apply,
    PauliBranchProgram.formatGuard_apply, PauliBranchProgram.selectProg_apply,
    checks, cons_apply, const_apply]
end
end MIPRE.QLD.PauliBooleanProgram

namespace MIPRE.QLD.PauliCL
noncomputable section
open Cost SAT LowDegree.BinaryLinear Introspection.BinaryBlock
set_option linter.unusedSectionVars false
theorem numberedRows_length {k m : ℕ} (E : BinField k) (x : Coord m → E.carrier) :
    (numberedRows E x).length = 3 * m + 3 := List.length_ofFn
end
end MIPRE.QLD.PauliCL

namespace MIPRE.QLD.PauliCL
noncomputable section
open Cost SAT LowDegree.BinaryLinear Introspection.BinaryBlock
set_option linter.unusedSectionVars false
theorem numberedRows_getD {k m : ℕ} (E : BinField k) (x : Coord m → E.carrier)
    (c : Coord m) :
    (numberedRows E x).getD (coordNumbering m c).val [] = E.toBits (x c) := by
  simp only [numberedRows, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    (coordNumbering m c).isLt, dite_true, Option.getD_some, Fin.eta,
    Equiv.symm_apply_apply]
end
end MIPRE.QLD.PauliCL

namespace MIPRE.QLD.PauliCL
noncomputable section
open Cost SAT LowDegree.BinaryLinear Introspection.BinaryBlock
set_option linter.unusedSectionVars false
theorem numberedRows_eq_vecBits {k m : ℕ} (E : BinField k) (x : Coord m → E.carrier) :
    numberedRows E x = E.vecBits (fun i => x ((coordNumbering m).symm i)) := by
  simp only [numberedRows, BinField.vecBits, List.map_ofFn, Function.comp_def]
end
end MIPRE.QLD.PauliCL

namespace MIPRE.QLD.PauliCL
noncomputable section
open Cost SAT LowDegree.BinaryLinear Introspection.BinaryBlock
set_option linter.unusedSectionVars false
/-- The executable decoder returns the exact canonical field row at each
numbered coordinate of the self-dual downsized vector. -/
theorem decodeBlocksProg_binaryVector (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    {m : ℕ} [NeZero m] (x : Coord m → (shoupBinField k hk).carrier) :
    decodeBlocksProg (unary (3 * m + 3), unary k,
      CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) x)) =
      numberedRows (shoupBinField k hk) x := by
  rw [binaryVectorEquiv_bits, decodeBlocksProg_correct k hk hodd, numberedRows_eq_vecBits]
end
end MIPRE.QLD.PauliCL

namespace MIPRE.QLD.PauliCL
noncomputable section
open Cost SAT LowDegree.BinaryLinear Introspection.BinaryBlock
set_option linter.unusedSectionVars false
/-- A full-length raw CL bit string is interpreted by the actual inverse
binary coordinate map; no assumption that its bits are polynomial coordinates
is made. -/
theorem decodeBlocksProg_ofBits (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    {m : ℕ} [NeZero m] (z : BitStr) (hz : z.length = (3 * m + 3) * k) :
    decodeBlocksProg (unary (3 * m + 3), unary k, z) =
      numberedRows (shoupBinField k hk)
        ((binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd)).symm
          (CL.ofBits ((3 * m + 3) * k) z)) := by
  have he := decodeBlocksProg_binaryVector k hk hodd
    ((binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd)).symm
      (CL.ofBits ((3 * m + 3) * k) z))
  simpa only [LinearEquiv.apply_symm_apply, CL.toBits_ofBits hz] using he
end
end MIPRE.QLD.PauliCL

namespace MIPRE.Introspection.PauliStageProgram
noncomputable section
open Cost Cost.PolyTimeFun
theorem unpackRows_packRows (m : ℕ) (x z : List BitStr) (s : BitStr)
    (v : List BitStr) (rx rz : BitStr)
    (hx : x.length = m) (hz : z.length = m) (hv : v.length = m) :
    unpackRows (unary m, packRows (x, z, s, v, rx, rz)) = (x, z, s, v, rx, rz) := by
  simp [unpackRows, pack, hx, hz, hv]
end
end MIPRE.Introspection.PauliStageProgram

namespace MIPRE.QLD.PauliCL
noncomputable section
open Cost SAT Introspection.PauliStageProgram
theorem packRows_fieldEncoding_getD {k m : ℕ} (E : BinField k)
    (x : Coord m → E.carrier) (c : Coord m) :
    (packRows (fieldEncoding E x)).getD (coordNumbering m c).val [] = E.toBits (x c) := by
  have hlen (v : Fin m → E.carrier) : (E.vecBits v).length = m := by simp [BinField.vecBits]
  have hget (v : Fin m → E.carrier) (i : Fin m) :
      (E.vecBits v).getD i.val [] = E.toBits (v i) := by
    simp [BinField.vecBits, List.getD_eq_getElem?_getD, i.isLt]
  cases c with
  | point W i =>
    cases W with
    | X =>
      simp only [fieldEncoding, packRows_apply, coordNumbering_point_X]
      rw [List.getD_append _ _ _ _ (by simpa only [hlen] using i.isLt), hget]
    | Z =>
      simp only [fieldEncoding, packRows_apply, coordNumbering_point_Z]
      rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen,
        Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by simpa only [hlen] using i.isLt), hget]
  | seed =>
    simp only [fieldEncoding, packRows_apply, coordNumbering_seed]
    rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen,
      List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen]
    simp [show 2 * m - m - m = 0 by omega]
  | direction i =>
    simp only [fieldEncoding, packRows_apply, coordNumbering_direction]
    rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen,
      List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen]
    rw [show 2 * m + 1 + i.val - m - m = i.val + 1 by omega]
    simp only [List.getD_cons_succ]
    rw [List.getD_append _ _ _ _ (by simpa only [hlen] using i.isLt), hget]
  | scalar W =>
    cases W <;> simp only [fieldEncoding, packRows_apply,
      coordNumbering_scalar_X, coordNumbering_scalar_Z]
    all_goals
      rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen,
        List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen]
    · rw [show 3 * m + 1 - m - m = m + 1 by omega]
      simp only [List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by simp [hlen]), hlen]
      simp
    · rw [show 3 * m + 2 - m - m = (m + 1) + 1 by omega]
      simp only [List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen]
      simp
end
end MIPRE.QLD.PauliCL

namespace MIPRE.QLD.PauliCL
noncomputable section
open Cost SAT Introspection.PauliStageProgram
theorem packRows_fieldEncoding {k m : ℕ} (E : BinField k)
    (x : Coord m → E.carrier) : packRows (fieldEncoding E x) = numberedRows E x := by
  have hlen : (packRows (fieldEncoding E x)).length = 3 * m + 3 := by
    simp [packRows, fieldEncoding, pointX, pointZ, seed, direction, scalarX, scalarZ,
      BinField.vecBits]
    omega
  apply List.ext_getElem
  · rw [hlen, numberedRows_length]
  · intro i hi hi'
    have hil : i < 3 * m + 3 := by simpa only [hlen] using hi
    let c := (coordNumbering m).symm ⟨i, hil⟩
    have hc : (coordNumbering m c).val = i := by simp [c]
    have he := (packRows_fieldEncoding_getD E x c).trans (numberedRows_getD E x c).symm
    simpa only [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi', Option.getD_some] using he
end
end MIPRE.QLD.PauliCL

namespace MIPRE.QLD.PauliCL
noncomputable section
open Cost SAT Introspection.PauliStageProgram
theorem unpackRows_numberedRows {k m : ℕ} (E : BinField k)
    (x : Coord m → E.carrier) : unpackRows (unary m, numberedRows E x) = fieldEncoding E x := by
  rw [← packRows_fieldEncoding]
  exact unpackRows_packRows m _ _ _ _ _ _ (by simp [BinField.vecBits])
    (by simp [BinField.vecBits]) (by simp [BinField.vecBits])
end
end MIPRE.QLD.PauliCL

namespace MIPRE.QLD.PauliBinaryProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT PauliCL Introspection.PauliStageProgram Introspection.BinaryBlock
theorem coordinateCount_apply (k j m : Unary) :
    coordinateCount (k, j, m) = unary (3 * m.length + 3) := by
  have hm : m = unary m.length := (unary_length m).symm
  simp only [coordinateCount, ap₂_apply, comp_apply, append_apply,
    snd_apply, const_apply]
  rw [hm]
  simp only [unary, ← List.replicate_add, List.length_replicate]
  congr 1
  omega
end
end MIPRE.QLD.PauliBinaryProgram

namespace MIPRE.QLD.PauliBinaryProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT PauliCL Introspection.PauliStageProgram Introspection.BinaryBlock
/-- Every full-length bit string has exactly its inverse-basis field meaning. -/
theorem fieldsProg_ofBits (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j m : ℕ) [NeZero m] (bs : BitStr) (hbs : bs.length = (3 * m + 3) * k) :
    fieldsProg ((unary k, unary j, unary m), bs) =
      fieldEncoding (shoupBinField k hk)
        ((binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd)).symm
          (CL.ofBits ((3 * m + 3) * k) bs)) := by
  simp only [fieldsProg, comp_apply, pair_apply, fst_apply, snd_apply,
    coordinateCount_apply, length_unary, decodeBlocksProg_ofBits k hk hodd bs hbs,
    unpackRows_numberedRows]
end
end MIPRE.QLD.PauliBinaryProgram

namespace MIPRE.QLD.PauliAnswerProgram
noncomputable section
open Cost SAT LowDegree LowDegree.BinaryLinear Introspection.FieldTableProgram
/-- A successful parser returns the exact count, exact row widths and the original bits. -/
theorem parser_rows_spec (T : Ty) (m k d : ℕ) (bs : BitStr)
    (h : (parser (T, unary m, unary k, unary d, bs)).1 = true) :
    let rows := (parser (T, unary m, unary k, unary d, bs)).2
    rows.length = count T m d ∧
      (∀ row ∈ rows, row.length = width T k) ∧ rows.flatten = bs := by
  have hs := (Introspection.FieldAnswerParser.readyProg_spec
    (countProg (T, unary m, unary k, unary d, bs))
    (widthProg (T, unary m, unary k, unary d, bs)) bs).mp h
  simpa only [parser, Cost.PolyTimeFun.comp_apply, Cost.PolyTimeFun.pair_apply,
    Introspection.FieldAnswerParser.parserProg, answer, Cost.PolyTimeFun.snd_apply,
    countProg_apply, widthProg_length, length_unary] using hs.2
end
end MIPRE.QLD.PauliAnswerProgram

namespace MIPRE.QLD.PauliAnswerProgram
noncomputable section
open Cost SAT LowDegree LowDegree.BinaryLinear Introspection.FieldTableProgram
/-- Decoding an answer always has the constructor prescribed by its actual question. -/
theorem decodeBits_format {k m d : ℕ} (E : BinField k) (q : Question E.carrier m) (bs : BitStr) :
    q.fmtOk (decodeBits E m d q.ty bs) = true :=
  decodeRows_format E q _
end
end MIPRE.QLD.PauliAnswerProgram

namespace MIPRE.QLD.PauliAnswerProgram
noncomputable section
open Cost SAT LowDegree LowDegree.BinaryLinear Introspection.FieldTableProgram
/-- Every accepted raw payload for the implemented field re-encodes exactly. -/
theorem answerBits_decodeBits (k : ℕ) (hk : 1 ≤ k) (m d : ℕ) (T : Ty) (bs : BitStr)
    (h : (parser (T, unary m, unary k, unary d, bs)).1 = true) :
    answerBits (shoupBinField k hk) (decodeBits (shoupBinField k hk) m d T bs) = bs := by
  obtain ⟨hn, hw, hb⟩ := parser_rows_spec T m k d bs h
  rw [answerBits, decodeBits,
    answerRows_decodeRows (shoupBinField k hk) (shoupBinField_toBits_ofBits k hk) T _ hn hw]
  exact hb
end
end MIPRE.QLD.PauliAnswerProgram

namespace MIPRE.QLD.PauliBooleanProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT PauliCL PauliAnswerProgram
/-- Acceptance forces the exact answer format at both original endpoints,
regardless of which orientation the arithmetic router uses. -/
theorem program_formats (input : Input) (h : program input = true) :
    (parser (input.2.1.1, input.1.2.2, input.1.1, unary 1, input.2.1.2.2)).1 = true ∧
    (parser (input.2.2.1, input.1.2.2, input.1.1, unary 1, input.2.2.2.2)).1 = true := by
  rw [program_apply, Bool.and_eq_true, Bool.and_eq_true] at h
  have hp := h.1
  cases ho : (route input).2.1 <;>
    simp only [leftParser, rightParser, left, right, oriented,
      leftBits, rightBits, dim, width, params, endpoints,
      comp_apply, pair_apply, fst_apply, snd_apply, const_apply,
      ho] at hp
  · exact hp
  · exact hp.symm
end
end MIPRE.QLD.PauliBooleanProgram

namespace MIPRE.QLD.PauliBooleanProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT PauliCL PauliAnswerProgram
set_option backward.isDefEq.respectTransparency false in
theorem program_raw_correct_valid (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier) (T U : Ty)
    (x y : Coord (2 ^ j) → (shoupBinField k hk).carrier) (a b : BitStr)
    (ha : (parser (T, unary (2 ^ j), unary k, unary 1, a)).1 = true)
    (hb : (parser (U, unary (2 ^ j), unary k, unary 1, b)).1 = true) :
    program ((unary k, unary j, unary (2 ^ j)),
      (T, fieldEncoding (shoupBinField k hk) x, a),
      (U, fieldEncoding (shoupBinField k hk) y, b)) =
      accepts hm (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T x)
        (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) U y)
        (decodeBits (shoupBinField k hk) (2 ^ j) 1 T a)
        (decodeBits (shoupBinField k hk) (2 ^ j) 1 U b) := by
  have hfa := decodeBits_format (d := 1) (shoupBinField k hk)
    (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T x) a
  have hfb := decodeBits_format (d := 1) (shoupBinField k hk)
    (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) U y) b
  simp only [explicitDecode_ty] at hfa hfb
  have he := program_correct_formatted k hk j hj hm T U x y
    (decodeBits (shoupBinField k hk) (2 ^ j) 1 T a)
    (decodeBits (shoupBinField k hk) (2 ^ j) 1 U b) hfa hfb
  simpa only [encodedInput, answerBits_decodeBits k hk _ _ T a ha,
    answerBits_decodeBits k hk _ _ U b hb] using he
end
end MIPRE.QLD.PauliBooleanProgram

namespace MIPRE.QLD.PauliBooleanProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT PauliCL PauliAnswerProgram
/-- The whole raw predicate: exact parsing followed by the QLD predicate on
the uniquely decoded semantic answers. Malformed payloads are rejected. -/
theorem program_raw_iff (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier) (T U : Ty)
    (x y : Coord (2 ^ j) → (shoupBinField k hk).carrier) (a b : BitStr) :
    program ((unary k, unary j, unary (2 ^ j)),
      (T, fieldEncoding (shoupBinField k hk) x, a),
      (U, fieldEncoding (shoupBinField k hk) y, b)) = true ↔
      (parser (T, unary (2 ^ j), unary k, unary 1, a)).1 = true ∧
      (parser (U, unary (2 ^ j), unary k, unary 1, b)).1 = true ∧
      accepts hm (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T x)
        (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) U y)
        (decodeBits (shoupBinField k hk) (2 ^ j) 1 T a)
        (decodeBits (shoupBinField k hk) (2 ^ j) 1 U b) = true := by
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := program_formats _ h
    exact ⟨ha, hb, (program_raw_correct_valid k hk j hj hm T U x y a b ha hb).symm.trans h⟩
  · rintro ⟨ha, hb, h⟩
    exact (program_raw_correct_valid k hk j hj hm T U x y a b ha hb).trans h
end
end MIPRE.QLD.PauliBooleanProgram

namespace MIPRE.QLD.PauliFullAnswerProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT LowDegree LowDegree.BinaryLinear Introspection.FieldTableProgram Introspection.FieldAnswerParser Introspection.BinaryBlock
theorem registerVector_apply {F : Type*} [Field F] [Algebra (ZMod 2) F] {m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) F) (h : (Fin m → Bool) → F)
    (i : Fin (2 ^ m)) (j : Fin k) :
    registerVector b h (finProdFinEquiv (i, j)) =
      b.equivFun (h ((cubeEnumeration m).symm i)) j := by
  simp [registerVector, registerNumbering]
end
end MIPRE.QLD.PauliFullAnswerProgram

namespace MIPRE.QLD.PauliFullAnswerProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT LowDegree LowDegree.BinaryLinear Introspection.FieldTableProgram Introspection.FieldAnswerParser Introspection.BinaryBlock
theorem registerVector_bits {F : Type*} [Field F] [Algebra (ZMod 2) F] {m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) F) (h : (Fin m → Bool) → F) :
    CL.toBits (registerVector b h) =
      (List.ofFn fun i : Fin (2 ^ m) =>
        vectorBits (b.equivFun (h ((cubeEnumeration m).symm i)))).flatten := by
  unfold CL.toBits vectorBits
  rw [CL.ofFn_eq_flatten_blocks]
  simp only [registerVector_apply]
  rfl
end
end MIPRE.QLD.PauliFullAnswerProgram

namespace MIPRE.QLD.PauliFullAnswerProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT LowDegree LowDegree.BinaryLinear Introspection.FieldTableProgram Introspection.FieldAnswerParser Introspection.BinaryBlock
theorem program_answerBits (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (m d : ℕ) (h : (Fin m → Bool) → (shoupBinField k hk).carrier) :
    program (unary m, unary k,
      PauliAnswerProgram.answerBits (shoupBinField k hk) (.pauliAns (d := d) h)) =
      (true, CL.toBits (registerVector (shoupSelfDualNormalBasis k hk hodd) h)) := by
  simp only [program, pair_apply, comp_apply, fst_apply, snd_apply,
    PauliAnswerProgram.answerBits, PauliAnswerProgram.answerRows,
    fullPauliParserProg_vecBits _ hk, encodeBlocksProg_correct k hk hodd,
    registerVector_bits]
end
end MIPRE.QLD.PauliFullAnswerProgram

namespace MIPRE.QLD.PauliFullAnswerProgram
noncomputable section
open Cost SAT PauliAnswerProgram Introspection.FieldTableProgram
theorem decodeBits_pauli {k : ℕ} (E : BinField k) (m : ℕ) (W : Bas) (bs : BitStr) :
    decodeBits E m 1 (.pauli W) bs = .pauliAns (decodedOutcome E m W bs) := rfl
end
end MIPRE.QLD.PauliFullAnswerProgram

namespace MIPRE.QLD.PauliFullAnswerProgram
noncomputable section
open Cost SAT PauliAnswerProgram Introspection.FieldTableProgram
theorem program_raw (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (m : ℕ) (W : Bas) (bs : BitStr)
    (hvalid : (parser (.pauli W, unary m, unary k, unary 1, bs)).1 = true) :
    program (unary m, unary k, bs) =
      (true, CL.toBits (registerVector (shoupSelfDualNormalBasis k hk hodd)
        (decodedOutcome (shoupBinField k hk) m W bs))) := by
  have he := program_answerBits k hk hodd m 1 (decodedOutcome (shoupBinField k hk) m W bs)
  rw [← decodeBits_pauli, answerBits_decodeBits k hk m 1 (.pauli W) bs hvalid] at he
  exact he
end
end MIPRE.QLD.PauliFullAnswerProgram

namespace MIPRE.QLD.PauliBinaryProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT PauliCL PauliAnswerProgram Introspection.PauliStageProgram
theorem endpointValid_apply (k j m : Unary) (T : Ty) (q a : BitStr) :
    endpointValid ((k, j, m), T, q, a) = (parser (T, m, k, unary 1, a)).1 := rfl
end
end MIPRE.QLD.PauliBinaryProgram

namespace MIPRE.QLD.PauliBinaryProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT PauliCL PauliAnswerProgram Introspection.PauliStageProgram
theorem fullAnswer_apply (k j m : Unary) (a : BitStr) :
    fullAnswer ((k, j, m), a) = PauliFullAnswerProgram.program (m, k, a) := rfl
end
end MIPRE.QLD.PauliBinaryProgram

namespace MIPRE.QLD.PauliBinaryProgram
noncomputable section
open Cost Cost.PolyTimeFun SAT PauliCL PauliAnswerProgram Introspection.PauliStageProgram
/-- On every full-length question payload, the actual raw program is exactly
the QLD acceptance relation after the proved basis and answer decoders. -/
theorem program_ofBits_iff (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j : ℕ) (hj : j ≤ k) (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier)
    (T U : Ty) (q r a b : BitStr)
    (hq : q.length = (3 * 2 ^ j + 3) * k)
    (hr : r.length = (3 * 2 ^ j + 3) * k) :
    program ((unary k, unary j, unary (2 ^ j)), (T, q, a), (U, r, b)) = true ↔
      endpointValid ((unary k, unary j, unary (2 ^ j)), T, q, a) = true ∧
      endpointValid ((unary k, unary j, unary (2 ^ j)), U, r, b) = true ∧
      accepts hm (questionOfBits k hk hodd j T q) (questionOfBits k hk hodd j U r)
        (decodeBits (shoupBinField k hk) (2 ^ j) 1 T a)
        (decodeBits (shoupBinField k hk) (2 ^ j) 1 U b) = true := by
  simp only [program, comp_apply, booleanInput, endpointProg, pair_apply,
    fst_apply, snd_apply, fieldsProg_ofBits k hk hodd _ _ q hq,
    fieldsProg_ofBits k hk hodd _ _ r hr, endpointValid_apply, questionOfBits]
  exact PauliBooleanProgram.program_raw_iff k hk j hj hm T U _ _ a b
end
end MIPRE.QLD.PauliBinaryProgram

namespace MIPRE.Introspection.AuxiliaryProgram
noncomputable section
open Cost Cost.PolyTimeFun CL.Detyping.Program
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)
open SourceCompiler (GuardInput inputQ inputR inputLeft inputRight leftParts rightParts readInput)
theorem andCheck_iff {α : Type*} [SizedEncoding α] (f g : PolyTimeFun α Bool) (x : α) :
    andCheck f g x = true ↔ f x = true ∧ g x = true := by
  simp only [andCheck, PolyTimeFun.ite_apply, const_apply]
  cases f x <;> simp
end
end MIPRE.Introspection.AuxiliaryProgram

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun CL.Detyping.Program AuxiliaryProgram
theorem canonical_encode (M : DecisionPreparation.Metadata) (clock : Unary) (N Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) (n : ℕ) (T U : Label) (x y a b : BitStr) :
    canonical (encode (n,T,x,U,y,a,b),M,clock,N,p,Q,R) = true := by
  simp [canonical, raw, readFields_encode, equal_iff]
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.SourcePadding.Program
noncomputable section
open Cost Cost.PolyTimeFun CL.Detyping.Program LowDegree.BinaryLinear AuxiliaryProgram
theorem dimension_correct (U : ClockedUniversalMachine) (ctx : AuxiliarySource.Context) (s : ℕ)
    (h : clockedResult (AuxiliarySource.source ctx)
      (encode (AuxiliarySource.index ctx, CL.Sampler.Query.dimension))
      (AuxiliarySource.budget ctx).length = .cons (encode true) (encode s)) :
    dimension U ctx = s := by
  simp only [dimension, comp_apply, pair_apply, const_apply, encoded_apply, ClockedQuery.run_apply]
  rw [h, treeTail_cons, readNat_encode]
end
end MIPRE.Introspection.SourcePadding.Program

namespace MIPRE.Introspection.SourcePadding.Program
noncomputable section
open Cost LowDegree.BinaryLinear AuxiliaryProgram
theorem queryContext_dimension (U : ClockedUniversalMachine) {ℓ lam n : ℕ}
    (V : Verifier ℓ) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (w : Bool) (j : ℕ) {Q : ℕ} (u : Fin Q → CL.𝔽₂) :
    dimension U (queryContext V lam n w j u) = V.sampler.dim (2 ^ n) := by
  apply dimension_correct
  simpa only [queryContext, AuxiliarySource.source, AuxiliarySource.index,
    AuxiliarySource.budget, Cost.PolyTimeFun.comp_apply, Cost.PolyTimeFun.fst_apply,
    Cost.PolyTimeFun.snd_apply, length_unary, SourceCompiler.dimensionResult] using
      SourceCompiler.bounded_dimensionResult V hV hn
end
end MIPRE.Introspection.SourcePadding.Program

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun CL.Detyping.Program AuxiliaryProgram
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)
theorem questionDimension_apply (z : Input) :
    questionDimension z = (3 * (parameters z).2.2.length + 3) * (parameters z).1.length := by
  have he := QLD.PauliBinaryProgram.coordinateCount_apply
    (parameters z).1 (parameters z).2.1 (parameters z).2.2
  simp only [questionDimension, ap₂_apply, comp_apply, pair_apply, fst_apply, const_apply,
    LowDegree.DegreeArithmetic.mulUnaryProg_apply, addUnary_apply, length_unary, Nat.zero_add]
  rw [he, length_unary]
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun CL.Detyping.Program AuxiliaryProgram
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)
theorem zeroPrefix_apply (z : Input) :
    zeroPrefix z = List.replicate (min (registerWidth z) ((leftBits z).length + (rightBits z).length))
      false := by
  simp only [zeroPrefix, comp_apply, map_apply, pair_apply, ap₂_apply, append_apply,
    DynamicParser.takeBits_apply]
  change (((leftBits z) ++ (rightBits z)).take (registerWidth z)).map
    (fun _ : Bool => false) = _
  have he (l : List Bool) : l.map (fun _ => false) = List.replicate l.length false := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simpa only [List.map_cons, List.length_cons, List.replicate_succ] using
        (congrArg (List.cons false) ih)
  rw [he, List.length_take, List.length_append]
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun CL.Detyping.Program AuxiliaryProgram
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)
theorem zeroPrefix_of_length (z : Input)
    (h : registerWidth z ≤ (leftBits z).length + (rightBits z).length) :
    zeroPrefix z = List.replicate (registerWidth z) false := by
  rw [zeroPrefix_apply, Nat.min_eq_left h]
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun CL.Detyping.Program AuxiliaryProgram
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)
theorem program_iff (U : ClockedUniversalMachine) (z : Input) :
    program U z = true ↔ canonical z = true ∧ questionLengths z = true ∧
      leftPauliFormat z = true ∧ rightPauliFormat z = true ∧
      pauli z = true ∧ auxiliary U z = true := by
  simp only [program, andCheck_iff]
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun CL.Detyping.Program AuxiliaryProgram
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)
theorem auxiliaryInput_apply (U : ClockedUniversalMachine) (z : Input) :
    auxiliaryInput U z =
      ((sourceContext z,
        ((registerWidth z, originalCutoff z, sourceDimension U z, sourceDecider z), parameters z)),
        (leftType z, leftBits z), (rightType z, rightBits z)) := rfl
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun CL.Detyping.Program AuxiliaryProgram
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)
theorem sourceContext_apply (z : Input) :
    sourceContext z = (budget z, sourceSampler z, sourceIndex z, false, 1, zeroPrefix z) := rfl
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun CL.Detyping.Program AuxiliaryProgram
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)
set_option maxRecDepth 4096 in
theorem pauli_apply (z : Input) :
    pauli z = if andCheck leftIsPauli rightIsPauli z then
      QLD.PauliBinaryProgram.program
        (parameters z, leftPauliPayload z, rightPauliPayload z) else true := rfl
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun SourcePadding.Program
set_option backward.isDefEq.respectTransparency false
theorem canonicalInput_fields (V : Verifier 7) (lam n Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) (T U : Label) (x y a b : BitStr) :
    leftType (canonicalInput V lam n Q R p T U x y a b) = T ∧
      rightType (canonicalInput V lam n Q R p T U x y a b) = U ∧
      leftBits (canonicalInput V lam n Q R p T U x y a b) = a ∧
      rightBits (canonicalInput V lam n Q R p T U x y a b) = b := by
  simp only [canonicalInput, leftType, rightType, leftBits, rightBits, raw, comp_apply,
    fst_apply, leftLabelField_encode, rightLabelField_encode,
    leftAnswerField_encode, rightAnswerField_encode, and_self]
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun SourcePadding.Program
set_option backward.isDefEq.respectTransparency false
theorem sourceContext_canonical (V : Verifier 7) (lam n Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) (T U : Label) (x y a b : BitStr)
    (hab : Q ≤ a.length + b.length) :
    sourceContext (canonicalInput V lam n Q R p T U x y a b) =
      queryContext V lam n false 0 (0 : Fin Q → CL.𝔽₂) := by
  have hz := zeroPrefix_of_length (canonicalInput V lam n Q R p T U x y a b)
    (by simpa only [canonicalInput_fields, registerWidth, resourceTail, canonicalInput,
      comp_apply, fst_apply, snd_apply, leftBits, rightBits, raw,
      leftAnswerField_encode, rightAnswerField_encode] using hab)
  rw [sourceContext_apply,hz]
  simp only [budget, sourceSampler, sourceIndex, resourceTail, metadata, registerWidth,
    canonicalInput, comp_apply, fst_apply, snd_apply, queryContext,
    CL.Detyping.toBits_zero, Nat.zero_add]
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun SourcePadding.Program
set_option backward.isDefEq.respectTransparency false
theorem auxiliaryInput_canonical (W : ClockedUniversalMachine) {lam n : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n) (Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) (T U : Label) (x y a b : BitStr)
    (hab : Q ≤ a.length + b.length) :
    auxiliaryInput W (canonicalInput V lam n Q R p T U x y a b) =
      AuxiliaryDecision.canonical V lam n Q R p T U a b := by
  have hc := sourceContext_canonical V lam n Q R p T U x y a b hab
  have hd : sourceDimension W (canonicalInput V lam n Q R p T U x y a b) =
      V.sampler.dim (2 ^ n) := by
    rw [sourceDimension, comp_apply, hc]
    exact queryContext_dimension W V hV hn false 0 0
  rw [auxiliaryInput_apply,hc,hd]
  simp only [AuxiliaryDecision.canonical, registerWidth, originalCutoff, sourceDecider,
    metadata, parameters, resourceTail, canonicalInput, leftType, rightType, leftBits,
    rightBits, raw, comp_apply, fst_apply, snd_apply, leftLabelField_encode,
    rightLabelField_encode, leftAnswerField_encode, rightAnswerField_encode]
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun AuxiliaryProgram SAT
set_option backward.isDefEq.respectTransparency false
variable (V : Verifier 7) (lam n Q R : ℕ) (p : PauliSamplerParameters.Parameters)
  (T U : Label) (x y a b : BitStr)
theorem canonical_canonicalInput :
    canonical (canonicalInput V lam n Q R p T U x y a b) = true :=
  canonical_encode _ _ _ _ _ _ _ _ _ _ _ _ _
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun AuxiliaryProgram SAT
set_option backward.isDefEq.respectTransparency false
variable (V : Verifier 7) (lam n Q R : ℕ) (p : PauliSamplerParameters.Parameters)
  (T U : Label) (x y a b : BitStr)
theorem questionLengths_canonicalInput :
    questionLengths (canonicalInput V lam n Q R p T U x y a b) = true ↔
      x.length = (3 * p.2.2.length + 3) * p.1.length ∧
      y.length = (3 * p.2.2.length + 3) * p.1.length := by
  rw [questionLengths, andCheck_iff]
  simp only [equal_iff, comp_apply, CL.Detyping.DeciderProgram.lengthNat_apply,
    questionDimension_apply, parameters, resourceTail, canonicalInput, fst_apply,
    snd_apply, leftQuestion, rightQuestion, raw, leftQuestionField_encode,
    rightQuestionField_encode]
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun AuxiliaryProgram SAT
set_option backward.isDefEq.respectTransparency false
variable (V : Verifier 7) (lam n Q R : ℕ) (p : PauliSamplerParameters.Parameters)
  (T U : Label) (x y a b : BitStr)
theorem leftPauliFormat_canonicalInput (t : QLD.Ty) :
    leftPauliFormat (canonicalInput V lam n Q R p (.inl t) U x y a b) =
      QLD.PauliBinaryProgram.endpointValid (p,t,x,a) := by
  simp only [leftPauliFormat, PolyTimeFun.ite_apply, leftIsPauli, comp_apply,
    finiteFunction_apply, leftType, raw, canonicalInput, fst_apply, leftLabelField_encode,
    isPauli, ↓reduceIte, pair_apply, leftPauliPayload, pauliLabel, leftQuestion,
    leftQuestionField_encode, leftBits, leftAnswerField_encode,
    parameters, resourceTail, snd_apply]
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun AuxiliaryProgram SAT
set_option backward.isDefEq.respectTransparency false
variable (V : Verifier 7) (lam n Q R : ℕ) (p : PauliSamplerParameters.Parameters)
  (T U : Label) (x y a b : BitStr)
theorem rightPauliFormat_canonicalInput (u : QLD.Ty) :
    rightPauliFormat (canonicalInput V lam n Q R p T (.inl u) x y a b) =
      QLD.PauliBinaryProgram.endpointValid (p,u,y,b) := by
  simp only [rightPauliFormat, PolyTimeFun.ite_apply, rightIsPauli, comp_apply,
    finiteFunction_apply, rightType, raw, canonicalInput, fst_apply, rightLabelField_encode,
    isPauli, ↓reduceIte, pair_apply, rightPauliPayload, pauliLabel, rightQuestion,
    rightQuestionField_encode, rightBits, rightAnswerField_encode,
    parameters, resourceTail, snd_apply]
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun AuxiliaryProgram SAT
set_option backward.isDefEq.respectTransparency false
variable (V : Verifier 7) (lam n Q R : ℕ) (p : PauliSamplerParameters.Parameters)
  (T U : Label) (x y a b : BitStr)
theorem pauli_canonicalInput (t u : QLD.Ty) :
    pauli (canonicalInput V lam n Q R p (.inl t) (.inl u) x y a b) =
      QLD.PauliBinaryProgram.program (p,(t,x,a),(u,y,b)) := by
  rw [pauli_apply]
  simp only [andCheck, PolyTimeFun.ite_apply, leftIsPauli, rightIsPauli, comp_apply,
    finiteFunction_apply, leftType, rightType, raw, canonicalInput, fst_apply,
    leftLabelField_encode, rightLabelField_encode, isPauli, ↓reduceIte,
    leftPauliPayload, rightPauliPayload, pair_apply, pauliLabel, leftQuestion,
    rightQuestion, leftQuestionField_encode, rightQuestionField_encode, leftBits,
    rightBits, leftAnswerField_encode, rightAnswerField_encode, parameters, resourceTail,
    snd_apply]
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun AuxiliaryProgram SAT
set_option backward.isDefEq.respectTransparency false
variable (V : Verifier 7) (lam n Q R : ℕ) (p : PauliSamplerParameters.Parameters)
  (T U : Label) (x y a b : BitStr)
omit p T U in
/-- Every actual Pauli-pair computation agrees with QLD on the decoded raw bytes. -/
theorem program_pauli_iff (W : ClockedUniversalMachine)
    (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier) (t u : QLD.Ty)
    (hx : x.length = (3 * 2 ^ j + 3) * k)
    (hy : y.length = (3 * 2 ^ j + 3) * k) :
    let p : PauliSamplerParameters.Parameters := (unary k,unary j,unary (2 ^ j))
    program W (canonicalInput V lam n Q R p (.inl t) (.inl u) x y a b) = true ↔
      QLD.PauliBinaryProgram.endpointValid (p,t,x,a) = true ∧
      QLD.PauliBinaryProgram.endpointValid (p,u,y,b) = true ∧
      QLD.accepts hm (QLD.PauliBinaryProgram.questionOfBits k hk hodd j t x)
        (QLD.PauliBinaryProgram.questionOfBits k hk hodd j u y)
        (QLD.PauliAnswerProgram.decodeBits (shoupBinField k hk) (2 ^ j) 1 t a)
        (QLD.PauliAnswerProgram.decodeBits (shoupBinField k hk) (2 ^ j) 1 u b) = true ∧
      auxiliary W (canonicalInput V lam n Q R p (.inl t) (.inl u) x y a b) = true := by
  dsimp only
  rw [program_iff, canonical_canonicalInput, questionLengths_canonicalInput,
    leftPauliFormat_canonicalInput, rightPauliFormat_canonicalInput, pauli_canonicalInput,
    QLD.PauliBinaryProgram.program_ofBits_iff k hk hodd j hj hm t u x y a b hx hy]
  simp only [length_unary, hx, hy, true_and]
  tauto
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun AuxiliaryProgram SAT
set_option backward.isDefEq.respectTransparency false
variable (V : Verifier 7) (lam n Q R : ℕ) (p : PauliSamplerParameters.Parameters)
  (T U : Label) (x y a b : BitStr)
omit p T U x y in
/-- The callback uses the same explicit full-register numbering as the semantic Pauli outcome. -/
theorem project_canonicalInput (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j m : ℕ) (W : QLD.Bas) (u : Label)
    (ha : (QLD.PauliAnswerProgram.parser (.pauli W,unary m,unary k,unary 1,a)).1 = true) :
    project (AuxiliaryDecision.canonical V lam n Q R (unary k,unary j,unary m)
      (.inl (.pauli W)) u a b) =
      CL.toBits (QLD.PauliFullAnswerProgram.registerVector (shoupSelfDualNormalBasis k hk hodd)
        (QLD.PauliFullAnswerProgram.decodedOutcome (shoupBinField k hk) m W a)) := by
  change (QLD.PauliBinaryProgram.fullAnswer ((unary k,unary j,unary m),a)).2 = _
  rw [QLD.PauliBinaryProgram.fullAnswer_apply,
    QLD.PauliFullAnswerProgram.program_raw k hk hodd m W a ha]
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.AuxiliaryAnswer
section
open Cost
variable {P PA V : Type*} {Q ℓ : ℕ}
/-- Every accepted auxiliary payload already contains one full register. -/
theorem valid_aux_length (R : ℕ) (t : AuxType ℓ) (w : Bool) (bs : BitStr)
    (h : Valid Q R (.inr (t,w) : QuestionType P ℓ) bs) : Q ≤ bs.length := by
  cases t with
  | introspect | sample =>
    rw [h.1, AnswerParser.pairBits_length]
    have hw := h.2.1
    omega
  | read | hide k =>
    rw [h.1, AnswerParser.tripleBits_length]
    have hw := h.2.1
    omega
end
end MIPRE.Introspection.AuxiliaryAnswer

namespace MIPRE.Introspection.DecisionKernel.Answer
noncomputable section
open Cost SAT
set_option backward.isDefEq.respectTransparency false
theorem rawProject_pauliDecode (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j m : ℕ) (W : QLD.Bas) (a : BitStr)
    (ha : (QLD.PauliAnswerProgram.parser (.pauli W,unary m,unary k,unary 1,a)).1 = true) :
    rawProject (unary k,unary j,unary m) (2 ^ m * k) a =
      pauliProject (shoupSelfDualNormalBasis k hk hodd)
        (pauliDecode (shoupBinField k hk) m (.inl (.pauli W)) a) := by
  rw [rawProject, QLD.PauliBinaryProgram.fullAnswer_apply,
    QLD.PauliFullAnswerProgram.program_raw k hk hodd m W a ha]
  simp only [CL.ofBits_toBits, pauliDecode, pauliLabel,
    QLD.PauliFullAnswerProgram.decodeBits_pauli, pauliProject]
end
end MIPRE.Introspection.DecisionKernel.Answer

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost SAT
set_option backward.isDefEq.respectTransparency false
theorem program_leftPauli_valid (W : ClockedUniversalMachine) (V : Verifier 7)
    (lam n Q R : ℕ) (p : PauliSamplerParameters.Parameters) (T : QLD.Ty) (U : Label)
    (x y a b : BitStr)
    (h : program W (canonicalInput V lam n Q R p (.inl T) U x y a b) = true) :
    QLD.PauliBinaryProgram.endpointValid (p,T,x,a) = true := by
  have hf := ((program_iff W _).mp h).2.2.1
  rwa [leftPauliFormat_canonicalInput] at hf
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost SAT
set_option backward.isDefEq.respectTransparency false
theorem program_rightPauli_valid (W : ClockedUniversalMachine) (V : Verifier 7)
    (lam n Q R : ℕ) (p : PauliSamplerParameters.Parameters) (T : Label) (U : QLD.Ty)
    (x y a b : BitStr)
    (h : program W (canonicalInput V lam n Q R p T (.inl U) x y a b) = true) :
    QLD.PauliBinaryProgram.endpointValid (p,U,y,b) = true := by
  have hf := ((program_iff W _).mp h).2.2.2.1
  rwa [rightPauliFormat_canonicalInput] at hf
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun SAT AuxiliaryAnswer
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
theorem program_auxiliary_check (W : ClockedUniversalMachine) {lam n : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n) (Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) (T U : Label) (x y a b : BitStr)
    (hab : Q ≤ a.length + b.length)
    (h : program W (canonicalInput V lam n Q R p T U x y a b) = true) :
    AuxiliaryDecision.check W (.pauli .X) (.pauli .Z) project
      (AuxiliaryDecision.canonical V lam n Q R p T U a b) = true := by
  have hh := ((program_iff W (canonicalInput V lam n Q R p T U x y a b)).mp h).2.2.2.2.2
  simp only [auxiliary, comp_apply] at hh
  rw [auxiliaryInput_canonical W V hV hn Q R p T U x y a b hab] at hh
  exact ((AuxiliaryDecision.guarded_iff (P := QLD.Ty) W (.pauli .X) (.pauli .Z) project
    (AuxiliaryDecision.canonical V lam n Q R p T U a b)).mp hh).2.2
end
end MIPRE.Introspection.DecisionKernel

namespace MIPRE.Introspection.DecisionKernel
noncomputable section
open Cost Cost.PolyTimeFun SAT AuxiliaryAnswer
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
theorem project_rawProject_canonical (V : Verifier 7) (lam n R : ℕ)
    (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j m : ℕ)
    (W : QLD.Bas) (U : Label) (a b : BitStr)
    (ha : (QLD.PauliAnswerProgram.parser (.pauli W,unary m,unary k,unary 1,a)).1 = true) :
    project (AuxiliaryDecision.canonical V lam n (2 ^ m * k) R
      (unary k,unary j,unary m) (.inl (.pauli W)) U a b) =
      CL.toBits (Answer.rawProject (unary k,unary j,unary m) (2 ^ m * k) a) := by
  rw [project_canonicalInput V lam n (2 ^ m * k) R a b k hk hodd j m W U ha,
    Answer.rawProject_pauliDecode k hk hodd j m W a ha]
  rfl
end
end MIPRE.Introspection.DecisionKernel

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Introspection.DecisionKernel
open Cost Cost.PolyTimeFun SAT AuxiliaryAnswer
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
theorem _root_.solution (W : ClockedUniversalMachine) {lam n : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier)
    (hs : V.sampler.dim (2 ^ n) ≤ 2 ^ (2 ^ j) * k)
    (hQ : 4 ≤ 2 ^ (2 ^ j) * k) (hR : 3 * ((2 ^ n)^lam) ≤ 2 ^ (2 ^ j) * k)
    (T U : Label) (x y a b : BitStr)
    (h : program W (canonicalInput V lam n (2 ^ (2 ^ j) * k) ((2 ^ n)^lam)
      (unary k,unary j,unary (2 ^ j)) T U x y a b) = true) :
    AuxiliaryQuotient.check (AuxiliaryDecision.padded V hs) (.pauli .X) (.pauli .Z)
      (Answer.rawProject (unary k,unary j,unary (2 ^ j)) (2 ^ (2 ^ j) * k))
      (AuxiliaryDecision.sourcePredicate V hs) (rawPauliCheck k hk hodd j hm x y) T U
      (decode (2 ^ (2 ^ j) * k) T a) (decode (2 ^ (2 ^ j) * k) U b) = true := by
  let p : PauliSamplerParameters.Parameters := (unary k,unary j,unary (2 ^ j))
  let Q := 2 ^ (2 ^ j) * k
  let R := (2 ^ n)^lam
  change program W (canonicalInput V lam n Q R p T U x y a b) = true at h
  have hf := program_auxiliary_facts W V lam n Q R p T U x y a b h
  have hlen := ((program_iff W _).mp h).2.1
  rw [questionLengths_canonicalInput] at hlen
  simp only [p,length_unary] at hlen
  have hDP : ∀ t u, T = .inl t → U = .inl u →
      rawPauliCheck k hk hodd j hm x y t u a b = true := by
    intro t u ht hu
    subst T U
    exact ((program_pauli_iff V lam n Q R x y a b W k hk hodd j hj hm t u
      hlen.1 hlen.2).mp h).2.2.1
  have hpa : ∀ t, (t = QLD.Ty.pauli .X ∨ t = .pauli .Z) → T = .inl t →
      project (AuxiliaryDecision.canonical V lam n Q R p T U a b) =
        CL.toBits (Answer.rawProject p Q a) := by
    intro t ht hT
    subst T
    have hv := program_leftPauli_valid W V lam n Q R p t U x y a b h
    rcases ht with rfl | rfl
    all_goals exact project_rawProject_canonical V lam n R k hk hodd j (2 ^ j) _ U a b hv
  have hpb : ∀ u, (u = QLD.Ty.pauli .X ∨ u = .pauli .Z) → U = .inl u →
      project (AuxiliaryDecision.canonical V lam n Q R p U T b a) =
        CL.toBits (Answer.rawProject p Q b) := by
    intro u hu hU
    subst U
    have hv := program_rightPauli_valid W V lam n Q R p T u x y a b h
    rcases hu with rfl | rfl
    all_goals exact project_rawProject_canonical V lam n R k hk hodd j (2 ^ j) _ T b a hv
  have hcap (hab : Q ≤ a.length + b.length) :
      AuxiliaryQuotient.check (AuxiliaryDecision.padded V hs) (.pauli .X) (.pauli .Z)
        (Answer.rawProject p Q) (AuxiliaryDecision.sourcePredicate V hs)
        (rawPauliCheck k hk hodd j hm x y) T U (decode Q T a) (decode Q U b) = true :=
    AuxiliaryDecision.check_raw_sound (P := QLD.Ty) W (.pauli .X) (.pauli .Z) project V hV hn hs hQ hR
      (Answer.rawProject p Q) (rawPauliCheck k hk hodd j hm x y) T U a b hpa hpb hDP
      (program_auxiliary_check W V hV hn Q R p T U x y a b hab h)
  rcases T with t | ⟨t,w⟩
  · rcases U with u | ⟨u,v⟩
    · have hd := hDP t u rfl rfl
      simp only [AuxiliaryAnswer.decode, AuxiliaryQuotient.check, TypedPredicate.fits,
        AuxiliaryQuotient.directed, Bool.and_true, Bool.true_and]
      by_cases htu : t = u
      · subst u
        have hab := hf.2.2 rfl
        subst b
        simpa using hd
      · simp [htu, hd]
    · exact hcap (by have := valid_aux_length R u v b hf.2.1; omega)
  · exact hcap (by have := valid_aux_length R t w a hf.1; omega)
end MIPRE.Introspection.DecisionKernel
