-- Prove2me | Definitions.hex_16.hex_55.Def_MIPRE_TM_CookLevin_ClassicalPcp
-- name    : MIPRE_TM_CookLevin_ClassicalPcp
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T05:52:04.14897+00:00
-- url     : https://prove2.me/theorems/1655fde6-5af1-47a6-8756-f8e00a87ecce
-- title:
--   Definitions of ClassicalPcp: The effective classical PCP for deciders The complete inhabitant uses Shoup's existing irreducible-polynomial contract
-- statement:
--   The definitions of the module `MIPRE.TM.CookLevin.ClassicalPcp` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The effective classical PCP for deciders. The complete inhabitant uses Shoup's existing irreducible-polynomial contract. Field elements have the polynomial-basis coefficient representation; the later effective self-dual normal basis remains a separate algorithmic construction.
--
--   **Definitions** (2): `MIPRE.TM.CookLevin.Pad.classicalPcpDecider` (The bespoke effective classical PCP theorem, with no additional proof assumptions.); `MIPRE.TM.CookLevin.Pad.parameterField`.
--
--   **Embedded lemmas** (4): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `classicalPcp_completeness`, `classicalPcp_soundness`, `parameterField_charP`, `verifyPcp_rawView_iff`.
--
--   **Formalization Note** The bundle is the module `MIPRE.TM.CookLevin.ClassicalPcp` (`MIPRE/TM/CookLevin/ClassicalPcp.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 165 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/TM/CookLevin/ClassicalPcp.lean; blueprint lem:pcp-completeness, lem:pcp-executable-tests, lem:pcp-soundness, thm:pcp-decider

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/TM/CookLevin/ClassicalPcp.lean (definition bundle: declarations the uploaded statements rest on);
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
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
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
import Mathlib.Analysis.Matrix.Order
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Computability.Language
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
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
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_91.hex_32.Def_MIPRE_Foundations_LowDegree_BinaryRepresentation
import Definitions.hex_c4.hex_67.Def_MIPRE_Foundations_LowDegree_BinaryPolynomial
import Definitions.hex_b7.hex_4a.Def_MIPRE_Foundations_LowDegree_BinaryConstants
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
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_1b.hex_5d.Def_MIPRE_Foundations_LowDegree_BinaryFold
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_4c.hex_88.Def_MIPRE_Foundations_Cost_SizeProgram
import Definitions.hex_a5.hex_a2.Def_MIPRE_Foundations_SAT_PcpFormat
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_0c.hex_e6.Def_MIPRE_Cslib_Foundations_Data_RelatesInSteps
import Definitions.hex_7d.hex_23.Def_MIPRE_Cslib_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_30.hex_06.Def_MIPRE_TM_MultiInput_Deterministic
import Definitions.hex_ea.hex_26.Def_MIPRE_TM_CookLevin_Local
import Definitions.hex_21.hex_e1.Def_MIPRE_Foundations_SAT_Tseitin
import Definitions.hex_24.hex_4a.Def_MIPRE_TM_CookLevin_Tableau
import Definitions.hex_ce.hex_39.Def_MIPRE_TM_Interp_Instr
import Definitions.hex_da.hex_04.Def_MIPRE_TM_Interp_Machine
import Definitions.hex_31.hex_4c.Def_MIPRE_TM_CookLevin_Layout
import Definitions.hex_37.hex_8e.Def_MIPRE_TM_CookLevin_FieldFml
import Definitions.hex_8b.hex_c7.Def_MIPRE_TM_CookLevin_Kinds
import Definitions.hex_17.hex_56.Def_MIPRE_TM_CookLevin_Families
import Definitions.hex_e7.hex_e7.Def_MIPRE_TM_CookLevin_Window
import Definitions.hex_3f.hex_59.Def_MIPRE_TM_CookLevin_FamilyFml
import Definitions.hex_09.hex_a8.Def_MIPRE_TM_Interp_Tape
import Definitions.hex_ef.hex_93.Def_MIPRE_TM_Interp_Reach
import Definitions.hex_b8.hex_9a.Def_MIPRE_TM_Interp_Routines
import Definitions.hex_17.hex_7c.Def_MIPRE_TM_Interp_Repr
import Definitions.hex_6a.hex_ba.Def_MIPRE_TM_Interp_CopyTree
import Definitions.hex_c5.hex_55.Def_MIPRE_TM_Interp_GetEnv
import Definitions.hex_64.hex_6d.Def_MIPRE_TM_Interp_Desc
import Definitions.hex_15.hex_83.Def_MIPRE_TM_Interp_Step
import Definitions.hex_fd.hex_a2.Def_MIPRE_TM_Interp_InputRoutines
import Definitions.hex_b4.hex_e3.Def_MIPRE_TM_Interp_Run
import Definitions.hex_03.hex_61.Def_MIPRE_Foundations_SAT_Table
import Definitions.hex_85.hex_ba.Def_MIPRE_TM_CookLevin_Params
import Definitions.hex_e5.hex_53.Def_MIPRE_TM_CookLevin_AnsEnd
import Definitions.hex_6f.hex_50.Def_MIPRE_TM_CookLevin_Index
import Definitions.hex_f6.hex_3c.Def_MIPRE_TM_CookLevin_Describer
import Definitions.hex_57.hex_97.Def_MIPRE_TM_CookLevin_LayoutProg
import Definitions.hex_8e.hex_5b.Def_MIPRE_TM_CookLevin_FieldProg
import Definitions.hex_ef.hex_fb.Def_MIPRE_TM_CookLevin_FamilyProg
import Definitions.hex_2d.hex_7b.Def_MIPRE_TM_CookLevin_DescProg
import Definitions.hex_ab.hex_fd.Def_MIPRE_TM_CookLevin_Semantics
import Definitions.hex_5d.hex_26.Def_MIPRE_TM_CookLevin_Correct
import Definitions.hex_21.hex_5e.Def_MIPRE_TM_CookLevin_Sound
import Definitions.hex_81.hex_b4.Def_MIPRE_TM_CookLevin_Sat
import Definitions.hex_e0.hex_91.Def_MIPRE_TM_CookLevin_Assemble
import Definitions.hex_3f.hex_6e.Def_MIPRE_TM_CookLevin_Link
import Definitions.hex_55.hex_4b.Def_MIPRE_TM_CookLevin_Decoupled
import Definitions.hex_23.hex_7b.Def_MIPRE_TM_CookLevin_DecoupledProg
import Definitions.hex_a7.hex_74.Def_MIPRE_Foundations_SAT_Padding
import Definitions.hex_fb.hex_4d.Def_MIPRE_Foundations_SAT_Rename
import Definitions.hex_e7.hex_04.Def_MIPRE_Foundations_SAT_PowerPadding
import Definitions.hex_16.hex_a3.Def_MIPRE_TM_CookLevin_Padded
import Definitions.hex_b9.hex_ac.Def_MIPRE_Foundations_SAT_GatePadding
import Definitions.hex_bf.hex_ce.Def_MIPRE_TM_CookLevin_ExactPadding
import Definitions.hex_7e.hex_14.Def_MIPRE_TM_CookLevin_PaddingParams
import Definitions.hex_37.hex_17.Def_MIPRE_TM_CookLevin_PcpParameters
import Definitions.hex_39.hex_fc.Def_MIPRE_TM_CookLevin_PcpPrepare
import Definitions.hex_05.hex_cd.Def_MIPRE_Foundations_SAT_GateProg
import Definitions.hex_28.hex_11.Def_MIPRE_Foundations_SAT_InputRouting
import Definitions.hex_c1.hex_a7.Def_MIPRE_Foundations_SAT_InputRoutingProg
import Definitions.hex_22.hex_44.Def_MIPRE_Foundations_SAT_CircuitArithmetization
import Definitions.hex_0b.hex_e9.Def_MIPRE_Foundations_SAT_GateFieldEval
import Definitions.hex_67.hex_d8.Def_MIPRE_Foundations_SAT_PcpFieldTests
import Definitions.hex_e7.hex_06.Def_MIPRE_Foundations_SAT_CircuitFieldEval
import Definitions.hex_b8.hex_03.Def_MIPRE_Foundations_LowDegree_FiniteVariables
import Definitions.hex_5f.hex_64.Def_MIPRE_Foundations_SAT_FiniteCircuitArithmetization
import Definitions.hex_b5.hex_9d.Def_MIPRE_Foundations_SAT_CircuitFieldCorrect
import Definitions.hex_10.hex_30.Def_MIPRE_TM_CookLevin_PcpVerifier
import Definitions.hex_be.hex_30.Def_MIPRE_Foundations_LowDegree_ZeroBasis
import Definitions.hex_72.hex_e0.Def_MIPRE_Foundations_SAT_PcpAlgebra
import Definitions.hex_d3.hex_29.Def_MIPRE_Foundations_SAT_PcpBlocks
import Definitions.hex_72.hex_d7.Def_MIPRE_TM_CookLevin_PcpClauses
import Definitions.hex_d2.hex_fb.Def_MIPRE_TM_CookLevin_PcpCircuit
import Definitions.hex_8b.hex_1a.Def_MIPRE_Foundations_SAT_FieldVectors
import Definitions.hex_c6.hex_48.Def_MIPRE_Foundations_SAT_PcpViewTests
import Definitions.hex_05.hex_0d.Def_MIPRE_TM_CookLevin_PcpBridge
import Theorems.hex_92.hex_03.Thm_MIPRE_SAT_PcpParams_completeness_of_describes
import Theorems.hex_7e.hex_70.Thm_MIPRE_SAT_PcpParams_soundness_of_describes
import Theorems.hex_2c.hex_c2.Thm_MIPRE_SAT_shoupBinField_charP
import Theorems.hex_65.hex_65.Thm_MIPRE_SAT_shoupRoot_equation
import Theorems.hex_16.hex_a6.Thm_MIPRE_SAT_shoupRoot_eval_eq_iff
import Theorems.hex_db.hex_6a.Thm_MIPRE_SAT_shoupRoot_eval_toBits
import Theorems.hex_85.hex_49.Thm_MIPRE_SAT_viewFormat_rawView
import Theorems.hex_7d.hex_ff.Thm_MIPRE_TM_CookLevin_Pad_fixedCircuit_describes
import Theorems.hex_9b.hex_d2.Thm_MIPRE_TM_CookLevin_Pad_fixedCircuit_inputs
import Theorems.hex_97.hex_af.Thm_MIPRE_TM_CookLevin_Pad_fixedCircuit_wellFormed
import Theorems.hex_d1.hex_7e.Thm_MIPRE_TM_CookLevin_Pad_innerDim_isPow
import Theorems.hex_28.hex_2b.Thm_MIPRE_TM_CookLevin_Pad_outerDim_isPow
import Theorems.hex_95.hex_de.Thm_MIPRE_TM_CookLevin_Pad_pcpParamsProg_apply
import Theorems.hex_5a.hex_71.Thm_MIPRE_TM_CookLevin_Pad_pcpParams_degree_pos
import Theorems.hex_e8.hex_47.Thm_MIPRE_TM_CookLevin_Pad_pcpParams_field_large
import Theorems.hex_74.hex_fe.Thm_MIPRE_TM_CookLevin_Pad_pcpParams_inner_dvd
import Theorems.hex_82.hex_8d.Thm_MIPRE_TM_CookLevin_Pad_pcpParams_odd
import Theorems.hex_8c.hex_ba.Thm_MIPRE_TM_CookLevin_Pad_pcpParams_outer
import Theorems.hex_e9.hex_3f.Thm_MIPRE_TM_CookLevin_Pad_pcpParams_outer_dvd
import Theorems.hex_57.hex_14.Thm_MIPRE_TM_CookLevin_Pad_two_mul_le_innerDim
import Theorems.hex_c2.hex_1e.Thm_MIPRE_TM_CookLevin_Pad_verifierTests_typed_iff
import Theorems.hex_17.hex_72.Thm_MIPRE_TM_CookLevin_Pad_verifyPcp_reject_invalid
import Theorems.hex_dc.hex_51.Thm_MIPRE_TM_CookLevin_Pad_verifyPcp_time_le
import Theorems.hex_e6.hex_f7.Thm_MIPRE_TM_CookLevin_Pad_verifyPcp_true_iff

attribute [instance] MIPRE.SAT.shoupBinField_charP

/-!
# The effective classical PCP for deciders

The complete inhabitant uses Shoup's existing irreducible-polynomial contract.
Field elements have the polynomial-basis coefficient representation; the later
effective self-dual normal basis remains a separate algorithmic construction.
-/

noncomputable section

namespace MIPRE.TM.CookLevin.Pad

open SAT Cost LowDegree

set_option maxRecDepth 4096

def parameterField (n T Q σ : ℕ) : BinField (pcpParams n T Q σ).k :=
  shoupAdmissibleField (pcpParams n T Q σ).k (pcpParams_odd n T Q σ)

instance parameterField_charP (n T Q σ : ℕ) : CharP (parameterField n T Q σ).carrier 2 :=
  shoupBinField_charP _ (pcpParams_degree_pos n T Q σ)

/-- On every low-degree proof view, raw acceptance is exactly the typed algebraic test. -/
theorem verifyPcp_rawView_iff (D : Prog) (n T Q σ : ℕ) (x y : BitStr)
    (hV : Valid D n T Q σ x y)
    (pf : PcpProof (pcpParams n T Q σ) (parameterField n T Q σ).carrier)
    (z : Fin (pcpParams n T Q σ).m' → (parameterField n T Q σ).carrier) :
    verifyPcp (pcpInput D n T Q σ x y
      (pf.rawView (parameterField n T Q σ) z).1 (pf.rawView (parameterField n T Q σ) z).2) = true ↔
      PcpAlgebra.TypedAccepts (clausePolynomial D n T Q σ x y hV) z (pf.ev z) := by
  have hf := viewFormat_rawView (parameterField n T Q σ) rfl pf z
  rw [verifyPcp_true_iff]
  simp only [hV, hf, true_and]
  exact verifierTests_typed_iff D n T Q σ x y hV (parameterField n T Q σ)
    (shoupRoot _ (pcpParams_degree_pos n T Q σ))
    (shoupRoot_equation _ (pcpParams_degree_pos n T Q σ))
    (shoupRoot_eval_toBits _ (pcpParams_degree_pos n T Q σ))
    (shoupRoot_eval_eq_iff _ (pcpParams_degree_pos n T Q σ)) z (pf.ev z).1 (pf.ev z).2

/-- Every accepted pair of answer prefixes admits the required raw PCP proof. -/
theorem classicalPcp_completeness (D : Decider) (n T Q σ : ℕ) (x y : BitStr)
    (hV : Valid D.prog n T Q σ x y) (ap bp : BitStr)
    (hap : ap.length ≤ T) (hbp : bp.length ≤ T) (hacc : D.AcceptsWithin n x y ap bp T) :
    ∃ pf : PcpProof (pcpParams n T Q σ) (parameterField n T Q σ).carrier,
      pf.g 0 = ldEnc (answerVec _ (pcpParams n T Q σ).m ap) ∧
      pf.g 1 = ldEnc (answerVec _ (pcpParams n T Q σ).m bp) ∧
      ∀ z, verifyPcp (pcpInput D.prog n T Q σ x y
        (pf.rawView (parameterField n T Q σ) z).1 (pf.rawView (parameterField n T Q σ) z).2) = true := by
  obtain ⟨pf, h₀, h₁, hv⟩ := (pcpParams n T Q σ).completeness_of_describes
    (F := (parameterField n T Q σ).carrier)
    (fixedCircuit D.prog n T Q σ x y) (fixedCircuit_wellFormed D.prog n T Q σ x y)
    (fixedCircuit_inputs D.prog n T Q σ x y) (fixedCircuit_variables D.prog n T Q σ x y hV)
    D n T x y ap bp (fixedCircuit_describes D n T Q σ x y hV) hap hbp hacc
  refine ⟨pf, h₀, h₁, fun z => ?_⟩
  exact (verifyPcp_rawView_iff D.prog n T Q σ x y hV pf z).mpr (hv z)

/-- Majority acceptance of any low-degree raw PCP proof decodes to accepted
answer prefixes and identifies both entire padded answer tapes. -/
theorem classicalPcp_soundness (D : Decider) (n T Q σ : ℕ) (x y : BitStr)
    (hV : Valid D.prog n T Q σ x y)
    (pf : PcpProof (pcpParams n T Q σ) (parameterField n T Q σ).carrier)
    (hmajority : (pcpParams n T Q σ).q ^ (pcpParams n T Q σ).m' <
      2 * (Finset.univ.filter
        (fun z : Fin (pcpParams n T Q σ).m' → (parameterField n T Q σ).carrier =>
          verifyPcp (pcpInput D.prog n T Q σ x y
            (pf.rawView (parameterField n T Q σ) z).1 (pf.rawView (parameterField n T Q σ) z).2) = true)).card) :
    ∃ ap bp : BitStr, ap.length ≤ T ∧ bp.length ≤ T ∧ D.AcceptsWithin n x y ap bp T ∧
      coded (pf.g 0) = answerVec _ (pcpParams n T Q σ).m ap ∧
      coded (pf.g 1) = answerVec _ (pcpParams n T Q σ).m bp := by
  let S := Finset.univ.filter
    (fun z : Fin (pcpParams n T Q σ).m' → (parameterField n T Q σ).carrier =>
      verifyPcp (pcpInput D.prog n T Q σ x y
        (pf.rawView (parameterField n T Q σ) z).1 (pf.rawView (parameterField n T Q σ) z).2) = true)
  have hcard : Fintype.card (parameterField n T Q σ).carrier = (pcpParams n T Q σ).q :=
    (parameterField n T Q σ).card_carrier
  apply (pcpParams n T Q σ).soundness_of_describes
    (fixedCircuit D.prog n T Q σ x y) (fixedCircuit_wellFormed D.prog n T Q σ x y)
    (fixedCircuit_inputs D.prog n T Q σ x y) (fixedCircuit_variables D.prog n T Q σ x y hV)
    D n T x y (fixedCircuit_describes D n T Q σ x y hV) pf
    (by rw [hcard]; exact pcpParams_field_large n T Q σ) S
  · intro z hz
    exact (verifyPcp_rawView_iff D.prog n T Q σ x y hV pf z).mp (Finset.mem_filter.mp hz).2
  · rw [hcard]
    exact hmajority

set_option maxHeartbeats 800000 in
/-- The bespoke effective classical PCP theorem, with no additional proof assumptions. -/
def classicalPcpDecider : PcpDecider where
  params := pcpParams
  fld := shoupAdmissibleField
  verify := verifyPcp
  paramsProg := pcpParamsProg
  paramsProg_eq := pcpParamsProg_apply
  odd_k := pcpParams_odd
  two_mul_le := fun _ T _ σ => two_mul_le_innerDim T σ
  m'_isPow := fun n T Q σ => by rw [pcpParams_outer]; exact outerDim_isPow n T Q σ
  m'_dvd_q := pcpParams_outer_dvd
  m_isPow := fun _ T _ σ => innerDim_isPow T σ
  m_dvd_q := pcpParams_inner_dvd
  reject_invalid := verifyPcp_reject_invalid
  time_le := verifyPcp_time_le
  completeness := classicalPcp_completeness
  soundness := classicalPcp_soundness

end MIPRE.TM.CookLevin.Pad

end


