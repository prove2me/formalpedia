-- Prove2me | Definitions.hex_0d.hex_bf.Def_MIPRE_Background_Introspection_PauliSampler
-- name    : MIPRE_Background_Introspection_PauliSampler
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T06:55:59.993698+00:00
-- url     : https://prove2.me/theorems/0dbf8fb5-152b-4c07-bd56-52b71d3b45eb
-- title:
--   Definitions of PauliSampler: The canonical index-dependent executable Pauli sampler The field, selector, basis and question dimension are the…
-- statement:
--   The definitions of the module `MIPRE.Background.Introspection.PauliSampler` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The canonical index-dependent executable Pauli sampler. The field, selector, basis and question dimension are the canonical index-dependent choices. The sampler program computes these parameters from the index and calls the uniform query router. Its semantic family uses the effective Shoup self-dual basis, and all query contracts concern the actual numbered binary vectors. This is the canonical positive-index component. The final introspection compiler must wrap the detyped sampler with a zero-dimensional fallback at zero index (and zero boundedness parameter) to respect its all-index budget.
--
--   **Definitions** (7): `MIPRE.Introspection.PauliSampler.compiler` (The compiler copies only the binary encoding of the boundedness parameter.); `MIPRE.Introspection.PauliSampler.dimension`; `MIPRE.Introspection.PauliSampler.post`; `MIPRE.Introspection.PauliSampler.presentation`; `MIPRE.Introspection.PauliSampler.prog`; `MIPRE.Introspection.PauliSampler.route` (Route the index to parameter generation and retain the complete raw query.); `MIPRE.Introspection.PauliSampler.sampler` (The actual uniform three-level Pauli sampler at canonical parameters.).
--
--   **Embedded lemmas** (8): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `presentation_exactlyOn`, `prog_closed`, `prog_halts`, `prog_runs`, `query_factor`, `query_linear`, `query_marginal`, `registerPower_neZero`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Background.Introspection.PauliSampler` (`MIPRE/Background/Introspection/PauliSampler.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 211 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Background/Introspection/PauliSampler.lean; blueprint lem:intro-canonical-sampler

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/Introspection/PauliSampler.lean (definition bundle: declarations the uploaded statements rest on);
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
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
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
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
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
import Definitions.hex_a8.hex_5f.Def_MIPRE_Foundations_Introspection_PauliStageProg
import Definitions.hex_07.hex_7a.Def_MIPRE_Foundations_Introspection_PauliStageProg_B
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
import Definitions.hex_5c.hex_f6.Def_MIPRE_Background_QLD_BinaryBlocks
import Definitions.hex_52.hex_75.Def_MIPRE_Foundations_Introspection_PauliRowsProg
import Definitions.hex_2f.hex_a0.Def_MIPRE_Foundations_Introspection_PauliFactorProg
import Definitions.hex_6b.hex_22.Def_MIPRE_Background_QLD_SamplerQueryProgram
import Definitions.hex_85.hex_cd.Def_MIPRE_Background_QLD_PauliFactorPrograms
import Theorems.hex_51.hex_a5.Thm_MIPRE_CL_Detyping_Program_readNat_encode
import Theorems.hex_3a.hex_7b.Thm_MIPRE_Cost_Prog_routeOneCall_closed
import Theorems.hex_35.hex_d8.Thm_MIPRE_Cost_Prog_routeOneCall_indirect
import Theorems.hex_73.hex_93.Thm_MIPRE_Cost_hardcode_time
import Theorems.hex_44.hex_3f.Thm_MIPRE_Cost_hardcode_wellScoped
import Theorems.hex_41.hex_56.Thm_MIPRE_Introspection_PauliSamplerParameters_prog_closed
import Theorems.hex_5f.hex_f7.Thm_MIPRE_Introspection_PauliSamplerParameters_prog_runs
import Theorems.hex_76.hex_2e.Thm_MIPRE_Introspection_PauliSamplerParameters_registerPower_eq
import Theorems.hex_c8.hex_a4.Thm_MIPRE_Introspection_PauliSamplerParameters_registerPower_pos
import Theorems.hex_cc.hex_80.Thm_MIPRE_Introspection_PauliSamplerParameters_selectorBits_le_fieldBits
import Theorems.hex_2e.hex_73.Thm_MIPRE_QLD_PauliCL_ExplicitSeed_binaryPresentation_exactlyOn
import Theorems.hex_a2.hex_7e.Thm_MIPRE_QLD_PauliCL_SamplerProgram_query_dimension
import Theorems.hex_4b.hex_55.Thm_MIPRE_QLD_PauliCL_SamplerProgram_query_factor
import Theorems.hex_a1.hex_49.Thm_MIPRE_QLD_PauliCL_SamplerProgram_query_linear
import Theorems.hex_ba.hex_09.Thm_MIPRE_QLD_PauliCL_SamplerProgram_query_marginal
import Theorems.hex_32.hex_91.Thm_MIPRE_QLD_PauliCL_factorBits_correct
import Theorems.hex_ce.hex_1b.Thm_MIPRE_QLD_PauliCL_linearBits_correct
import Theorems.hex_3d.hex_3d.Thm_MIPRE_QLD_PauliCL_marginalBits_correct

/-! # The canonical index-dependent executable Pauli sampler

The field, selector, basis and question dimension are the canonical
index-dependent choices. The sampler program computes these parameters from
the index and calls the uniform query router. Its semantic family uses the
effective Shoup self-dual basis, and all query contracts concern the actual
numbered binary vectors.

This is the canonical positive-index component. The final introspection
compiler must wrap the detyped sampler with a zero-dimensional fallback at
zero index (and zero boundedness parameter) to respect its all-index budget.
-/

noncomputable section
namespace MIPRE.Introspection.PauliSampler
open Cost Cost.Prog Cost.PolyTimeFun CL CL.Detyping.Program SAT
open SourceCompiler PauliSamplerParameters QLD QLD.PauliCL

local instance registerPower_neZero (c lam n : ℕ) : NeZero (registerPower c lam n) :=
  ⟨by have := registerPower_pos c lam n; omega⟩

def dimension (c lam n : ℕ) : ℕ :=
  (3 * registerPower c lam n + 3) * fieldBits c lam n

def presentation (c : ℕ) (hc : 1 ≤ c) (he : Even c) (lam n : ℕ) (T : Ty) :
    CLFun 𝔽₂ (Fin (dimension c lam n)) 3 :=
  ExplicitSeed.binaryPresentation
    (SeedProgram.selector (shoupBinField (fieldBits c lam n) (fieldBits_pos c lam n))
      (selectorBits c lam n) (selectorBits_le_fieldBits hc lam n))
    (shoupSelfDualNormalBasis (fieldBits c lam n) (fieldBits_pos c lam n)
      (fieldBits_odd he lam n)) T

theorem presentation_exactlyOn (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (lam n : ℕ) (T : Ty) : (presentation c hc he lam n T).ExactlyOn Finset.univ :=
  ExplicitSeed.binaryPresentation_exactlyOn _ _ _

/-- Route the index to parameter generation and retain the complete raw query. -/
def route : PolyTimeFun Data (Bool × Data) :=
  (const true).pair (ap₂ treePair (encoded.comp (readNat.comp treeHead)) treeTail)

def post : PolyTimeFun (Data × Data) Data := ap₂ treePair snd fst

def prog (c lam : ℕ) : Prog :=
  .let_ (routeOneCall route (hardcode (PauliSamplerParameters.prog c) (encode lam)) post)
    QLD.PauliCL.SamplerProgram.query.code

theorem prog_closed (c lam : ℕ) : (prog c lam).WellScoped 1 :=
  ⟨routeOneCall_closed route (hardcode_wellScoped (PauliSamplerParameters.prog_closed c) _) post,
    QLD.PauliCL.SamplerProgram.query.closed.mono (by omega) _⟩

theorem prog_runs (c lam n : ℕ) (d : Data) : ∃ time,
    (prog c lam).Runs (.cons (encode n) d)
      (QLD.PauliCL.SamplerProgram.query (parameters c lam n, d)) time := by
  obtain ⟨t₁, h₁⟩ := PauliSamplerParameters.prog_runs c lam n
  have h₂ := hardcode_time (PauliSamplerParameters.prog_closed c) h₁
  obtain ⟨t₃, h₃⟩ := routeOneCall_indirect route
    (hardcode_wellScoped (PauliSamplerParameters.prog_closed c) _) post
    (.cons (encode n) d) (encode n) d (encode (parameters c lam n)) _
    (by simp [route, readNat_encode]) h₂
  have hout : post (d, encode (parameters c lam n)) =
      encode (parameters c lam n, d) := rfl
  rw [hout] at h₃
  obtain ⟨t₄, _, h₄⟩ := QLD.PauliCL.SamplerProgram.query.computes (parameters c lam n, d)
  exact ⟨_, Eval.let_ h₃
    (Eval.append_of_wellScoped h₄ QLD.PauliCL.SamplerProgram.query.closed _)⟩

theorem prog_halts (c lam n : ℕ) (d : Data) :
    Halts (prog c lam) (.cons (encode n) d) := by
  obtain ⟨t, ht⟩ := prog_runs c lam n d
  exact ⟨_, t, ht⟩

set_option backward.isDefEq.respectTransparency false in
theorem query_marginal (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (lam n : ℕ) (w : Player) (T : Ty) (r : ℕ) (z : BitStr)
    (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hz : z.length = dimension c lam n) :
    QLD.PauliCL.SamplerProgram.query
      (parameters c lam n, encode (TypedSampler.Query.atType T (.marginal w r z))) =
      encode (toBits (((presentation c hc he lam n T).truncate r).eval
        (ofBits (dimension c lam n) z))) := by
  rw [QLD.PauliCL.SamplerProgram.query_marginal]
  let b := shoupSelfDualNormalBasis (fieldBits c lam n) (fieldBits_pos c lam n)
    (fieldBits_odd he lam n)
  let x := (binaryVectorEquiv (m := 2 ^ selectorBits c lam n) b).symm
    (ofBits (dimension c lam n) z)
  have hx : toBits (binaryVectorEquiv b x) = z := by
    exact (congrArg CL.toBits ((binaryVectorEquiv b).apply_symm_apply _)).trans (toBits_ofBits hz)
  have hxe : binaryVectorEquiv b x = ofBits (dimension c lam n) z :=
    (binaryVectorEquiv b).apply_symm_apply _
  have h := marginalBits_correct (fieldBits c lam n) (fieldBits_pos c lam n)
    (fieldBits_odd he lam n) (selectorBits c lam n)
    (selectorBits_le_fieldBits hc lam n) T r hr1 hr3 x x
  dsimp only [b] at hx hxe
  rw [hx, hxe] at h
  apply congrArg encode
  simpa only [parameters, presentation, registerPower_eq] using h

set_option backward.isDefEq.respectTransparency false in
theorem query_linear (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (lam n : ℕ) (w : Player) (T : Ty) (r : ℕ) (u y : BitStr)
    (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hu : u.length = dimension c lam n) (hy : y.length = dimension c lam n) :
    QLD.PauliCL.SamplerProgram.query
      (parameters c lam n, encode (TypedSampler.Query.atType T (.linear w r u y))) =
      encode (toBits ((presentation c hc he lam n T).mapOfPrefix (r - 1)
        (ofBits (dimension c lam n) u) (ofBits (dimension c lam n) y))) := by
  rw [QLD.PauliCL.SamplerProgram.query_linear]
  let b := shoupSelfDualNormalBasis (fieldBits c lam n) (fieldBits_pos c lam n)
    (fieldBits_odd he lam n)
  let v := (binaryVectorEquiv (m := 2 ^ selectorBits c lam n) b).symm
    (ofBits (dimension c lam n) u)
  let x := (binaryVectorEquiv (m := 2 ^ selectorBits c lam n) b).symm
    (ofBits (dimension c lam n) y)
  have hv : toBits (binaryVectorEquiv b v) = u := by
    exact (congrArg CL.toBits ((binaryVectorEquiv b).apply_symm_apply _)).trans (toBits_ofBits hu)
  have hx : toBits (binaryVectorEquiv b x) = y := by
    exact (congrArg CL.toBits ((binaryVectorEquiv b).apply_symm_apply _)).trans (toBits_ofBits hy)
  have hve : binaryVectorEquiv b v = ofBits (dimension c lam n) u :=
    (binaryVectorEquiv b).apply_symm_apply _
  have hxe : binaryVectorEquiv b x = ofBits (dimension c lam n) y :=
    (binaryVectorEquiv b).apply_symm_apply _
  have h := linearBits_correct (fieldBits c lam n) (fieldBits_pos c lam n)
    (fieldBits_odd he lam n) (selectorBits c lam n)
    (selectorBits_le_fieldBits hc lam n) T r hr1 hr3 v x
  dsimp only [b] at hv hx hve hxe
  rw [hv, hx, hve, hxe] at h
  apply congrArg encode
  convert h using 1 <;> rfl

theorem query_factor (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (lam n : ℕ) (w : Player) (T : Ty) (r : ℕ) (u : BitStr)
    (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    QLD.PauliCL.SamplerProgram.query
      (parameters c lam n, encode (TypedSampler.Query.atType T (.factor w r u))) =
      encode (indicatorBits ((presentation c hc he lam n T).factorOfPrefix (r - 1)
        (ofBits (dimension c lam n) u))) := by
  rw [QLD.PauliCL.SamplerProgram.query_factor]
  apply congrArg encode
  exact factorBits_correct _ _ T (selectorBits c lam n) r hr1 hr3 _

/-- The actual uniform three-level Pauli sampler at canonical parameters. -/
def sampler (c : ℕ) (hc : 1 ≤ c) (he : Even c) (lam : ℕ) : TypedSampler 3 Ty where
  prog := prog c lam
  closed := prog_closed c lam
  dim := dimension c lam
  cl n _ := presentation c hc he lam n
  cl_exactlyOn n _ := presentation_exactlyOn c hc he lam n
  runs_dimension n := by
    obtain ⟨time, ht⟩ := prog_runs c lam n (encode (TypedSampler.Query.dimension : TypedSampler.Query Ty))
    rw [QLD.PauliCL.SamplerProgram.query_dimension] at ht
    exact ⟨time, by simpa only [parameters, length_unary, dimension, encode_prod] using ht⟩
  runs_marginal n w T r z hr1 hr3 hz := by
    obtain ⟨time, ht⟩ := prog_runs c lam n
      (encode (TypedSampler.Query.atType T (.marginal w r z)))
    exact ⟨time, by rw [query_marginal c hc he lam n w T r z hr1 hr3 hz] at ht; exact ht⟩
  runs_linear n w T r u y hr1 hr3 hu hy := by
    have huLen : u.length = dimension c lam n := by
      obtain ⟨x, rfl⟩ := hu
      exact length_toBits _
    obtain ⟨time, ht⟩ := prog_runs c lam n
      (encode (TypedSampler.Query.atType T (.linear w r u y)))
    exact ⟨time, by rw [query_linear c hc he lam n w T r u y hr1 hr3 huLen hy] at ht; exact ht⟩
  runs_factor n w T r u hr1 hr3 _ := by
    obtain ⟨time, ht⟩ := prog_runs c lam n
      (encode (TypedSampler.Query.atType T (.factor w r u)))
    exact ⟨time, by rw [query_factor c hc he lam n w T r u hr1 hr3] at ht; exact ht⟩
  halts := prog_halts c lam

/-- The compiler copies only the binary encoding of the boundedness parameter. -/
def compiler (c : ℕ) : PolyTimeFun ℕ Prog :=
  ClockSimulation.codeLet.comp
    (((ClockSimulation.codeRoute route post).comp
      ((PolyTimeFun.smn ℕ).comp ((const (PauliSamplerParameters.prog c)).pair (PolyTimeFun.id ℕ)))).pair
        (const QLD.PauliCL.SamplerProgram.query.code))

end MIPRE.Introspection.PauliSampler
end


