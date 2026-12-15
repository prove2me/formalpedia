-- Prove2me | Definitions.hex_6d.hex_b3.Def_OAIQ840LP000
-- name    : OAIQ840LP000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T14:30:29.809271+00:00
-- url     : https://prove2.me/theorems/6db35a50-8e29-52be-bc1a-62c4ad2a16ee
-- title:
--   Definitions bundle OAIQ840LP000 of the split of OpenAI, The conjectures of Leopoldt and Gross-Kuz'min
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure`, `OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials`, `OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt` and `OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog`, carved from OpenAI's openai/math development (OpenAI, *The conjectures of Leopoldt and Gross-Kuz'min*, OpenAI Math Release, December 11, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2516 declarations of OpenAI's Lean: 2033 definitions, 57 inductive types or structures, 49 instances and 377 theorems. The definitions and types are `Finsupp.choose`, `IntermediateField.acl`, `IntermediateField.adjoinSet`, `Multiset.encoderOfCardBound`, `Multiset.tab`, `MvPolynomial.L1Aux.addNorm`, `MvPolynomial.coeffsSubring`, `MvPolynomial.hasse`, `MvPolynomial.hasseSeries`, `MvPolynomial.l1`, `MvPolynomial.radiusWeight`, `MvPolynomial.translate`, `OAI.NumberTheory.Transcendence.AGL`, `OAI.NumberTheory.Transcendence.AGL.act`, `OAI.NumberTheory.Transcendence.AGL.linear`, `OAI.NumberTheory.Transcendence.AGL.map`, `OAI.NumberTheory.Transcendence.AGL.shift`, `OAI.NumberTheory.Transcendence.AGL.sym`, `OAI.NumberTheory.Transcendence.Arith.BoxBound`, `OAI.NumberTheory.Transcendence.Arith.Dioph.Bi`, `OAI.NumberTheory.Transcendence.Arith.Dioph.BiInt`, `OAI.NumberTheory.Transcendence.Arith.Dioph.FixedBi`, `OAI.NumberTheory.Transcendence.Arith.Dioph.Paths`, `OAI.NumberTheory.Transcendence.Arith.Elim.Holds`, `OAI.NumberTheory.Transcendence.Arith.Elim.atTuple`, `OAI.NumberTheory.Transcendence.Arith.Elim.resultant`, `OAI.NumberTheory.Transcendence.Arith.Elim.snoc`, `OAI.NumberTheory.Transcendence.Arith.Emb`, `OAI.NumberTheory.Transcendence.Arith.Emb.Budget`, `OAI.NumberTheory.Transcendence.Arith.Emb.Stage`, `OAI.NumberTheory.Transcendence.Arith.Emb.Stage.approx`, `OAI.NumberTheory.Transcendence.Arith.Emb.Stage.lift`, `OAI.NumberTheory.Transcendence.Arith.Emb.abv`, `OAI.NumberTheory.Transcendence.Arith.Emb.arch`, `OAI.NumberTheory.Transcendence.Arith.Emb.cHom`, `OAI.NumberTheory.Transcendence.Arith.Emb.comap`, `OAI.NumberTheory.Transcendence.Arith.Emb.contribution`, `OAI.NumberTheory.Transcendence.Arith.Emb.descend`, `OAI.NumberTheory.Transcendence.Arith.Emb.galois`, `OAI.NumberTheory.Transcendence.Arith.Emb.light` and 2050 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Arith_Adelic_Defs`, `Transcendence_Arith_Adelic_Often`, `Transcendence_Arith_AlgHeight_Defs`, `Transcendence_Arith_AlgHeight_Degree`, `Transcendence_Arith_AlgHeight_Logs`, `Transcendence_Arith_AlgHeight_Mv`, `Transcendence_Arith_AlgHeight_Operations`, `Transcendence_Arith_AlgHeight_Orbit`, `Transcendence_Arith_Diophantine_Bounds`, `Transcendence_Arith_Diophantine_Defs`, `Transcendence_Arith_Diophantine_Eliminate`, `Transcendence_Arith_Diophantine_Fixed`, `Transcendence_Arith_Diophantine_Transfer`, `Transcendence_Arith_Galois`, `Transcendence_Arith_Geometry_Transfer`, `Transcendence_Arith_Lcm`, `Transcendence_Arith_Often`, `Transcendence_Arith_Place_Budget`, `Transcendence_Arith_Place_Defs`, `Transcendence_Arith_Place_Padic`, `Transcendence_Arith_Place_Product`, `Transcendence_Arith_Place_Value`, `Transcendence_Arith_SUnit`, `Transcendence_Arith_Scl_Pack`, `Transcendence_Arith_Scl_Rules`, `Transcendence_Arith_Scl_Simplex`, `Transcendence_Basic`, `Transcendence_Compiler_Actions`, `Transcendence_Compiler_Basic`, `Transcendence_Compiler_Core_Encode`, `Transcendence_Compiler_Core_Extract`, `Transcendence_Compiler_Core_Idle`, `Transcendence_Compiler_Core_Numeric`, `Transcendence_Compiler_Core_Pack`, `Transcendence_Compiler_Packing`, `Transcendence_Compiler_Samples`, `Transcendence_Compiler_Slots_Packing`, `Transcendence_Compiler_Spec`, `Transcendence_Drive_AGL`, `Transcendence_Drive_Defs`, `Transcendence_Fields_Core`, `Transcendence_Groups_RSys_Matrix`, `Transcendence_MatrixApprox_Basic`, `Transcendence_MatrixApprox_Coords`, `Transcendence_MatrixApprox_Defs`, `Transcendence_MatrixApprox_Factor`, `Transcendence_MixedTate_Kalman`, `Transcendence_MixedTate_Kalman_Game`, `Transcendence_MixedTate_Kalman_Reach`, `Transcendence_MixedTate_LoopD_Lower`, `Transcendence_MixedTate_LoopD_World`, `Transcendence_MixedTate_LoopD_WorldProof`, `Transcendence_Mobile_Algebra`, `Transcendence_Mobile_Basic`, `Transcendence_Mobile_Carry`, `Transcendence_Mobile_Clock`, `Transcendence_Mobile_Costs`, `Transcendence_Mobile_Graph`, `Transcendence_Mobile_Ideal`, `Transcendence_Mobile_Machine`, `Transcendence_Mobile_Scales`, `Transcendence_Mobile_Spec`, `Transcendence_MumfordTate_L_Tape`, `Transcendence_Shared_Batcher`, `Transcendence_Shared_Grid_Mv`, `Transcendence_Shared_Grid_Vandermonde`, `Transcendence_Shared_MvPolynomial_Coefficient`, `Transcendence_Shared_MvPolynomial_CoeffsSubring`, `Transcendence_Shared_MvPolynomial_Hasse`, `Transcendence_Shared_MvPolynomial_Norm`, `Transcendence_Shared_MvPolynomial_Support`, `Transcendence_Shared_PolyAction_Basic`, `Transcendence_Shared_PolyAction_Coords`, `Transcendence_Shared_PolyAction_Defs`, `Transcendence_Shared_Rank`, `Transcendence_Shared_ZariskiCurve`, `Transcendence_Tensor_Diagonal_GrammarSocket`, `Transcendence_Tensor_Diagonal_Soup`, `Transcendence_Tensor_Sensor_Game`, `Transcendence_Tensor_Sensor_Gate`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ840LP003`, `OAIQ840LP004`, `OAIQ840LP005` and `OAIQ840LP006`; the statements `OAI.NumberTheory.Transcendence.Arith.FiniteTransfer.assembled`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.chargeInv`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.ratioLe`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_succ`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowTwo`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.liftLe`, `OAI.NumberTheory.Transcendence.Arith.Scl.liftLt`, `OAI_NumberTheory_Transcendence_Compiler_Principle_assembled`, `OAI.NumberTheory.Transcendence.Compiler.Samples.Resolves.mono`, `OAI.NumberTheory.Transcendence.Compiler.Samples.covered_of_hyperplanes`, `OAI.NumberTheory.Transcendence.Compiler.Strategy.terminal_of_expands`, `OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled`, `OAI_NumberTheory_Transcendence_LoopD_WorldScales_assemblyStep`, `OAI.NumberTheory.Transcendence.MatrixApprox.Near.mono` and `OAI.NumberTheory.Transcendence.MatrixApprox.Near.refl`; the proofs of `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.chargeInv`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.ratioLe`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_succ`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowTwo`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.liftLe`, `OAI.NumberTheory.Transcendence.Arith.Scl.liftLt`, `OAI.NumberTheory.Transcendence.Compiler.Samples.Resolves.mono`, `OAI.NumberTheory.Transcendence.Compiler.Samples.covered_of_hyperplanes`, `OAI.NumberTheory.Transcendence.Compiler.Strategy.terminal_of_expands`, `OAI.NumberTheory.Transcendence.MatrixApprox.Near.mono`, `OAI.NumberTheory.Transcendence.MatrixApprox.Near.refl` and `OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt`.
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross-Kuz'min, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.MinMax
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod

section
-- module Solutions.OAIQ840LP.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- Mathlib d13f23b's `MvPolynomial.monomial_mul_monomial`; ours is `MvPolynomial.monomial_mul`. -/
theorem _root_.MvPolynomial.monomial_mul_monomial {σ R : Type*} [CommSemiring R] {s s' : σ →₀ ℕ}
    {a b : R} : MvPolynomial.monomial s a * MvPolynomial.monomial s' b =
      MvPolynomial.monomial (s + s') (a * b) := MvPolynomial.monomial_mul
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
-- module Solutions.OAIQ840LP.Transcendence_Arith_Adelic_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

section

-- Kept local; one may re-enable in client code.
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
attribute [local instance] primes_fact

/-- Algebraic closure of the corresponding completion of ℚ.
Reduces to `ℂ`/`PadicAlgCl` when the place has constructor form. -/
abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val

/-- Completed algebraic closure; reduces to `ℂ`/`PadicComplex`.
As usual with Mathlib's completion, watch out for diamonds for `SMul ℚ` and
`Algebra ℤ`. E.g., `eval₂` with `Int.castRingHom` may work better than `aeval`
for integer coefficients. -/
abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]

section
variable (p : Option Nat.Primes)

instance instNontriviallyNormedFieldClosureAt : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
instance instNontriviallyNormedFieldCompletedAt : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance

instance instCharZeroClosureAt : CharZero (closureAt p) := by cases p <;> infer_instance
instance instCharZeroCompletedAt : CharZero (completedAt p) := by cases p <;> infer_instance

instance instIsAlgClosedClosureAt : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
instance instIsAlgClosedCompletedAt : IsAlgClosed (completedAt p) := by cases p <;> infer_instance

instance instCompleteSpaceCompletedAt : CompleteSpace (completedAt p) := by cases p <;> infer_instance

instance instNormedAlgebraClosureAtCompletedAt : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance

end

/-- Embeddings into algebraic closures of completions of ℚ. -/
structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom

def abv : AbsoluteValue K ℝ := NumberField.place v.hom

@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl

/-- For losses at archimedean places only. -/
def arch (c : ℝ) : ℝ := if v.base = none then c else 0

@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]

def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩

section
variable (f : K →+* L) (w : Emb L)

@[simp] lemma base_comap : (w.comap f).base = w.base := rfl

@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl

@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl

end

/-- The domain of monotonicity we use: place costs dominated by summable functions
on rational places. -/
def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base

end Emb

end

namespace Emb

/-! ## A linear summation functional -/

open Filter Topology

section
variable {ι : Type*} (l : Filter ι) [l.NeBot]

lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)

def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose

end

/-! ## Restricting embeddings -/

open scoped BigOperators

section

variable {E F A : Type*} [Field E] [Field F] [Field A]

/-- An embedding into an algebraically closed field extends across an algebraic extension. -/
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩

end

/-! ## Local mean via finite subextensions -/

variable (K : Type*) [Field K] [CharZero K]

structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field

namespace Stage

variable {K}

instance instNumberFieldSubtypeMemIntermediateFieldRatField (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd

instance instNonempty : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩

instance instPreorder : Preorder (Stage K) := Preorder.lift field

instance instIsDirectedOrder : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩

variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]

def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose

variable [CharZero A]

def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm

end Stage

variable [Algebra.IsAlgebraic ℚ K]

/-- Averaging over all embeddings at a fixed rational place.

For each finite subextension we average over one lift of each of its embeddings.
Pass to an ultrafilter limit over finite subextensions, giving a mean on bounded
functions. Extend linearly without any requirements to all functions.
-/
def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))

variable {K} {p : Option Nat.Primes}

/-! ## Global mean -/

/-- Contribution at the rational place p. -/
@[expose] def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))

variable (K) in
/-- A linear functional summing local means whenever these are summable. -/
def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))

end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common field -/

namespace OAI.NumberTheory.Transcendence

/-- The algebraic numbers, inside ℂ. Use `↥qbar` or just `qbar` as type. -/
noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

-- Bridge for instance synthesis with the default ℚ-algebra instance (diamond
-- with the IntermediateField instance; defeq at default transparency).
instance instIsAlgClosureRatSubtypeComplexMemIntermediateFieldQbar : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ

end OAI.NumberTheory.Transcendence
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Galois
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

/-! ### Global groups -/

/-- Absolute Galois group of the rationals, using `qbar`. -/
abbrev GQ := Gal(qbar/ℚ)

variable (K : IntermediateField ℚ ℂ)

/-- The algebraic part of a complex field. -/
def qPart : IntermediateField ℚ qbar := K.comap qbar.val

@[simp]
theorem mem_qPart {x : qbar} : x ∈ qPart K ↔ (x : ℂ) ∈ K := Iff.rfl

/-- Subgroup of the absolute Galois group fixing the algebraic numbers in `K`. -/
def GK : Subgroup GQ := (qPart K).fixingSubgroup

@[simp]
theorem fixedField_GK : fixedField (GK K) = qPart K :=
  InfiniteGalois.fixedField_fixingSubgroup _

@[simp]
theorem qPart_map (L : IntermediateField ℚ qbar) : qPart (L.map qbar.val) = L :=
  IntermediateField.comap_map ..

@[simp]
theorem GK_map (L : IntermediateField ℚ qbar) : GK (L.map qbar.val) = L.fixingSubgroup := by
  rw [GK, qPart_map]

@[simp]
theorem qPart_bot : qPart ⊥ = ⊥ := by
  simpa using qPart_map ⊥

@[simp]
theorem GK_bot : GK ⊥ = ⊤ := by simp [GK]

@[simp]
theorem qPart_qbar : qPart qbar = ⊤ := by
  exact top_unique (fun x _ => x.prop)

@[simp]
theorem GK_qbar : GK qbar = ⊥ := by simp [GK]

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

theorem nf_le_qbar : K ≤ qbar := le_algebraicClosure ℚ ℂ K

/-- Inclusion into the algebraic numbers. -/
def inclQbar : K →ₐ[ℚ] qbar := inclusion (nf_le_qbar K)

@[simp]
theorem coe_inclQbar (x : K) : (inclQbar K x : ℂ) = x := rfl

/-- Identification with the algebraic part. -/
def equivQPart : K ≃ₐ[ℚ] qPart K where
  __ := (inclQbar K).codRestrict (qPart K).toSubalgebra (fun x => x.prop)
  invFun x := ⟨x.1.1, x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_equivQPart (x : K) : (equivQPart K x : qbar) = inclQbar K x := rfl

variable (L : IntermediateField ℚ ℂ) [NumberField L]

@[simp]
theorem map_qPart : (qPart K).map qbar.val = K := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
    fun hx => ⟨inclQbar K ⟨x, hx⟩, hx, rfl⟩⟩

end Finite

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Often
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Positive proportions of Galois conjugates

`Often δ P` says that a property holds for all members of some clopen set of the
absolute Galois group of Haar mass at least `δ`. This formulation (as opposed to
requiring only an outer measure bound) facilitates product formula arguments with
arbitrary extensions of averaging on cylinders.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith

open MeasureTheory


namespace Often

scoped instance measurableSpaceGQ : MeasurableSpace GQ := borel GQ
scoped instance instBorelSpaceGQ : BorelSpace GQ := ⟨rfl⟩

end Often
open scoped Often

abbrev haarGQ : Measure GQ := Measure.haarMeasure ⊤

instance instIsProbabilityMeasureGQHaarGQ : IsProbabilityMeasure haarGQ :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

def Often (δ : ℝ) (P : GQ → Prop) : Prop :=
  ∃ s : Set GQ, IsClopen s ∧ δ ≤ haarGQ.real s ∧ ∀ g ∈ s, P g

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Adelic_Often
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Agreement of adelic embedding means and Haar measure on Galois clopens

In particular, this gives a convenient way to apply the product formula when
an archimedean or local predicate holds `Often`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith
open MeasureTheory

open scoped Often

namespace Emb

lemma exists_comp_galois {L : Type*} [Field L] [CharZero L] (κ σ : qbar →+* L) :
    ∃ g : GQ, κ.comp (g : qbar →+* qbar) = σ := by
  let := κ.toAlgebra
  let f : qbar →ₐ[ℚ] L := { σ with commutes' := by simp }
  exact ⟨f.restrictNormal' qbar,
    RingHom.ext (f.restrictNormal_commutes qbar)⟩

variable (p : Option Nat.Primes) (κ : qbar →+* completedAt p)

theorem exists_desc :
    ∃ σ : qbar →+* closureAt p, (algebraMap _ _).comp σ = κ := by
  let σ : qbar →ₐ[ℚ] closureAt p := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_comp_galois ((algebraMap _ _).comp σ.toRingHom) κ
  exact ⟨σ.toRingHom.comp (g : qbar →+* qbar), hg⟩

def descend : qbar →+* closureAt p := (exists_desc p κ).choose

/-- The embedding into the local algebraic closure associated to `κ ∘ g`. -/
@[expose] def galois (g : GQ) : Emb qbar :=
  ⟨p, (descend p κ).comp (g : qbar →+* qbar)⟩

@[simp] lemma base_galois (g : GQ) : (galois p κ g).base = p := rfl

end Emb

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_AlgHeight_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute logarithmic Weil heights of algebraic data in an arbitrary ambient field

These definitions support Diophantine measures on complex tuples (P1, P2, P4) and
`p`-adic tuples (P5). Indices need not be finite as long as the range is:
for example one can apply `affineHeight` to a polynomial coefficient function.
Natural logarithms throughout; to convert the height to bits divide by `Real.log 2`.

A height here should be used only for families with finite range of elements algebraic
over ℚ; elsewhere consider it junk. We specify it directly via the number field generated
by the entries. Field-independence (invariance when computing the normalized height
in any larger number field) is a theorem, not part of the definition.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

variable {K ι : Type*} [Field K] [CharZero K]

/-- Degree of the field generated by the family over ℚ (returns 0 if infinite). -/
def jointDegree (x : ι → K) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))

open Classical in
/-- Absolute logarithmic projective height, computed as Mathlib's height over the
field generated by the entries, divided by the degree of that field. The zero family
is assigned height 0. -/
def projectiveHeight (x : ι → K) : ℝ :=
  let F := IntermediateField.adjoin ℚ (Set.range x)
  if h : (Set.range x).Finite ∧ NumberField F then
    letI : NumberField F := h.2
    let y : ι → F := fun i ↦ ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    Height.logHeight y / jointDegree x
  else 0

/-- Absolute logarithmic affine height (projective height after adjoining 1). -/
def affineHeight (x : ι → K) : ℝ :=
  projectiveHeight (fun i ↦ Option.elim i 1 x)

/-- Absolute logarithmic height. -/
def height (x : K) : ℝ := affineHeight (fun _ : Unit ↦ x)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_AlgHeight_Degree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree for families of algebraic numbers

The tuples need not be finite so long as their range is, allowing for example
families of all coefficients of sparse polynomials.

In applications over subfields of ℂ one may find
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`
helps align `Algebra ℚ` instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

variable {ι κ : Type*}

open IntermediateField

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x : ι → K} {y : κ → K}

/-- The field generated by the family over ℚ. -/
def jointField (x : ι → K) : IntermediateField ℚ K := adjoin ℚ (Set.range x)

lemma mem_jointField (x : ι → K) (i : ι) : x i ∈ jointField x :=
  subset_adjoin ℚ _ ⟨i, rfl⟩

/-- The family considered as living in its own field. -/
def jointRep (x : ι → K) (i : ι) : jointField x := ⟨x i, mem_jointField x i⟩

@[simp] lemma coe_jointRep (x : ι → K) (i : ι) : (jointRep x i : K) = x i := rfl

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

/-- Finite places, represented as prime ideals. Use the abbrev to
enable dot notation. -/
abbrev FinPlace := HeightOneSpectrum (𝓞 K)

/-- A place of a number field. -/
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)

variable {K}
variable {L : Type*} [Field L] [NumberField L]

namespace FinPlace

variable (v : FinPlace K)

/-- The rational prime below a prime. -/
def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩

lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _

lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff

lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]

lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]

lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

abbrev place : Place K := .fin v

/-- Absolute ramification index. -/
def e : ℕ := v.asIdeal.ramificationIdx ℤ

/-- Absolute inertia degree. -/
def f : ℕ := v.asIdeal.inertiaDeg ℤ

def deg : ℕ := v.e * v.f

lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..

lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..

lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos

/-- The Mathlib finite place (alternative absolute value normalization). -/
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v

lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))

/-- The absolute value extending the usual p-adic one. For Mathlib's
normalization `v.mathlib`, take this to the power `v.deg`. -/
def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)

lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'

lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'

/-- Restrict a finite place along a field embedding. -/
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w

omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl

@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm

end FinPlace

/-- A finite place of specified residue characteristic `p`. -/
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}

variable {p : ℕ}

namespace PPlace

def place (v : PPlace K p) : Place K := .fin v.val

def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩

end PPlace

namespace Place

variable (v : Place K)

/-- Normalized to extend the usual absolute values on ℚ. -/
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv

def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg

/-- The place of ℚ below this place (`none` denotes infinity). -/
def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime

def IsInf : Prop := v.base = none

def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)

section
variable (w : InfinitePlace K) (z : FinPlace K)

@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl

end

lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean

end Place

lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x

namespace Place

variable (v : Place K)

/-- Wrapped completion of K. -/
structure Completion where
  toRaw : AbsoluteValue.Completion v.abv

def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cast of a rational in place completions is defined by composing
with the map from K. This avoids a diamond for the ℚ-algebra instance in
the special case K = ℚ. -/
instance instNormedFieldCompletion : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }

def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

instance instAlgebraCompletion : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }

instance instCharZeroCompletion : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl

instance instCompleteSpaceCompletion : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance

@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)

lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩

lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b

instance instIsUltrametricDistCompletionFin (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
instance instIsUltrametricDistCompletionPlace (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)

section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)

include hf

omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)

/-- Extend a norm-preserving embedding to completion. -/
def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom

lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry

@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)

@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0

end

end Place

namespace PPlace
variable (v : PPlace K p)

@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

/-- Inverse norm of a uniformizer, i.e. the smallest value > 1. -/
def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹

lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))

lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step

lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'

lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]

lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step

/-- Translate a valuation into a normalized absolute value. -/
def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)

lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _

lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h

lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]

@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl

@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]

@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n

lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]

lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]

lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1

lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)

lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]

lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property

lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]

lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]

lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)

lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩

end FinPlace

lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top

namespace FinPlace

variable (v : FinPlace K)

lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw

lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))

lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩

lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x

@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl

end FinPlace

namespace PPlace

@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..

lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩

lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective

end PPlace

lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]

instance instSubsingletonPPlaceRat : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩

namespace Place

variable (v : Place K)

lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)

open Filter

lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩

lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]

lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le

end Place

lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim

instance instFintypePPlace : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Padic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite places, embeddings and completions

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* Normed ℚ_p-algebra and finite dimensionality.
* Local-global correspondence of embeddings.
* `PPlace.finrank` and `PPlace.card_fiber` both giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace PPlace

variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]

lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]

/-- Place induced by an embedding to an ultrametric field over ℚ_p. -/
def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose

@[simp] lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]

variable {p}

lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp

@[simp] lemma comap_ofHom (σ : L →+* F) (f : K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp)).symm

abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ

instance instNonempty : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩

variable (v : PPlace K p)

lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm

lemma exists_padicMap :
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm

instance instNormedAlgebraPadicCompletionPlace : NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra := v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y := by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul, v.exists_padicMap.choose_spec]

variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)

instance instFiniteDimensionalPadicCompletionPlace : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩

instance proper : ProperSpace v.place.Completion :=
  FiniteDimensional.proper ℚ_[p] _

lemma continuous_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) : Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional

lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)

lemma ofHom_restrict (τ : v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy

lemma algHom_ext {τ₁ τ₂ : v.place.Completion →ₐ[ℚ_[p]] F}
    (h : ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)

/-- Extend a field embedding to a completion. -/
def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose

@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x

variable (F) in
def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Product
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open Function

namespace Emb

attribute [local instance] primes_fact

/-- Place induced by an embedding. -/
def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place

@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)

@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)

end Emb

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_AlgHeight_Logs
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates and the product formula for embeddings

We use bounds of the form `v.abv x ≤ exp a` (rather than `log (v.abv x) ≤ a`,
to avoid problems at zero). This file gives elementary ways of combining
such bounds, and introduces local contributions to height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)

/-! ## Local estimates -/

/-! ## Product formula and integrality -/

/-! ## Local contributions -/

/-- Local log-sup (0 for the zero tuple). -/
def logs (x : ι → K) : ℝ := log (⨆ i, v.abv (x i))

/-- Local log-sup with 1 adjoined. -/
def logsAff (x : ι → K) : ℝ := v.logs (fun o ↦ Option.elim o 1 x)

variable {x : ι → K}

@[simp] lemma logs_zero : v.logs (0 : ι → K) = 0 := by
  cases isEmpty_or_nonempty ι <;> simp [logs]

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Budget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple.
-/

section
noncomputable section


open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

variable (v : Place K)

/-- Local sup of a tuple (intended for finite range). -/
def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)

@[simp] lemma abvMax_zero : v.abvMax (0 : ι → K) = 0 := by
  simp only [abvMax, Pi.zero_apply, map_zero, Real.iSup_const_zero]

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_AlgHeight_Operations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of tuples: operations

Throughout, the ambient field here is an algebraic extension of ℚ; one can e.g.
apply these lemmas in a relative algebraic closure. Recall invariance under
embeddings (`affineHeight_map`, etc).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-! ## Arithmetic -/

namespace Emb

/-- A light nonnegative local error budget with a bound on its cost.
A convenience for writing height inequalities. -/
structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
  light : Emb.light f
  nonneg (v) : 0 ≤ f v
  cost : mean K f ≤ a

end Emb

/-! ## Lower bounds -/

/-! ## Bounds via integrality -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_MvPolynomial_Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]

@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]


@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a

theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m

theorem coeff_neg_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p : MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p

theorem coeff_one_apply [DecidableEq σ] (m : σ →₀ ℕ) :
    coeff m (1 : MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m

theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m

theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m

theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p

theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p

end MvPolynomial
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_MvPolynomial_CoeffsSubring
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Subring of polynomials with coefficients in a given subring

See also `MvPolynomial.coeffsIn` (submodule version).
-/

section
noncomputable section

namespace MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Subring of polynomials with coefficients in a given subring. -/
def coeffsSubring (σ : Type*) (s : Subring R) : Subring (MvPolynomial σ R) where
  carrier := {p | ∀ d, coeff d p ∈ s}
  zero_mem' d := by simp
  add_mem' hp hq d := by rw [coeff_add_apply]; exact s.add_mem (hp _) (hq _)
  neg_mem' hp d := by rw [coeff_neg_apply]; exact s.neg_mem (hp _)
  one_mem' d := by
    classical
    rw [coeff_one_apply]
    split <;> simp
  mul_mem' hp hq d := by
    classical
    rw [coeff_mul_apply]
    exact s.sum_mem fun _ _ => s.mul_mem (hp _) (hq _)

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_MvPolynomial_Norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

/-- Weight of a monomial at a nonnegative polyradius. -/
def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n

section Radius

variable (r : σ → ℝ≥0)

lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity

@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]

@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]

lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)

end Radius

/-- Triangle inequality for any subadditive function. -/
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f

section Weighted

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)

namespace L1Aux

-- Construct additive seminorm first; multiplicativity bound by expanding both factors.
def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)

lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]

lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul_monomial, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)

end L1Aux

/-- Weighted ℓ¹ seminorm on polynomials. -/
def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r

lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl

lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)

lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p

@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..

@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]

@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..

@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]

end Weighted

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

scoped instance instSeminormedCommRingMvPolynomial_solutions [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))

end OAI.NumberTheory.Transcendence.MvPolynomialNorm

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace MvPolynomial

variable {σ R : Type*} [SeminormedCommRing R]

lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_MvPolynomial_Support
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracking monomials under polynomial substitution

`MvPolynomial.mem_support_bind₁_rel`: Any output monomial lifts to an input monomial to which
it is related, for any relation respecting addition and relating each variable to each
monomial in its image. `mem_support_bind₁_le` and `mem_support_bind₁_eq` specialize to weights.
-/

section

namespace MvPolynomial

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)

lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h

lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)

lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)

/-- Add one variable at a time. -/
@[elab_as_elim]
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h

lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize coeff d p = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    change e ∈ (eval₂Hom φ x (C a)).support → _
    rw [eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)

/-- Lift an output monomial to a related input monomial. -/
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h

lemma totalDegree_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support, d.degree ≤ n :=
  Finset.sup_le_iff

lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h

lemma totalDegree_bind₁_le {x : σ → MvPolynomial τ R} {n : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n := by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d, hd, hb⟩ := mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add, map_add, add_mul]; exact add_le_add h h')
    (fun i _ h => by simpa using (degree_le_totalDegree h).trans (hx i)) he
  exact hb.trans (Nat.mul_le_mul_right n (degree_le_totalDegree hd))

end MvPolynomial
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_AlgHeight_Mv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height and size of multivariate polynomials

* `MvSize`: bound on degree, degree of the coefficient field, and
  joint affine height.
* Height of a product.
* Size of a determinant (entries with a common coefficient pool).
* From individual to joint sizes.
* Basic evaluation upper bound.
* Integer version `IntMvSize`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open MvPolynomial Real

variable {ι κ τ : Type*}

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

@[mk_iff mvSize_iff] structure MvSize (d e h : ℝ) (f : MvPolynomial ι K) : Prop where
  deg : f.totalDegree ≤ d
  extDeg : jointDegree f.coeff ≤ e
  height : affineHeight f.coeff ≤ h

variable [Algebra.IsAlgebraic ℚ K]

/-! ## Reindexing -/

/-! ## Products -/

/-! ## Determinants -/

/-! ## Individual bounds -/

/-! ## Evaluation upper bounds -/

/-! ## Integer coefficients -/

structure IntMvSize (d h : ℝ) (f : MvPolynomial ι ℤ) : Prop where
  deg : f.totalDegree ≤ d
  coeff (i) : ‖MvPolynomial.coeff i f‖ ≤ exp h

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_AlgHeight_Orbit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of conjugate families

One often has a good bound on the orbit of the **range** of a family under Galois,
but only a much worse bound on the orbit of the tuple itself (= joint degree).

* `affineHeight_allConjugates`: height bound for *all conjugates jointly*, paying
  only the size of the orbit of the range.
* `Emb.abv_le_conjugateRanges`: local size bound with the same loss.
* `ncard_conjugateRanges_le`: an easy way to bound this loss by a subgroup index.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open IntermediateField

variable {K ι : Type*} [Field K] [CharZero K] {x : ι → K}

/-- Galois orbit of a tuple. -/
def conjugateTuples (x : ι → K) : Set (ι → K) :=
  Set.range (fun g : Gal(K/ℚ) ↦ fun i ↦ g (x i))

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Diophantine_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diophantine approximation measures

* `HasFiniteMeasure`, `FiniteDiophantineType`: fixed degree, negative log modulus
  at most linear in coefficient height. P1, P4 and for `p`-adic tuples P5.
* `HasQuasiMeasure`: fixed degree, negative log modulus at most quasi-polynomial in
  height plus coefficient field degree (P2).
* `HasGrowingMeasure`: growing degree, integer coefficients (P4).
* `HasHybridMeasure` interpolates between the previous two measures and implies both.

Bounds apply to every polynomial with **nonzero value**. The tuple need not be
algebraically independent. We apply these notions to finite tuples. We define types
on *sets*, e.g. fields, by requiring the measure on each finite tuple therein,
without any extra uniformity.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial

section Fixed
variable {K : Type*} [NormedField K] [CharZero K]

/-- P4 fixed-degree estimate (at a tuple). Coefficients may lie in varying
number fields of bounded degree. The height `affineHeight f.coeff / Real.log 2`
is in bits. -/
def HasFiniteMeasure {ι : Type*} (x : ι → K) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ f : MvPolynomial ι (algebraicClosure ℚ K),
    f.totalDegree ≤ d → jointDegree f.coeff ≤ d → aeval x f ≠ 0 →
    (2:ℝ) ^ (-C * (1 + affineHeight f.coeff / Real.log 2)) ≤ ‖aeval x f‖

/-- P4 finite Diophantine type. -/
def FiniteDiophantineType (s : Set K) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → K), (∀ i, x i ∈ s) → HasFiniteMeasure x

end Fixed

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Diophantine_Bounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Further measures with the normalizations of P1, P2 and P4

In particular the branch bounds, which are uniform over varying root choices,
including varying equations with algebraic coefficients of given size bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open MvPolynomial

variable {ι : Type*}

/-- Partial evaluation leaving the last (here `none`) variable free. -/
def evalLast (x : ι → ℂ) (f : MvPolynomial (Option ι) qbar) : Polynomial ℂ :=
  aeval (fun i ↦ Option.elim i Polynomial.X (fun j ↦ Polynomial.C (x j))) f

/-- A root of the nonzero specialization. -/
def RootChoice (x : ι → ℂ) (f : MvPolynomial (Option ι) qbar) (y : ℂ) : Prop :=
  evalLast x f ≠ 0 ∧ (evalLast x f).IsRoot y

/-! ## P1: D-height -/

/-- Integer version as in P1 eq:intro-height. -/
def HasFiniteIntMeasure {K : Type*} [NormedField K] [Algebra ℤ K] (x : ι → K) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, ((2 : ℕ) : ℝ) ≤ H → ∀ f : MvPolynomial ι ℤ,
    f.totalDegree ≤ d → (∀ i, ‖f.coeff i‖ ≤ H) → aeval x f ≠ 0 →
    H ^ (-C) ≤ ‖aeval x f‖

def InBox (d e : ℕ) (B : ℝ) (f : MvPolynomial ι qbar) : Prop :=
  f.totalDegree ≤ d ∧
    ∀ i, (minpoly ℚ (f.coeff i)).natDegree ≤ e ∧ height (f.coeff i) ≤ B

def BoxBound (x : ι → ℂ) (d e : ℕ) (B C : ℝ) : Prop :=
  ∀ f : MvPolynomial ι qbar, InBox d e B f → aeval x f ≠ 0 →
    Real.exp (-C * B) ≤ ‖aeval x f‖ ∧ ‖aeval x f‖ ≤ Real.exp (C * B)

/-- Both bounds for a fixed tuple. -/
def HasFiniteBoxMeasure (x : ι → ℂ) : Prop :=
  ∀ d e : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → BoxBound x d e B C

/-- Both bounds with `s` successive root choices allowed; all the polynomials
satisfy the same bounds (individual degrees and heights). -/
def HasFiniteBranchMeasure (x : ι → ℂ) : Prop :=
  ∀ d e s : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
    ∀ y : Fin s → ℂ,
      (∀ i : Fin s, ∃ f : MvPolynomial (Option (ι ⊕ Fin i.val)) qbar, InBox d e B f ∧
        RootChoice (Sum.elim x (fun j : Fin i.val ↦ y (Fin.castLE i.isLt.le j))) f (y i)) →
      BoxBound (Sum.elim x y) d e B C

/-! ## P2: univariate -/

/-! ## P4: growing with branches -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Diophantine_Eliminate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Eliminating a variable or a coefficient field

* `eliminate_root`: suppose that `A(x,Y)` is not the zero polynomial and has
  root `y`. Then `Q(x,y)` is a root of some `R(x,T)` with the same nondegeneracy.
  We quantify the cost, which importantly does not charge coefficient-field degree
  to polynomial degree.
* `eliminate_coeff`: `Q(x)`, for `Q` with coefficients algebraic, satisfies
  an integer equation in the same sense. This time coefficient-field degree
  contributes to degree.
-/

section
noncomputable section
set_option maxSynthPendingDepth 4

namespace OAI.NumberTheory.Transcendence.Arith.Elim

open MvPolynomial

variable {ι κ : Type*}

def snoc {X : Type*} (x : ι → X) (y : X) : Option ι → X := fun i ↦ i.elim y x

section Eval

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- Partial evaluation at x, leaving the last variable free. -/
def atTuple (x : ι → K) : MvPolynomial (Option ι) R →ₐ[R] Polynomial K :=
  aeval (snoc (Polynomial.C ∘ x) Polynomial.X)

/-- `y` is a root of `A(x,Y)`, with the specialized polynomial nonzero. -/
def Holds (x : ι → K) (A : MvPolynomial (Option ι) R) (y : K) : Prop :=
  atTuple x A ≠ 0 ∧ (atTuple x A).IsRoot y


end Eval

/-! ## Resultant -/

/-- Resultant in the last variable; the degrees are supplied as parameters. -/
def resultant {F : Type*} [CommRing F] (m n : ℕ) (f g : MvPolynomial (Option ι) F) :
    MvPolynomial ι F :=
  Polynomial.resultant (optionEquivLeft F ι f) (optionEquivLeft F ι g) m n

open Real

/-! ## Norm -/

end OAI.NumberTheory.Transcendence.Arith.Elim
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Diophantine_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diophantine transfer: interfaces for assembly

* `FiniteTransfer`: fixed degrees; includes the `p`-adic case.
* `HybridTransfer`: growing degrees and quasi-polynomial measures in ℂ.

All tuple indices here in Type.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial

/-! ## Fixed degree -/

class FiniteTransfer : Prop where
  hasFiniteMeasure_iff_int {K : Type} [NormedField K] [CharZero K] [Algebra ℤ K]
    {ι : Type} [Finite ι] (x : ι → K) : HasFiniteMeasure x ↔ HasFiniteIntMeasure x
  individual {K : Type} [NormedField K] [CharZero K] {ι : Type} [Finite ι] {x : ι → K}
    (hx : HasFiniteMeasure x) (d e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 2 ≤ H → ∀ f : MvPolynomial ι (algebraicClosure ℚ K),
      f.totalDegree ≤ d →
      (∀ i, (minpoly ℚ (f.coeff i)).natDegree ≤ e ∧ Real.exp (height (f.coeff i)) ≤ H) →
      aeval x f ≠ 0 → H ^ (-C) ≤ ‖aeval x f‖
  boxes {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasFiniteMeasure x → HasFiniteBoxMeasure x
  finiteBranches {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasFiniteMeasure x → HasFiniteBranchMeasure x
  of_algebraic {K : Type} [NormedField K] [CharZero K]
    {ι κ : Type} [Finite ι] [Finite κ] {x : ι → K} {y : κ → K}
    (hx : HasFiniteMeasure x)
    (h : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y j)) :
    HasFiniteMeasure y
  adjoin {K : Type} [NormedField K] [CharZero K] {s : Set K} :
    FiniteDiophantineType s → FiniteDiophantineType (IntermediateField.adjoin ℚ s : Set K)
  algebraicClosure {B K : Type} [Field B] [NormedField K] [CharZero K] [Algebra B K]
    {F : IntermediateField B K} :
    FiniteDiophantineType (F : Set K) →
    FiniteDiophantineType (algebraicClosure F K : Set K)

export FiniteTransfer (hasFiniteMeasure_iff_int)

section

namespace HasFiniteMeasure

export FiniteTransfer (individual boxes finiteBranches of_algebraic)

end HasFiniteMeasure

namespace FiniteDiophantineType

export FiniteTransfer (adjoin algebraicClosure)

end FiniteDiophantineType

end

/-! ## Linear-hybrid to growing, finite, quasi -/

/-! ## Growing estimates -/

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Fields_Core
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Field rank calculus

Shared wrappers around `IntermediateField`, algebraic independence and transcendence
degree, convenient to work in a fixed ambient field. No characteristic hypotheses needed.
-/

section
noncomputable section

universe u v w

open Set Function Cardinal

namespace IntermediateField

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']

/-! ## Adjoining to an intermediate field -/

/-- Adjoin a set to an intermediate field. -/
def adjoinSet (K : IntermediateField F E) (s : Set E) : IntermediateField F E :=
  (adjoin K s).restrictScalars F

/-! ## Change of base -/

/-! ## Algebraic closure -/

/-- Relative algebraic closure in the ambient field. -/
def acl (K : IntermediateField F E) : IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F

instance instIsAlgClosedSubtypeMemAcl (K : IntermediateField F E) [IsAlgClosed E] : IsAlgClosed K.acl :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K

/-! ## Finitary character -/

/-! ## Relative transcendence degree -/

open AlgebraicIndependent

/-! ## Independence criteria and bases -/

/-! ## Changing generators -/

end IntermediateField
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Diophantine_Fixed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diophantine transfer and fixed degrees

* Pay fixed powers in degrees and a fixed degree-polynomial factor in height
  to eliminate any fixed number of successive root choices. The bound
  on absolute log size of nonzero values then grows by a constant factor.
* Similar transfer from integer coefficients, paying also with number field degree.
* First application: finite-type measures. (Later also used for growing degrees.)
-/

section

namespace OAI.NumberTheory.Transcendence.Arith.Dioph

open MvPolynomial Real Elim

variable {K ι κ : Type*} [NormedField K]

def BiInt (x : ι → K) (d h M : ℝ) : Prop :=
  ∀ ⦃f⦄, IntMvSize d h f → aeval x f ≠ 0 → |log ‖aeval x f‖| ≤ M


variable [CharZero K]

instance (priority := high) isAlgebraic_algebraicClosure_rat :
    Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K) := by
  convert algebraicClosure.isAlgebraic (F := ℚ) (E := K)
  all_goals first | rfl | exact Subsingleton.elim _ _

/-- Bound on absolute log modulus for all nonzero evaluations at the given
degree, coefficient-field degree and height bounds. -/
def Bi (x : ι → K) (d e h M : ℝ) : Prop :=
  ∀ ⦃f : MvPolynomial ι (algebraicClosure ℚ K)⦄, MvSize d e h f →
    aeval x f ≠ 0 → |log ‖aeval x f‖| ≤ M

variable {x : ι → K} {d e h M : ℝ}

/-- Successive choices with bounded equations. -/
def Paths (x : ι → K) {s : ℕ} (y : Fin s → K) (d e h : ℝ) : Prop :=
  ∀ i : Fin s, ∃ A : MvPolynomial (Option (ι ⊕ Fin i.val)) (algebraicClosure ℚ K),
    MvSize d e h A ∧
    Holds (Sum.elim x (fun j ↦ y (Fin.castLE i.isLt.le j))) A (y i)

/-! ## Finite generation -/

/-! ## Fixed-degree bounds -/

def FixedBi (x : ι → K) : Prop :=
  ∀ d : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 1 ≤ h → Bi x d d h (C * h)

end OAI.NumberTheory.Transcendence.Arith.Dioph
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Geometry_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transference interface for dual approximation arguments

Classical geometry of numbers: inhomogeneous approximation in terms of dual
obstructions. Polynomial losses suffice here. We use this to transport
information through algebraic approximations in the tensor arguments.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module Matrix
open scoped InnerProductSpace

/-- The subring of Gaussian integers in the complex numbers. -/
def gaussian : Subring ℂ := GaussianInt.toComplex.range

/-- Transference principles (assembly node). -/
class TransferLaws : Prop where
  /-- Inhomogeneous approximation in Euclidean space. -/
  euclidean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : E, ‖y‖ ≤ H →
        (∀ z ∈ Γ, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) → ∃ n : ℤ, |⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (finrank ℝ E : ℝ)^2 / H
  /-- Coordinate formulation (sup norm). -/
  real {ι : Type} [Fintype ι]
      (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
        (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → ∃ n : ℤ, |y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H
  /-- Complex torus approximation by a dictionary (dual obstruction only). -/
  torus {ι κ : Type} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
        (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
        ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Lcm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Common denominators of low weights

The product of lcm layers `denom m k` captures possible denominators arising by
dividing by positive integers of sum ≤ `m` and count ≤ `k`, or products of up to
`k` distinct positive integers ≤ `m`. It costs only `O(m log(k+1))` bits.

Used e.g. in p-adic logarithm moves with potentially large fixed nilpotence index.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith

open Finset Chebyshev
open Nat (lcmUpto lcmUpto_pos factorization_lcmUpto)

/-- Product of least-common-multiple layers. -/
def denom (m k : ℕ) : ℕ := ∏ i ∈ range k, lcmUpto (m / (i+1))

namespace denom

variable {m k n l : ℕ}

@[simp] theorem zero (m : ℕ) : denom m 0 = 1 := prod_range_zero _
@[simp] theorem one (m : ℕ) : denom m 1 = lcmUpto m := by simp [denom]

end denom
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_SUnit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# S-integers and S-units (inverting rational primes)

Given a set S of rational primes:

* `SIntegers K S` is the subalgebra of elements integral at all finite places not over S.
  It is also obtained by adjoining the inverses of primes in S to the ring of integers.
* `SUnits K S` is the subgroup of Kˣ of units in the S-integers.
  `PUnits K p` is the singleton-prime case. These form Mackey data:
  we give maps and norms.
* For any finite prime, some positive power is principal; a generator
  has absolute value 1 at other finite places and <1 there.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField

section

variable (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)

@[expose] def SIntegers : Subalgebra (𝓞 K) K where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1}
  add_mem' hx hy v h := (v.isNonarchimedean _ _).trans (max_le (hx v h) (hy v h))
  mul_mem' hx hy v h := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (hx v h)).trans (hy v h)
  algebraMap_mem' x v _ := v.abv_le_one x

variable {K S}

/-- The possible denominators. -/
@[expose] def SDenoms (S : Set Nat.Primes) : Submonoid ℕ :=
  Submonoid.closure (Subtype.val '' S)

lemma prime_mem_SDenoms {p : Nat.Primes} (hp : p ∈ S) : p.val ∈ SDenoms S :=
  Submonoid.subset_closure ⟨_, hp, rfl⟩

lemma SDenoms_ne_zero {d : ℕ} (h : d ∈ SDenoms S) : d ≠ 0 := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨p, _, rfl⟩ := h; exact p.property.ne_zero
  | one => exact one_ne_zero
  | mul _ _ _ _ h₁ h₂ => exact mul_ne_zero h₁ h₂

lemma FinPlace.abv_nat_le_one' (v : FinPlace K) (d : ℕ) :
    v.abv d ≤ 1 := by
  simpa using v.abv_le_one d

lemma abv_SDenoms {v : FinPlace K} (hv : v.resPrime ∉ S) {d : ℕ} (h : d ∈ SDenoms S) :
    v.abv d = 1 := by
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨p, hp, rfl⟩ := h
    have ne : v.resPrime.val ≠ p.val := fun e => hv ((Subtype.ext e).symm ▸ hp)
    simpa using (v.abv_eq_one_iff p.val).mpr ((v.prime_mem_iff _ p.property).not.mpr ne)
  | one => simp
  | mul _ _ _ _ h₁ h₂ => rw [Nat.cast_mul, map_mul, h₁, h₂, one_mul]

lemma exists_SDenominator (x : K) (hx : x ∈ SIntegers K S)
    (t : Finset (FinPlace K)) :
    ∃ d ∈ SDenoms S, ∀ v ∈ t, v.abv (d * x) ≤ 1 := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert v t _ ih =>
    obtain ⟨d, hd, hi⟩ := ih
    by_cases hle : v.abv (d * x) ≤ 1
    · exact ⟨d, hd, by simpa using And.intro hle hi⟩
    have hv : v.resPrime ∈ S := by
      by_contra h
      apply hle
      rw [map_mul, abv_SDenoms h hd, one_mul]
      exact hx v h
    have hpos := zero_lt_one.trans (not_le.mp hle)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hpos) v.abv_resPrime_lt_one
    refine ⟨_, mul_mem (pow_mem (prime_mem_SDenoms hv) n) hd, fun w hw => ?_⟩
    rw [Nat.cast_mul, mul_assoc, map_mul]
    rcases Finset.mem_insert.mp hw with he | he
    · rw [he, Nat.cast_pow, map_pow]
      exact ((lt_div_iff₀ hpos).mp hn).le
    · exact (mul_le_of_le_one_left (w.abv.nonneg _) (w.abv_nat_le_one' _)).trans (hi w he)

lemma mem_SIntegers_iff_exists {x : K} :
    x ∈ SIntegers K S ↔ ∃ d ∈ SDenoms S, IsIntegral ℤ (d * x) := by
  constructor
  · intro hx
    have hf : {v : FinPlace K | ¬v.abv x ≤ 1}.Finite :=
      Place.eventually_iff_fin.mp (Place.eventually_le_one x)
    obtain ⟨d, hd, hi⟩ := exists_SDenominator x hx hf.toFinset
    refine ⟨d, hd, (FinPlace.isIntegral_iff _).mpr fun v => ?_⟩
    by_cases h : v.abv x ≤ 1
    · rw [map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_nat_le_one' _)).trans h
    · exact hi _ (hf.mem_toFinset.mpr h)
  · rintro ⟨d, hd, hi⟩ v hv
    simpa only [map_mul, abv_SDenoms hv hd, one_mul] using (FinPlace.isIntegral_iff _).mp hi v

lemma SIntegers_eq_adjoin (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) :
    SIntegers K S = Algebra.adjoin (𝓞 K) ((fun p => (p.val : K)⁻¹) '' S) := by
  let A := Algebra.adjoin (𝓞 K) ((fun p => (p.val : K)⁻¹) '' S)
  apply le_antisymm
  · have hinv (d : ℕ) (hd : d ∈ SDenoms S) : (d : K)⁻¹ ∈ A := by
      induction hd using Submonoid.closure_induction with
      | mem _ h =>
        obtain ⟨p, hp, rfl⟩ := h
        exact Algebra.subset_adjoin ⟨p, hp, rfl⟩
      | one => simp
      | mul _ _ _ _ h₁ h₂ => rw [Nat.cast_mul, mul_inv]; exact mul_mem h₁ h₂
    intro x hx
    obtain ⟨d, hd, hi⟩ := mem_SIntegers_iff_exists.mp hx
    rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (SDenoms_ne_zero hd)) x]
    exact mul_mem (hinv d hd) (A.algebraMap_mem ⟨_, hi⟩)
  · apply Algebra.adjoin_le
    rintro _ ⟨p, hp, rfl⟩ v hv
    rw [map_inv₀, abv_SDenoms hv (prime_mem_SDenoms hp), inv_one]

variable {L : Type*} [Field L] [NumberField L]

@[expose] def SUnits (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) : Subgroup Kˣ where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1}
  one_mem' _ _ := map_one _
  mul_mem' hx hy v h := by rw [Units.val_mul, map_mul, hx v h, hy v h, one_mul]
  inv_mem' hx v h := by rw [Units.val_inv_eq_inv_val, map_inv₀, hx v h, inv_one]

lemma mem_SUnits_iff {x : Kˣ} :
    x ∈ SUnits K S ↔ (x : K) ∈ SIntegers K S ∧ ((x⁻¹ : Kˣ) : K) ∈ SIntegers K S := by
  constructor
  · intro h
    have hi := (SUnits K S).inv_mem h
    exact ⟨fun v hv => (h v hv).le, fun v hv => (hi v hv).le⟩
  · rintro ⟨h,hi⟩ v hv
    refine le_antisymm (h v hv) ((inv_le_one₀ (v.abv.pos x.ne_zero)).mp ?_)
    simpa using hi v hv

namespace SUnits

lemma subgroup_eq_units (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S = A.units :=
  Subgroup.ext fun _ => mem_SUnits_iff.trans (and_congr (h _) (h _))

@[expose] def equivUnitsOf (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S ≃* Aˣ :=
  (MulEquiv.subgroupCongr (subgroup_eq_units A h)).trans A.unitsEquivUnitsType

@[expose] def equivUnits : SUnits K S ≃* (SIntegers K S)ˣ :=
  equivUnitsOf (SIntegers K S).toSubmonoid (fun _ => Iff.rfl)

end SUnits

section P

abbrev PUnits (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :=
  SUnits K {⟨p,hp.out⟩}

abbrev puncturedIntegers (K : Type*) [Field K] (p : ℕ) : Subalgebra (𝓞 K) K :=
  Algebra.adjoin (𝓞 K) {(p : K)⁻¹}

variable {p : ℕ} [hp : Fact p.Prime]

lemma puncturedIntegers_eq (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :
    puncturedIntegers K p = SIntegers K {⟨p,hp.out⟩} := by
  rw [SIntegers_eq_adjoin]
  exact congrArg (Algebra.adjoin (𝓞 K))
    (show (fun q : Nat.Primes => (q.val : K)⁻¹) '' {⟨p, hp.out⟩} =
      {(p : K)⁻¹} from Set.image_singleton).symm

@[expose] def PUnits.equivUnits : PUnits K p ≃* (puncturedIntegers K p)ˣ :=
  SUnits.equivUnitsOf (puncturedIntegers K p).toSubmonoid (by rw [puncturedIntegers_eq]; exact fun _ => Iff.rfl)

end P

/-- Generator of a (positive) prime power ideal. -/
@[expose] def IsUniformizerPower (v : FinPlace K) (a : 𝓞 K) (n : ℕ) : Prop :=
  0 < n ∧ Ideal.span {a} = v.asIdeal ^ n

namespace IsUniformizerPower
variable {v : FinPlace K} {a : 𝓞 K} {n : ℕ} (ha : IsUniformizerPower v a n)
include ha

omit [NumberField K] in
lemma ne_zero : a ≠ 0 := by
  intro he
  have := pow_ne_zero n (show v.asIdeal ≠ 0 from v.ne_bot)
  rw [← ha.2, he, Ideal.span_singleton_eq_bot.mpr rfl] at this
  exact this rfl

omit [NumberField K] in
lemma coe_ne_zero : (a : K) ≠ 0 := by exact_mod_cast ha.ne_zero

end IsUniformizerPower

end
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Simplex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Incremental sparse linear feasibility

A small dual-simplex engine for `scl`. We work homogeneously; for a finite
system with some strict inequalities, feasibility is equivalent by scaling
to feasibility replacing open zero bounds by one.
Row coefficients and infeasibility certificates are integers. The procedure
is an untrusted oracle; its certificates are turned into Lean proofs
separately.

## API

Open `OAI.NumberTheory.Transcendence.Arith.Scl`. The variables are `x[0]`, ..., `x[n-1]`,
ranging freely over the rationals or reals.

* Make a tableau `let t := Simplex.init n`.
* Assert constraints with `t := t.push rel form`. This doesn't yet check
  feasibility. `form` is a list of pairs `(variable index, coefficient)`,
  denoting a sum of terms. Variable indices must be less than `n`. A
  constraint is oriented `0 ≤ form` for `rel = .le` (similarly `.lt`, `.eq`).
* Use `t.repair pivotBudget`. If feasible, expect `some (.ok t')`,
  an updated tableau on the same system; can continue incrementally.
  If infeasible, expect `some (.error cert)`, a sparse certificate.
  `cert` is a list of pairs `(n + constraint index, coefficient)`.
  Constraint indices are 0-based, in order of assertion. Coefficients
  nonzero, positive except possibly for equations. The corresponding
  combination of constraints should be `0 < 0`. (Of course the user
  must produce the actual Lean proof in a separate step.)
  `none` means pivot budget would be exceeded.

## Implementation

Call the linear form of a constraint its slack variable. Each original
or slack variable has a nominal value (zero in general, one for strict
slacks). `Table.nonbasic` gives the nonbasic variables: the original
variables are linear forms on these (hence so are the slacks).
The current assignment sets the nonbasic variables to their nominal
values.

Repair picks the first violated constraint, computes its row on
nonbasic variables, and looks for a nonbasic variable which could
move in a feasible direction to restore this constraint. If there is
none we have a conflict: multiplying out the row gives our certificate.
Otherwise pivot, ignoring possible violation of other constraints
(which will be caught in subsequent iterations if still violated). The
sparse implementation has explicit rows only for the originals, and
keeps a conservative bitset of possibly violated constraints.

Intended for sparse, short forms in hundreds or maybe a few thousands
of variables; there's recursive code along lists of terms.
-/

meta section
namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Simplex

namespace Table

@[inline] def ok (v : Int) (strict : Bool) : Bool :=
  if strict then v > 0 else v ≥ 0

end Table
end Simplex
end OAI.NumberTheory.Transcendence.Arith.Scl
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
section
namespace RealTerm

-- Fixed operators, for convenient expression construction
abbrev zero : ℝ := 0
abbrev neg (a : ℝ) := -a
abbrev add (a b : ℝ) := a + b
abbrev scale (n : Nat) (a : ℝ) := n * a
abbrev le (a b : ℝ) := a ≤ b
abbrev lt (a b : ℝ) := a < b
abbrev eq (a b : ℝ) := a = b

end RealTerm
end
end

namespace Pack
open RealTerm

@[expose] def up (b d : Nat) : Nat := Nat.mul b.succ d

inductive Slots (b : Nat) : Nat → Type where
  | nil : Slots b 1
  | cons (d : Nat) (x : ℝ) (s : Slots b d) : Slots b (up b d)

variable {b c : Nat}

/-- There are integer coefficients of modulus ≤ m such that the linear
form evaluates to x in this environment, and evaluates to z at the
corresponding powers of the base b + 1. -/
def Reps {c : Nat} (s : Slots b c) (m : Nat) (x : ℝ) (z : ℤ) : Prop :=
  match s with
  | .nil => x = 0 ∧ z = 0
  | .cons d y t => ∃ a : ℤ, |a| ≤ m ∧ Reps t m (x - a * y) (z - a * d)

structure Env where
  b : Nat
  cap : Nat
  slots : Slots b cap

def Word (e : Env) (x : ℝ) (k : Nat) : Prop :=
  ∃ (m : Nat) (z : ℤ), Reps e.slots m x z ∧
    (e.cap : ℤ) ∣ k - z ∧ m * e.cap ≤ k

@[expose] def check (b c k : Nat) : Bool :=
  Nat.ble k.succ (up b c) && Nat.beq (Nat.mod k c) 0

def Suffix (s : Slots b c) {d : Nat} (t : Slots b d) : Prop :=
  d ≤ c ∧ ∀ m x z, Reps t m x z → Reps s m x z

@[expose] def pos (c d : Nat) := Nat.add (Nat.add c c) d
@[expose] def neg (c d : Nat) := Nat.sub (Nat.add c c) d

section
variable (e : Env)

/-- A word of score k is nonnegative (positive if s). -/
def Pass (k : Nat) (s : Bool) : Prop :=
  ∃ x, Word e x k ∧ (bif s then 0 < x else 0 ≤ x)

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

def den (binary : Bool) : ℝ := bif binary then Real.log 2 else 1

@[expose] def L (binary : Bool) (x : ℝ) : ℝ :=
  bif binary then Real.logb 2 x else Real.log x

theorem L_eq (b : Bool) (x : ℝ) : L b x = Real.log x / den b := by
  cases b
  · simp [L, den]
  · rfl

variable {b : Bool} {x y : ℝ}

section
def sgn (neg : Bool) (x : ℝ) : ℝ := bif neg then -x else x
def swell (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then x else (↑(2 ^ n : Nat):ℝ) * x
def amount (b : Bool) (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then L b x else L b x + (n : ℝ) * L b 2
end

local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

def Scale (z x : ℝ) (s : Bool) (n d : Nat) : Prop := z = sgn s ((n : ℝ) / d * x)

namespace Scale

@[expose] def coeff (n : Nat) (x : ℝ) := bif n.beq 1 then x else n ⋆ₗ x

def K (b : Bool) (n d : Nat) := L b ((n : ℝ) / d)

def Priced (b : Bool) (m n : Nat) (l : ℝ) :=
  0 < (m : ℝ) ∧ 0 < (n : ℝ) ∧ K b m n = l

end Scale

theorem real_log_false (x : ℝ) : Real.log x = L false x := by simp [L_eq, den]

theorem logb_two_rule (x : ℝ) : Real.logb 2 x = L true x := by rw [L_eq]; rfl

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

/-- Even the first n iterated logs beat t. -/
def Wide (b : Bool) (t : ℝ) : ℕ → ℝ → Prop
  | 0, x => t < x
  | n + 1, x => t < x ∧ Wide b t n (Rules.L b x)

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem eventually_wide : ∀ᶠ x in atTop, Wide b t n x := by
  induction n with
  | zero => simpa [Wide] using eventually_gt_atTop t
  | succ n ih =>
    have ht : Tendsto (Rules.L b) atTop atTop := by
      cases b
      · simpa [← funext Rules.real_log_false] using Real.tendsto_log_atTop
      · simpa [← funext Rules.logb_two_rule] using (Real.tendsto_logb_atTop (b:=2) (by norm_num))
    simpa [Wide] using (eventually_gt_atTop t).and (ht.eventually ih)

theorem realTop (α : Type u) (l : Filter α) (f : α → ℝ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  h.eventually (eventually_wide ..)

theorem natTop (α : Type u) (l : Filter α) (f : α → ℕ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  realTop b t n α l _ (tendsto_natCast_atTop_atTop.comp h)

theorem idTendsto (α : Type u) (l : Filter α) :
    Tendsto (fun x => x) l l := tendsto_id

-- Build envelope of outer terms
def costOf (n : ℕ) (x : ℝ) : ℝ := |n * x|
def envelope (x y : ℝ) := max x y

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial sensor compiler: basic vocabulary

This directory is the elementary polynomial bridge to the sensor principle:
abstract versions/variants of paper 1 §L.4 (good operation) and §L.5
(terminal operation), shared across applications. This file does not
mention the arithmetic obstruction yet.

The state is split into *sectors* (labels, sheets, jet/mode indices,
etc.) and polynomial variables. We work backwards, since ideal actions
are polynomial substitutions, so we specify what an output evaluation
reads from the input. This agrees with `Tensor.Sensor.Gate`'s matrix
orientation. We say a row "plays" the row it reads.

Interpolation and terminal covers are tested on ordinary *point*
samples. This makes some packing issues invisible in the interface.
For example the terminal criterion will only ask that the points lie
on a union of few low-dimensional affine planes. A priori this may
seem too weak if the points are too scattered for packing cells;
our proof uses permanent idle copies and degeneration.

Logs in this directory are natural.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix

/-! ## Samples -/

namespace Samples

/-- Can recover evaluation at any requested point via bounded weights.
The `card B * d` growth (rather than `d`) is convenient for Cartesian
interpolation. -/
def Resolves {B S : Type} [Fintype B] [Fintype S]
    (d : ℕ) (h : ℝ) (W : S → B → ℂ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ z : B → ℂ, (∀ b, ‖z b‖ ≤ Real.exp t) →
    ∃ a : S → ℂ,
      (∑ i, ‖a i‖) ≤ Real.exp (h + Fintype.card B * (d : ℝ) * t) ∧
      ∀ p : MvPolynomial B ℂ, p.totalDegree ≤ d →
        MvPolynomial.eval z p = ∑ i, a i * MvPolynomial.eval (W i) p

/-- Cover samples by a bounded number of affine images.
`g` is a real upper bound on their number. -/
def Covered {B S : Type} (d : ℕ) (g : ℝ) (W : S → B → ℂ) : Prop :=
  ∃ G : Type, ∃ _ : Fintype G, (Fintype.card G : ℝ) ≤ g ∧
    ∃ (M : G → Matrix B (Fin d) ℂ) (c : G → B → ℂ),
      ∀ i, ∃ (j : G) (z : Fin d → ℂ), W i = M j *ᵥ z + c j

end Samples

/-! ## Terminal path expansions -/

section Expansion

variable {S B V U : Type} {W : S → B → ℂ}

/--
A finite sum of terms: an arbitrary matrix on sectors `S`, times a
polynomial kernel indexed by `V` (output) and `U` (input). The kernel
depends only on a point `W` attached to each sector. Sector matrix is
block-diagonal along the fibers of `W`.

A tag can for instance record paths and carries. `U` and `V` include
both polynomial state indices and memory indices.
-/
structure Expansion (W : S → B → ℂ) (V U : Type) where
  Tag : Type
  [finiteTag : Fintype Tag]
  aux : Tag → Matrix S S ℂ
  respect : ∀ t i j, aux t i j ≠ 0 → W i = W j
  ker : Tag → Matrix V U (MvPolynomial B ℂ)

attribute [instance] Expansion.finiteTag

def Expansion.mat (E : Expansion W V U) : Matrix (S × V) (S × U) ℂ :=
  Matrix.of fun i j =>
    ∑ t, E.aux t i.1 j.1 * MvPolynomial.eval (W i.1) (E.ker t i.2 j.2)

def Expansion.LowDeg (E : Expansion W V U) (d : ℕ) : Prop :=
  ∀ t i j, (E.ker t i j).totalDegree ≤ d

/-! ## Good behavior -/

open Classical in
/-- One sector-row plays another. -/
def Plays {R : Type} [Semiring R] [Fintype V]
    (A : Matrix (S × V) (S × U) R) (i : S) (x : V → R) (j : S) (y : U → R) : Prop :=
  ∀ k u, ∑ v, x v * A (i, v) (k, u) = if j = k then y u else 0

def powMon {σ R : Type} [CommMonoid R] (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun j n => (x j)^n)

/-- Evaluation row on a product of monomial bases. -/
def ev₂ {σ τ R : Type} [CommMonoid R] (a : V → σ →₀ ℕ) (b : U → τ →₀ ℕ)
    (x : σ → R) (y : τ → R) (i : V × U) : R :=
  powMon (a i.1) x * powMon (b i.2) y

/-- Exponents include all monomials up to this degree. -/
def Spans {σ : Type} (d : ℕ) (a : V → σ →₀ ℕ) : Prop :=
  ∀ m : σ →₀ ℕ, Finsupp.degree m ≤ d → ∃ i, a i = m

def BoundedDeg {σ : Type} (d : ℕ) (a : V → σ →₀ ℕ) : Prop :=
  ∀ i, Finsupp.degree (a i) ≤ d

/--
A gate in sector `i` subtracts `w` from the first memory slot and
swaps the second memory slot with the polynomial state.
-/
def Reads {H Y Y' M M' : Type} [Fintype Y'] [Fintype M']
    (A : Matrix (S × Y' × M') (S × Y × M) ℂ)
    (y' : Y' → H →₀ ℕ) (m' : M' → B ⊕ H →₀ ℕ)
    (y : Y → H →₀ ℕ) (m : M → B ⊕ H →₀ ℕ)
    (i : S) (w : B → ℂ) : Prop :=
  ∀ v x t, Plays A i (ev₂ y' m' v (Sum.elim x t)) i (ev₂ y m t (Sum.elim (x - w) v))

end Expansion

/-! ## Quantitative compiler parameters -/

/--
Fixed for the obstruction. **Not** the actual gate ports.
* `B`: base point variables read from each sector.
* `H`: other state-polynomial variables, to be exchanged.
* `k`: per-coordinate grid size for the ideal target.
* `I`: idle index for the ideal target, indexing disjoint
  interpolation blocks.
* `Λ`: controls dimension slack, read/terminal deficit and
  constants in the price obstruction; chosen before `k`.
* `L`: format log-allowance also paying for the catalyst; can be
  chosen with knowledge of all other parameters.

Natural logs. All inequalities needed for validity are listed
below.
-/
structure Setup where
  B : Type
  H : Type
  I : Type
  [finB : Fintype B]
  [finH : Fintype H]
  [finI : Fintype I]
  k : ℕ
  Λ : ℝ
  L : ℝ

attribute [instance] Setup.finB Setup.finH Setup.finI

namespace Setup

variable (s : Setup)

def b := Fintype.card s.B
def h := Fintype.card s.H

structure Valid : Prop where
  pos : 0 < s.b
  idle : Nonempty s.I
  slack : 100 + (s.b : ℝ) + (s.h : ℝ) ≤ s.Λ
  size : s.Λ ^ 100 ≤ Real.log s.k
  length : 10 * ((s.k : ℝ) ^ (s.b + 1) + Real.log (Fintype.card s.I)) ≤ s.L

/-- Safety factor. -/
def R : ℝ := s.Λ ^ 10

/-- Precision multiplier in the obstruction's arithmetic step. -/
def cost : ℝ := s.R ^ 100

/-- Absolute budget for rank corrections in the obstruction. -/
def budget : ℝ :=
  Real.exp (-(s.Λ ^ 12)) * Fintype.card s.I * (s.k : ℝ) ^ (2 * (s.b + s.h))

/-- Required sample/interpolation and input degree. -/
def degree : ℕ := 4 * (s.b + s.h) * s.k

variable {S Y M Y' M' : Type}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']

/-- Sufficient terminal hypotheses for a path expansion. `Y`, `Y'`
are slope indices besides sector `S`; `M`, `M'` are memory indices.
No bound on entries of the main kernel or sector matrices is needed. -/
structure Terminal {D : Type} {W : S → D → ℂ} (E : Expansion W (Y' × M') (Y × M)) : Prop where
  sectors :
    (Fintype.card S : ℝ) ≤ Real.exp s.Λ * Fintype.card s.I * (s.k : ℝ) ^ s.b
  slopeIn : (Fintype.card Y : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h
  slopeOut : (Fintype.card Y' : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h
  kernel : ∃ n : ℕ, (n : ℝ) ≤ Real.exp s.Λ * s.k ∧ E.LowDeg n
  alphabet : Real.log (Fintype.card E.Tag) ^ 4 ≤ Real.log s.k
  planes : ∃ d ≤ s.b, ∃ g : ℝ,
    g * (s.k : ℝ) ^ d ≤ Real.exp (((s.b : ℝ) - s.Λ⁻¹) * Real.log s.k) ∧
    Samples.Covered d g W

/-- Good action hypotheses. Sectors used in the witness are laid out in
a product (`I` × samples) injected into the available sector type.
`q` measures extraction cost (one can inflate `q` at will if enough
precision is available). -/
structure Demonstration (A : Matrix (S × Y' × M') (S × Y × M) ℂ) (q : ℝ) where
  y' : Y' → s.H →₀ ℕ
  m' : M' → s.B ⊕ s.H →₀ ℕ
  y : Y → s.H →₀ ℕ
  m : M → s.B ⊕ s.H →₀ ℕ
  states : Spans s.degree y
  memory : Spans s.degree m
  J : Type
  [finJ : Fintype J]
  pick : s.I × J → S
  inj : Function.Injective pick
  sample : s.I → J → s.B → ℂ
  solves : ∀ i, Samples.Resolves s.degree q (sample i)
  action : ∀ i j, Reads A y' m' y m (pick (i, j)) (sample i j)
  size : ∀ i j l, ‖sample i j l‖ ≤ Real.exp (q / s.k)
  sufficient : 0 ≤ q
  widths :
    ∃ d : ℕ, (s.k : ℝ) * d ≤ q ∧ BoundedDeg d y' ∧ BoundedDeg d m'
  sectors : (Fintype.card S : ℝ) ≤ Real.exp q
  stateIn : (Fintype.card Y : ℝ) ≤ Real.exp q
  stateOut : (Fintype.card Y' : ℝ) ≤ Real.exp q
  memIn : (Fintype.card M : ℝ) ≤ Real.exp q
  memOut : (Fintype.card M' : ℝ) ≤ Real.exp q

attribute [instance] Demonstration.finJ

def threshold (q : ℝ) : ℝ := s.R ^ 101 * (s.L + q)

end Setup

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MumfordTate_L_Tape
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic jet programs (§L.3 of paper 1)

This file defines the matrix of a program of "sandwiches" over a commutative
ring. The program is specified by length multipliers, centers (one chain per
sandwich), and a sequence of power series matrices called stations. All
bases are explicit. With a memory factor we take the order jet-state-memory
and say explicitly how to view the same matrix in the layout for a sensor.

Convention: Represent a finite jet wherever it is based by the **global**
coefficients of the unique polynomial representative in the length bound.
Thus the forward step in continuation shortens a polynomial by taking its
remainder mod `(X-x)^m`.

Here and throughout the jet theory matrices act on columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open scoped Kronecker

/-! ## Sequences of matrices -/

variable {K L X Y : Type}



/-! ## Polynomial operations -/

/-! ## The tape -/

/-! ## Memory layout -/

def layout {I J P Q : Type}
    (A : Matrix (I × X × P) (J × Y × Q) K) :
    Matrix ((I × X) × P) ((J × Y) × Q) K :=
  A.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)


/-! ## Functoriality -/

end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution matrices

For fixed input and output lists of monomials, a polynomial substitution defines
a matrix. Rows correspond to output monomials, columns to input monomials; entries
are coefficients. Thus matrices act covariantly on evaluation columns (when closed
on the chosen lists). Affine specialization `affMat` indexes all monomials with a
total degree cutoff. We use ordinary monomials, not divided by factorials; for
instance the evaluation column always has coefficient 1 in degree zero.

This file has definitions and basics of the index `Mon`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

/-- Index of monomials in `σ` of degree at most `d`. -/
@[ext]
structure Mon (σ : Type*) (d : ℕ) where
  val : σ →₀ ℕ
  le : val.degree ≤ d

variable {σ τ : Type*} {d : ℕ}

namespace Mon

instance instZero : Zero (Mon σ d) := ⟨⟨0, by simp⟩⟩

@[simp] lemma val_zero : (0 : Mon σ d).val = 0 := rfl

theorem val_injective : Function.Injective (@val σ d) := fun _ _ => Mon.ext

def equivSubtype : Mon σ d ≃ {v : σ →₀ ℕ | v.degree ≤ d} where
  toFun m := ⟨m.val, m.le⟩
  invFun v := ⟨v.val, v.property⟩

instance instFintypeOfFinite [Finite σ] : Fintype (Mon σ d) :=
  letI := (Finsupp.finite_of_degree_le (σ := σ) d).fintype
  Fintype.ofEquiv _ equivSubtype.symm

instance instDecidableEq [DecidableEq σ] : DecidableEq (Mon σ d) :=
  val_injective.decidableEq

end Mon

/-- Column of monomial evaluations up to degree `d`. -/
def evalVec {R : Type*} [CommMonoid R] (d : ℕ) (x : σ → R) : Mon σ d → R :=
  fun m => m.val.prod (fun i n => x i ^ n)

open MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- Coefficient matrix of a polynomial substitution on two lists of monomials. -/
def subMat {I J : Type*} (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    (f : τ → MvPolynomial σ R) : Matrix I J R :=
  .of fun i j => coeff (inp j) ((out i).prod fun k n => f k ^ n)

variable [Fintype σ]

/-- Affine map as a row family of polynomials. -/
def affine (M : Matrix τ σ R) (b : τ → R) (i : τ) : MvPolynomial σ R :=
  (∑ j, C (M i j) * X j) + C (b i)

/-- Affine map acting covariantly on evaluation columns. -/
def affMat (d : ℕ) (M : Matrix τ σ R) (b : τ → R) : Matrix (Mon τ d) (Mon σ d) R :=
  subMat Mon.val Mon.val (affine M b)

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Actions
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Actions on rows, path expansions

The two criteria compose: good behavior reads evaluation rows across
a chain of gates; terminal behavior uses products of kernels.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix Kronecker

variable {S B U V T : Type}

/-! ## Moves and play -/

/-! ## Monomial exponents -/

/-! ## Common kernels

For a family of expansions (e.g., one in each block of a block diagonal
matrix), we may need a *common* set of kernel polynomials. We package
these separately from the sector witnesses.
-/

/-- The kernel part of `Expansion`. -/
structure Kernel (B V U : Type) where
  Tag : Type
  [finTag : Fintype Tag]
  ker : Tag → Matrix V U (MvPolynomial B ℂ)

attribute [instance] Kernel.finTag

/-- A matrix admits expansion with the specified kernel and points. -/
def Expands (W : S → B → ℂ) (K : Kernel B V U)
    (A : Matrix (S × V) (S × U) ℂ) : Prop :=
  ∃ aux : K.Tag → Matrix S S ℂ,
    (∀ t i j, aux t i j ≠ 0 → W i = W j) ∧
    ∀ i j v u, A (i,v) (j,u) =
      ∑ t, aux t i j * MvPolynomial.eval (W i) (K.ker t v u)

variable {W : S → B → ℂ} {K : Kernel B V U}

def Expansion.kernel (E : Expansion W V U) : Kernel B V U :=
  ⟨E.Tag, E.ker⟩

namespace Kernel

def LowDeg (K : Kernel B V U) (d : ℕ) : Prop :=
  ∀ t v u, (K.ker t v u).totalDegree ≤ d

def size (K : Kernel B V U) : ℕ := Fintype.card K.Tag

def mul [Fintype U] (K : Kernel B V U) (L : Kernel B U T) : Kernel B V T where
  Tag := K.Tag × L.Tag
  ker t := K.ker t.1 * L.ker t.2

@[simp] theorem size_mul [Fintype U] (K : Kernel B V U) (L : Kernel B U T) :
    (K.mul L).size = K.size * L.size :=
  Fintype.card_prod _ _

def single (p : Matrix V U (MvPolynomial B ℂ)) : Kernel B V U where
  Tag := Unit
  ker _ := p

@[simp] theorem size_single (p : Matrix V U (MvPolynomial B ℂ)) :
    (single p).size = 1 := Fintype.card_unit

def constant (B : Type) (M : Matrix V U ℂ) : Kernel B V U :=
  single (M.map MvPolynomial.C)

@[simp] theorem size_constant (B : Type) (M : Matrix V U ℂ) :
    (constant B M).size = 1 := size_single _

end Kernel

/-! ## Kernel chains -/

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approximation modulo low rank: shared definitions

`Near r h A B` means the matrices over a normed field differ by
a sum of a matrix of rank at most `r` and a matrix with entries of
norm at most `exp h`. No norm bound on the low rank part is required.

Absolute rather than relative rank; natural logs throughout. Keep
track that a sum over `d` terms may cost `Real.log d` in norm.

`Coord m n K` packages a change of coordinates from `n` to `m`.
`piKronecker` is the finite family variant of the Kronecker product.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

variable {m n K : Type*}

/-- Entrywise bound in log scale. -/
def MatSmall [Norm K] (h : ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ Real.exp h

/-- Absolute rank bound as a real number. -/
def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r

/-- Near up to an arbitrary low-rank error. -/
def Near [Fintype n] [NormedField K] (r h : ℝ) (A B : Matrix m n K) : Prop :=
  ∃ X, LowRank r X ∧ MatSmall h (A - B - X)

/-- A change of coordinates carrying columns indexed by `n` to columns indexed by `m`. -/
structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1

namespace Coord

attribute [simp] mat_inv inv_mat

end Coord

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Packing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packing many gates

A direct sum of gates (along the state wire) and a tensor product
of gates (e.g., multiple slots for the F argument). Used to transport
the compiler criteria and arithmetic hypotheses.

`warp` is the common operation of acting in the state variables only.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open MatrixApprox
open scoped Kronecker

variable {K X B W : Type}

/-! ## State warps -/

/-! ## Stacking -/

section Stack
variable {A C : Type}

def stackEquiv (X C B : Type) : (X × C) × B ≃ (C × B) × X :=
  (Equiv.prodAssoc ..).trans (Equiv.prodComm ..)

variable [DecidableEq X]

/-- Stack along the state indices. -/
def stack [Zero K] (T : X → Matrix (C × B) (A × W) K) :
    Matrix ((X × C) × B) ((X × A) × W) K :=
  (Matrix.blockDiagonal T).submatrix (stackEquiv ..) (stackEquiv ..)

theorem stack_apply [Zero K] (T : X → Matrix (C × B) (A × W) K)
    (cb aw) :
    stack T cb aw = if cb.1.1 = aw.1.1 then
      T cb.1.1 (cb.1.2, cb.2) (aw.1.2, aw.2) else 0 :=
  Matrix.blockDiagonal_apply T _ _

theorem map_stack {K' : Type} [Zero K] [Zero K'] (f : K → K') (hf : f 0 = 0)
    (T : X → Matrix (C × B) (A × W) K) :
    (stack T).map f = stack (fun x => (T x).map f) := by
  ext cb aw
  simp only [Matrix.map_apply, stack_apply]
  split
  · rfl
  · exact hf

/-- Stack just one wire. -/
def stackWire [Zero K] (L : X → Matrix C A K) : Matrix (X × C) (X × A) K :=
  (Matrix.blockDiagonal L).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)

theorem stackWire_apply [Zero K] (L : X → Matrix C A K) (xc ya) :
    stackWire L xc ya = if xc.1 = ya.1 then L xc.1 xc.2 ya.2 else 0 :=
  Matrix.blockDiagonal_apply L _ _

variable [Semiring K] [Fintype X] {A' C' : Type}

theorem stack_mul {U : Type} [Fintype C] [Fintype B]
    (L : X → Matrix (C' × U) (C × B) K) (T : X → Matrix (C × B) (A × W) K) :
    stack (fun x => L x * T x) = stack L * stack T := by
  simp only [stack, Matrix.blockDiagonal_mul, Matrix.submatrix_mul_equiv]

end Stack

/-! ## Tensor products on slots -/

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_ZariskiCurve
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine Zariski closure and polynomial specialization

Includes a modified port of `OAI/LinearAlgebra/SpectralBooks/ZariskiCurve.lean` from
OpenAI's November release under Apache License 2.0 (see LICENSE). Changes include module mode,
namespace and naming conventions. We also record the definitional equality with Mathlib's
zero locus of the vanishing ideal, and add lemmas to show membership using interpolation.

For affine algebraic sets with complex coordinates and fields of definition inside ℂ, there
is also the separate Groups Preaffine API. Here we need general fields (including p-adics)
but only a few elementary lemmas.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-! ## Port from ZariskiCurve -/

variable {K ι : Type*} [Field K]

/-- Affine Zariski closure expressed by polynomial equations in the coordinates. -/
def zcl (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}

/-- Substitution into a polynomial equation transports vanishing along any
polynomial map of affine coordinate spaces. -/
theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)

/-! ## Additional lemmas -/
open MvPolynomial

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Sensor_Gate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sensor gates

This is the interface format for a **single-gate** variant of §S
of paper 1. The state (A to C) and memory (W to B) are just matrix
indices. Restrictions correspond to local changes at each port; they
include rectangular restrictions and are not required unitary or even
norm-bounded.

The ideal target has idle and two exchange wires as well as a read
operation. It has no catalyst in this format: a separate linear lift
will convert it to a product of planar shared labels, using an auxiliary
catalyst and wiring. Thus all finite-precision criteria can be formulated
on the gates themselves, independently of the catalyst.

Sizes in this interface are measured in bits (`Real.logb 2`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

structure Ports where
  A : Type
  W : Type
  C : Type
  B : Type
  [finA : Fintype A]
  [finW : Fintype W]
  [finC : Fintype C]
  [finB : Fintype B]

attribute [instance] Ports.finA Ports.finW Ports.finC Ports.finB

abbrev Gate (p : Ports) (K : Type) := Matrix (p.C × p.B) (p.A × p.W) K

abbrev Ports.Index (p : Ports) := (p.C × p.B) × (p.A × p.W)

variable {p q : Ports} {K : Type}

/-- As a vector indexed by the flattened format. -/
def Gate.asFn (T : Gate p K) : p.Index → K := fun i => T i.1 i.2

@[ext] structure Restr (p q : Ports) (K : Type) where
  a : Matrix p.A q.A K
  w : Matrix p.W q.W K
  c : Matrix q.C p.C K
  b : Matrix q.B p.B K

def Restr.act [Semiring K] (g : Restr p q K) (T : Gate p K) : Gate q K :=
  g.c.kronecker g.b * T * g.a.kronecker g.w

/-- Target data. The ideal target reads the state label W ∈ X by
adding it to the query x ∈ X in memory (using `add x W`); also swaps
the two Y-labels, and carries the idle wire. -/
structure Target where
  I : Type
  X : Type
  Y : Type
  Z : Type
  [finI : Fintype I]
  [finX : Fintype X]
  [finY : Fintype Y]
  [finZ : Fintype Z]
  add : X → X → Z
  γ : ℝ
  ν : ℝ
  τ : ℝ
  C : ℝ
  R : ℝ
  L : ℝ

attribute [instance] Target.finI Target.finX Target.finY Target.finZ

namespace Target

variable (t : Target)

abbrev ports : Ports :=
  ⟨t.I × t.X × t.Y, t.X × t.Y, t.I × t.X × t.Y, t.Z × t.Y⟩

open Classical in
def ideal (K : Type) [Zero K] [One K] : Gate t.ports K :=
  Matrix.of fun cb aw =>
    let ((i, w, h), (x, y)) := aw
    if cb = ((i, w, y), (t.add x w, h)) then 1 else 0

def bitI : ℝ := Real.logb 2 (Fintype.card t.I)
def bitX : ℝ := Real.logb 2 (Fintype.card t.X)
def bitY : ℝ := Real.logb 2 (Fintype.card t.Y)

def M : ℝ := t.bitX + t.bitY
def N : ℝ := t.bitI + t.M

def rankBudget : ℝ := (2 : ℝ) ^ (t.N + t.M - 1000 * t.R)

end Target

/-- Indices in a seam cell: P horizontal, U slant, V vertical. -/
structure CellShape where
  P : Type
  U : Type
  V : Type
  [finP : Fintype P]
  [finU : Fintype U]
  [finV : Fintype V]

attribute [instance] CellShape.finP CellShape.finU CellShape.finV

/-- The network for one cell (eq:S-cell), with memory tuple (b,w). -/
def IsCell [Semiring K] (s : CellShape) (T : Gate p K) : Prop :=
  ∃ (A : p.A → s.P → s.U → K) (C : p.C → s.P → s.U → K)
    (D : s.P → s.P → s.V → K) (E : p.B → p.W → s.U → s.U → s.V → K),
    ∀ c b a w, T (c,b) (a,w) =
      ∑ i, ∑ j, ∑ x, ∑ y, ∑ v, A a i x * C c j y * D i j v * E b w x y v

structure CellBounds (t : Target) {ι : Type} [Fintype ι] (s : ι → CellShape) : Prop where
  count : (Fintype.card ι : ℝ) ≤ (2 : ℝ)^t.ν
  slant (i : ι) : (Fintype.card (s i).U : ℝ) ≤ (2 : ℝ)^t.τ
  vertical (i : ι) : 2 * √t.γ * Real.logb 2 (Fintype.card (s i).V) ≤ t.C
  tag (i : ι) : Real.logb 2 (Fintype.card (s i).V) ≤ t.L
  mass : ∑ i, (Fintype.card (s i).P : ℝ) * Fintype.card (s i).U ≤ (2 : ℝ)^(t.N + t.C)

/-- Terminal seam test. Cell arrays have no height or norm restriction. -/
def Seam [Semiring K] (t : Target) (T : Gate p K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ι → CellShape) (M : ι → Gate p K),
    CellBounds t s ∧ (∀ i, IsCell (s i) (M i)) ∧ T = ∑ i, M i

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Sensor_Game
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Single-gate arithmetic sensor interface

Finite, explicit, game-like variant of P1 §S. A game consists of a `defeated`
predicate on gates (of arbitrary finite sizes) satisfying some closure rules.
The sensor principle is the existence of such a predicate capturing cheap cell sums
yet incompatible with approximating a target.

This formulation avoids global recursion and any need to enumerate all branches or
manage angular limits. A game handles data at every place. Transfer can be invoked
on the fly; stop gauges are just another free move.

* The gate coefficients range over characteristic-zero fields.
* `defeated t r M`: think of `t ∈ [0,1]` as transfer budget **already spent**,
  and `r` an absolute rank tolerance. Larger `t, r` make this a stronger proposition.
* `step` is the paid move; to defeat an algebraic gate it suffices to come close
  (at enough embeddings, possibly to different precisions) to gates at those places
  known defeated.
* Heights and precisions use **natural logs**.
* Sizes of raw ports, norms of gauges, number of possible continuations and algebraic degrees
  don't enter the cost.

There is deliberately no rule about individual prices, asymptotic ensembles or powers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open MatrixApprox Arith Arith.Emb

structure Game (L cost : ℝ) where
  defeated {K : Type} [Field K] [CharZero K] {p : Ports} (t r : ℝ) (M : Gate p K) : Prop
  mono {K : Type} [Field K] [CharZero K] {p : Ports} {t r t' r' : ℝ} {M : Gate p K} :
    t ≤ t' → r ≤ r' → defeated t' r' M → defeated t r M
  restrict {K : Type} [Field K] [CharZero K] {p q : Ports} {t r : ℝ} {M : Gate p K}
      (g : Restr p q K) :
    defeated t r M → defeated t r (g.act M)
  add_rank {K : Type} [Field K] [CharZero K] {p : Ports} {t r d : ℝ} {M X : Gate p K} :
    defeated t (r+d) M → LowRank d X → defeated t r (M + X)
  map_iff {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {p : Ports}
      (φ : K →+* K') {t r : ℝ} {M : Gate p K} :
    defeated (p := p) t r (M.map φ) ↔ defeated t r M
  of_mem_zcl {K : Type} [Field K] [CharZero K] {p : Ports} {t r : ℝ} {M : Gate p K} :
    M.asFn ∈ zcl (Gate.asFn '' {N | defeated t r N}) → defeated t r M
  step {p : Ports} {t t' r : ℝ} {M : Gate p qbar} (H P : Emb qbar → ℝ)
      (ht₀ : 0 ≤ t) (ht : t ≤ t') (ht₁ : t' ≤ 1)
      (hH : light H) (hP : light P) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : ∀ v, 0 ≤ P v)
      (hcost : cost * (L + mean qbar H) ≤ (t' - t) * mean qbar P)
      (hheight : ∀ v : Emb qbar, MatSmall (H v) (M.map v.cHom))
      (hstep : ∀ v : Emb qbar, 0 < P v →
        ∃ N : Gate p _, defeated t' r N ∧ MatSmall (-P v) (M.map v.cHom - N)) :
    defeated t r M

structure Defender (s : Target) extends Game s.L (s.R ^ 100) where
  terminal {K : Type} [Field K] [CharZero K] {p : Ports} {M : Gate p K} {t r : ℝ} :
    t ≤ 1 → r ≤ s.rankBudget → Seam s M → defeated t r M
  good {M : Gate s.ports ℂ} :
    defeated 0 0 M → MatSmall (-(s.R ^ 100 * s.L)) (M - s.ideal ℂ) → False

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiler interface

A version of the polynomial good and terminal operations, for the
single-gate version of the sensor principle. Criteria involve ordinary
finite samples: separation is measured by an interpolation bound;
packing by a plane covering bound. No regularity assumption on the
samples (in particular, no terminal packing grids) is needed.

Use `Strategy` like a `Game`; it suffices that terminal and good
witnesses appear in any state/memory dimensions. To absorb low-rank
corrections: see `Game.defeated.near`. Terminal witnesses themselves
allow no error; to pay for tiny perturbations one may of course
propagate them back to the stopping node that charges precision.

Additional API for `Game`, with transparent `lost` (input is just a
matrix; ports inferred).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MatrixApprox
open Tensor.Sensor
open scoped Kronecker

namespace Tensor.Sensor.Game

variable {l cost t r : ℝ} {G : Game l cost}
  {A W C B A' W' C' B' : Type}
  [Fintype A] [Fintype W] [Fintype C] [Fintype B]
  [Fintype A'] [Fintype W'] [Fintype C'] [Fintype B']
  {K : Type} [Field K] [CharZero K]
  {M : Matrix (C × B) (A × W) K}

abbrev lost (G : Game l cost) (t r : ℝ) (M : Matrix (C × B) (A × W) K) : Prop :=
  G.defeated (p := ⟨A,W,C,B⟩) t r M

end Tensor.Sensor.Game

namespace Compiler

open MumfordTate.L (layout)

structure Strategy (s : Setup) extends Game s.L s.cost where
  terminal {S Y M Y' M' D : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {W : S → D → ℂ}
    {E : Expansion W (Y' × M') (Y × M)} {t r : ℝ} :
    s.Terminal E → t ≤ 1 → r ≤ s.budget →
      toGame.lost t r (layout E.mat)
  good {S Y M Y' M' : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {A : Matrix (S × Y' × M') (S × Y × M) ℂ}
    {N : Matrix ((S × Y') × M') ((S × Y) × M) ℂ} {q r : ℝ} :
    s.Demonstration A q →
      Near r (-s.threshold q) N (layout A) →
        ¬ toGame.lost 0 r N

class Principle : Prop where
  strategy (s : Setup) : s.Valid → Nonempty (Strategy s)

/-! ## Orientation helper -/

def Kernel.transpose {D V U : Type} (K : Kernel D V U) : Kernel D U V where
  Tag := K.Tag
  ker t := (K.ker t).transpose

@[simp] theorem Kernel.size_transpose {D V U : Type} (K : Kernel D V U) :
    K.transpose.size = K.size := rfl

end Compiler
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

namespace LowRank

theorem submatrix [Fintype q] (h : LowRank r A) (f : p → m) (g : q → n) :
    LowRank r (A.submatrix f g) :=
  (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h

end LowRank
end rank

section small

variable [NormedField K]

theorem norm_mul_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le

theorem norm_add_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x+y‖ ≤ exp (max a b + 1) := by
  rw [Real.exp_add]
  calc
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ exp (max a b) + exp (max a b) :=
      add_le_add (hx.trans (Real.exp_le_exp.mpr (le_max_left ..)))
        (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
    _ ≤ _ := by
      simpa only [mul_add, mul_one] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (max a b)).le

theorem norm_finset_sum_le_exp {T : Finset ι} {f : ι → K}
    (h : ∀ i ∈ T, ‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T, f i‖ ≤ exp (a + log T.card) := by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_log hp, mul_comm]

theorem norm_sum_le_exp [Fintype ι] {f : ι → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    ‖∑ i, f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)

namespace MatSmall

theorem submatrix (h : MatSmall a A) (f : p → m) (g : q → n) :
    MatSmall a (A.submatrix f g) :=
  fun i j => h (f i) (g j)

end MatSmall
end small

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_Rank
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared matrix rank lemmas

* Detection of rank by minors
* Invariance by field extension
* Sylvester's rank inequality

`det_submatrix_ne_zero_iff` adapts and generalizes code from
OAI/Computability/VPVNP/RankMinors.lean (OpenAI; Apache-2.0; see LICENSE).
`finrank_map_add_finrank_inf_ker` adapts code from
OAI/Computability/RationalHitting/LaurentReduction.lean (same license).
-/

section

namespace Matrix

variable {K L : Type*} [Field K] [Field L]
variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype q]

open Set in
/-- At the rank of the matrix, the nonzero minors are precisely the pairs of
independent row and column selections. -/
theorem det_submatrix_ne_zero_iff [DecidableEq q] (M : Matrix m n K)
    (hq : M.rank = Fintype.card q) (rows : q → m) (cols : q → n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    -- The selected rows span the whole row space before restriction to the columns.
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    -- Restricting both equal spaces to the selected columns preserves equality.
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card q := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero

lemma exists_independent_rows (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ m, LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨ι, s, hs, hs', hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective s hs
  replace h : Fintype.card q ≤ Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s, hs⟩, hi.comp _ e.injective⟩

lemma exists_independent_cols (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ n, LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)

lemma exists_submatrix_det_ne_zero [DecidableEq q] (M : Matrix m n K)
    (h : Fintype.card q ≤ M.rank) :
    ∃ (f : q ↪ m) (g : q ↪ n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := M.exists_independent_rows h
  let N := M.submatrix f id
  have hN : N.rank = Fintype.card q := N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g, hg⟩ := N.exists_independent_cols hN.ge
  exact ⟨f, g, (N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf, hg⟩⟩

omit [Fintype m] in
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M : Matrix m n K}
    {f : q → m} {g : q → n} (h : (M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _

/-- Detection of rank by (all) minors. -/
theorem le_rank_iff_minor (M : Matrix m n K) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, g, h⟩ := M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_, _, h⟩
  · rintro ⟨f, g, h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h

end Matrix
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Factor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rank factorizations

* Factor a matrix through scalars indexed by any finite set of sufficient size
  (`LowRank.factor`, and `LowRank.factor_small` controlling the factors).
* Select a maximal minor; both corresponding row and column expansions
  have coefficients bounded by 1.
* Rank lower bound witness: a two-sided operation producing an identity.
* The `basisMap` for an index function and extensions by zero.
* Applications to block diagonals.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q K : Type*} {A : Matrix m n K}

section basisMap

section

variable (K) [Zero K] [One K]

open Classical in
/-- Matrix sending basis vector `j` to basis vector `f j`. -/
def basisMap (f : n → m) : Matrix m n K := (1 : Matrix m m K).submatrix id f

theorem basisMap_apply [DecidableEq m] (f : n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap, submatrix_apply, one_apply, id_eq]
  congr

@[simp]
theorem basisMap_id [DecidableEq m] :
    basisMap K (id : m → m) = 1 := by
  ext; rw [basisMap_apply, one_apply]; rfl

end

section

variable [Semiring K]

theorem mul_basisMap [Fintype n] (A : Matrix m n K) (f : p → n) :
    A * basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [mul_apply, basisMap_apply]

theorem basisMap_transpose_mul [Fintype m] (f : p → m) (A : Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id := by
  classical
  ext
  simp [mul_apply, basisMap_apply]

theorem submatrix_eq [Fintype m] [Fintype n] (A : Matrix m n K) (f : p → m) (g : q → n) :
    A.submatrix f g = (basisMap K f)ᵀ * A * basisMap K g := by
  rw [mul_basisMap, basisMap_transpose_mul]; rfl

variable {f : m → p}

theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf : Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply, id_eq, basisMap_apply, one_apply, hf.eq_iff]

variable [Fintype m]

theorem extend_mul_extend [Fintype p] (hf : Function.Injective f)
    (X : Matrix n m K) (Y : Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, basisMap_left_inv hf, Matrix.one_mul]

end

end basisMap

theorem range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X : Matrix p n K, B * X = A := by
  constructor
  · intro h
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff] at h
    change ∀ i, ∃ x, B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ, Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X, rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

section rank

variable [Field K] [Fintype n] [Fintype p]

theorem exists_factor_cols (g : p → n) (h : A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y : Matrix p n K, A.submatrix id g * Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_, mul_basisMap A g⟩

section

variable [DecidableEq p]

/-- The skeleton decomposition by a full-rank minor. -/
theorem skeleton (hr : A.rank ≤ Fintype.card p) {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) :
    A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id = A := by
  obtain ⟨Y, hY⟩ := exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f := f) (g := id) h))
  have e : A.submatrix f id = A.submatrix f g * Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, hY]

variable [Fintype m]

theorem le_rank_iff_op (A : Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L : Matrix p m K, ∃ R : Matrix n p K, L * A * R = 1 := by
  constructor
  · intro h
    obtain ⟨f, g, hfg⟩ := A.exists_submatrix_det_ne_zero h
    refine ⟨(A.submatrix f g)⁻¹ * (basisMap K f)ᵀ, basisMap K g, ?_⟩
    rw [Matrix.mul_assoc _ _ A, Matrix.mul_assoc, ← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L, R, e⟩
    simpa only [e, rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)

end

variable [Fintype m]

theorem op_to_rank (A : Matrix m n K) :
    ∃ L : Matrix (Fin A.rank) m K, ∃ R : Matrix n (Fin A.rank) K, L * A * R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le

theorem factor_rank (A : Matrix m n K) :
    ∃ X : Matrix m (Fin A.rank) K, ∃ Y : Matrix (Fin A.rank) n K, X * Y = A := by
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_, _, skeleton (Fintype.card_fin _).ge h⟩

theorem rank_le_iff_factor (A : Matrix m n K) :
    A.rank ≤ Fintype.card p ↔
      ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A := by
  constructor
  · intro h
    obtain ⟨X, Y, e⟩ := factor_rank A
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
    exact ⟨_, _, (extend_mul_extend f.injective X Y).trans e⟩
  · rintro ⟨X, Y, rfl⟩
    exact (X.rank_mul_le_left Y).trans X.rank_le_card_width

end rank

section block

variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}

theorem MatSmall.blockDiagonal' [NormedField K] (h : ∀ i, MatSmall a (M i)) :
    MatSmall a (blockDiagonal' M) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases e : i = j
  · subst j; rw [blockDiagonal'_apply_eq]
    exact h i x y
  · rw [blockDiagonal'_apply_ne _ _ _ e, norm_zero]
    exact (Real.exp_pos _).le

theorem MatSmall.blockDiagonal [NormedField K] (h : ∀ i, MatSmall a (P i)) :
    MatSmall a (blockDiagonal P) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (MatSmall.blockDiagonal' h).submatrix _ _

variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]

theorem rank_blockDiagonal' [Field K] (M : ∀ i, Matrix (μ i) (ν i) K) :
    (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  calc
    _ = Fintype.card (Σ i, Fin (M i).rank) := ?_
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (M i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (M i))
    refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L, blockDiagonal' R, ?_⟩
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext e)

theorem rank_blockDiagonal [Field K] (P : ι → Matrix m n K) :
    (blockDiagonal P).rank = ∑ i, (P i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)

theorem LowRank.blockDiagonal [Field K] (h : ∀ i, LowRank (r i) (P i)) :
    LowRank (∑ i, r i) (blockDiagonal P) := by
  rw [LowRank, rank_blockDiagonal, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)

end block

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Slots_Packing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packing slots: stacks and coordinates

Warp estimates and stack closure for the three slot predicates:
* `CloseFrom` for bridges (also useful independent of slots)
* `Ready` for reading at the good node
* `Ends` for the terminal nodes

Stacks preserve `Ready` and `Ends` without cost (given a common kernel
at the end). This includes stacking idle copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Compiler MatrixApprox
open Fintype (card)
open MumfordTate.L (layout)

/-! ## Warp estimates -/

section

variable {F X A C A' C' M M' : Type}

namespace MatrixApprox

variable {h r a b : ℝ}
  {T U : Matrix (C × M') (A × M) F} {L : Matrix C' C F} {R : Matrix A A' F}

/-! ## Stack estimates -/

variable [DecidableEq X] {d : X → ℝ} {P Q : X → Matrix (C × M') (A × M) F}

theorem MatSmall.stack [NormedField F] (g : ∀ x, MatSmall h (P x)) :
    MatSmall h (stack P) :=
  (MatSmall.blockDiagonal g).submatrix _ _

variable [Fintype X] [Fintype A] [Fintype C] [Fintype M] [Fintype M']

theorem LowRank.stack [Field F] (g : ∀ x, LowRank (d x) (P x)) :
    LowRank (∑ x, d x) (stack P) :=
  (LowRank.blockDiagonal g).submatrix _ _

end MatrixApprox
end

/-! ## Approximation under warps -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Core_Idle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Permanent idle copies

Lift a Sensor game on *inflated* gates to a game on ordinary gates,
identifying a gate with that gate carrying an extra idle wire (i.e.,
stacked copies). Rank tolerance scales accordingly. This allows a
permanent catalyst of idle copies throughout all good-node and
terminal-node tests, invisible in the interface. Useful because a
packing grid in a terminal node may be bootstrapped out of such copies
without changing the precision hypotheses.

We also prove that to contradict the good-node condition for the inflated
gate it suffices to reach a target defined without these copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Idle

open Tensor.Sensor MatrixApprox
open scoped Kronecker

variable (D : Type) [Fintype D] [DecidableEq D]
variable {p q : Ports} {K K' : Type} {L cost : ℝ}

abbrev ports (p : Ports) : Ports where
  A := D × p.A
  C := D × p.C
  W := p.W
  B := p.B

def inflate [Zero K] (M : Gate p K) : Gate (ports D p) K :=
  stack (fun _ : D => M)

theorem add [AddMonoid K] (M N : Gate p K) :
    inflate D (M + N) = inflate D M + inflate D N := by
  ext cb aw
  simp only [inflate, ports, stack_apply, Matrix.add_apply]
  split
  · rfl
  · rw [add_zero]

theorem sub [AddGroup K] (M N : Gate p K) :
    inflate D (M - N) = inflate D M - inflate D N :=
  eq_sub_of_add_eq (by rw [← add, sub_add_cancel])

theorem map [Semiring K] [Semiring K'] (M : Gate p K) (f : K →+* K') :
    inflate D (p := p) (M.map f) = (inflate D M).map f :=
  (map_stack f (map_zero f) (fun _ : D => M)).symm

theorem lowRank [Field K] {M : Gate p K} {r : ℝ} (h : LowRank r M) :
    LowRank (Fintype.card D * r) (inflate D M) := by
  simpa [inflate] using LowRank.stack (fun _ : D => h)

theorem small [NormedField K] {M : Gate p K} {r : ℝ} (h : MatSmall r M) :
    MatSmall r (inflate D M) :=
  MatSmall.stack (fun _ : D => h)

def restr [Zero K] (g : Restr p q K) : Restr (ports D p) (ports D q) K where
  a := stackWire (fun _ => g.a)
  c := stackWire (fun _ => g.c)
  b := g.b
  w := g.w

omit [Fintype D] in
theorem stack_kron {C C' B B' : Type} [Semiring K]
    (a : D → Matrix C' C K) (b : Matrix B' B K) :
    stack (fun i => a i ⊗ₖ b) = (stackWire a) ⊗ₖ b := by
  ext cb aw
  simp [stack_apply, stackWire_apply, ite_mul]

theorem act [Semiring K] (g : Restr p q K) (M : Gate p K) :
    inflate D (g.act M) = (restr D g).act (inflate D M) := by
  simp only [inflate, Restr.act, restr, ports, Matrix.kronecker]
  rw [stack_mul _ _, stack_mul _ _, stack_kron D (fun _ => g.c),
    stack_kron D (fun _ => g.a)]

open MvPolynomial in
theorem mem_zcl [Field K] {S : Set (Gate (ports D p) K)} {M : Gate p K}
    (h : M.asFn ∈ zcl (Gate.asFn '' {A | inflate D A ∈ S})) :
    (inflate D M).asFn ∈ zcl (Gate.asFn '' S) := by
  let indet : Gate p (MvPolynomial p.Index K) := Matrix.of fun i j => X (i,j)
  have he (A : Gate p K) :
      (fun i => eval A.asFn ((inflate D indet).asFn i)) = (inflate D A).asFn := by
    have eq : indet.map (eval A.asFn) = A := Matrix.ext fun _ _ => eval_X _
    change Gate.asFn ((inflate D indet).map (eval A.asFn)) = _
    rw [← map, eq]
  rw [← he]
  apply mapsTo_zcl_of_polynomial _ _ h
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨_, hA, (he A).symm⟩

def game (G : Game L cost) : Game L cost where
  defeated t r M := G.defeated t (Fintype.card D * r) (inflate D M)
  mono ht hr := G.mono ht (mul_le_mul_of_nonneg_left hr (by positivity))
  restrict g h := by
    rw [act]
    exact G.restrict _ h
  add_rank h hl := by
    rw [add]
    refine G.add_rank ?_ (lowRank D hl)
    rwa [← mul_add]
  map_iff φ := by
    intros
    rw [map]
    exact G.map_iff _
  of_mem_zcl h := G.of_mem_zcl (mem_zcl D h)
  step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost hheight hstep :=
    G.step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost
      (fun v => by rw [← map]; exact small D (hheight v))
      (by
        intro v hv
        obtain ⟨N,hN,hm⟩ := hstep v hv
        exact ⟨_, hN, by rw [← map, ← sub]; exact small D hm⟩)

abbrev target (s : Target) : Target := { s with I := D × s.I, finI := inferInstance }

def split (s : Target) : (target D s).ports.A ≃ D × s.ports.A :=
  Equiv.prodAssoc D s.I _

end Idle

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Core_Numeric
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters and bit costs for the Sensor target
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Setup

open Classical
open Tensor.Sensor Real
open Fintype (card)

variable (s : Setup)

abbrev XGrid := s.B → Fin s.k
abbrev YGrid := s.H → Fin s.k
abbrev ZGrid := s.B → Fin (2*s.k)
abbrev Extra := Fin (s.k ^ s.b)

def plus (x y : s.XGrid) : s.ZGrid :=
  fun i => ⟨(x i).val + (y i).val, by have := (x i).isLt; have := (y i).isLt; omega⟩

def bits := logb 2 s.k

abbrev raw : Target where
  I := s.I
  X := s.XGrid
  Y := s.YGrid
  Z := s.ZGrid
  add := s.plus
  γ := s.Λ ^ 8 / s.bits
  ν := (s.b - s.Λ⁻¹ / 2) * s.bits
  τ := (s.h + s.Λ⁻¹ / 8) * s.bits
  C := s.Λ ^ 4
  R := s.R
  L := s.L

abbrev sensor : Target := Idle.target s.Extra s.raw

def inducedGame (G : Defender s.sensor) : Game s.L s.cost := Idle.game s.Extra G.toGame

/-! ## Good costs -/

def fee (q : ℝ) : ℝ := s.Λ ^ 2 * (s.L + q)

end Setup

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_Grid_Vandermonde
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vandermonde transforms on finite grids

`vander n z`: rows indexed by samples `i : ι`, columns powers `0,...,n-1`. Entry
`z i ^ j` at `(i,j)`. The Lagrange matrix is inverse when there are exactly
`n` distinct samples. We bundle this change of basis in `vanderCoord`, and
estimate its norm. Logs in the estimates are natural.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Matrix Polynomial
open MatrixApprox

variable {ι R K : Type*} {n : ℕ}

section Vander
variable [CommSemiring R] (z : ι → R)

/-- Affine Vandermonde, rectangular with arbitrary row labels. -/
def vander (n : ℕ) (z : ι → R) : Matrix ι (Fin n) R :=
  .of fun i j => z i ^ (j : ℕ)

end Vander

section Interp
variable [Field K] [Fintype ι] {z : ι → K}

open Classical in
/-- Lagrange interpolation matrix. -/
def lagrange (n : ℕ) (z : ι → K) : Matrix (Fin n) ι K :=
  .of fun j i => (Lagrange.basis univ z i).coeff j

end Interp

/-! ## Bounds

We first bound the Lagrange coefficients for an absolute value. The parameter
`c` in `v(x-y) ≤ c * max(v x, v y)` can be set to 2 in general or 1 if nonarchimedean.
-/

open Real (exp)

section Norm
variable [NormedField K] {z : ι → K} {h : ℝ}

/-- Bounds on both the nodes and their separation. -/
structure Tame (h : ℝ) (z : ι → K) : Prop where
  nonneg : 0 ≤ h
  norm_le (i : ι) : ‖z i‖ ≤ exp h
  sep (i i' : ι) : i ≠ i' → exp (-h) ≤ ‖z i - z i'‖

end Norm

end OAI.NumberTheory.Transcendence.Grid
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_Grid_Mv
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multivariate Lagrange interpolation with coefficient bounds

For an affine box grid with finitely many nodes on each axis, take the
tensor product of the univariate basis. Here we package the basis elements
as polynomials; we take the number of nodes the same on each axis.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open MvPolynomial

variable {B ι K : Type*} [Fintype B] [Fintype ι]

/-- Turn a vector of bounded exponents into a multiexponent. -/
def toExp {n : ℕ} (e : B → Fin n) : B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b => (e b).val)

local notation "n" => Fintype.card ι

section
variable [Field K]

open Classical in
/-- Fundamental polynomials for interpolation on the grid. -/
def mvL (z : B → ι → K) (i : B → ι) : MvPolynomial B K :=
  ∑ e : B → Fin n, monomial (toExp e) (∏ b : B, lagrange n (z b) (e b) (i b))

end

open Real (exp)

end OAI.NumberTheory.Transcendence.Grid
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Drive_AGL
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine matrices

Pairs of an invertible matrix and a column vector, representing `x ↦ A x + b`.
Used for arithmetic path translations, labeling auxiliary sheets, etc.
-/

section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence

/-- Affine matrix; acts in column convention. -/
@[ext]
structure AGL (ι R : Type*) [DecidableEq ι] [Fintype ι] [CommRing R] where
  lin : GL ι R
  offset : ι → R

namespace AGL

variable {ι R S T : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S] [CommRing T]

/-- Act by the affine matrix. -/
def act (g : AGL ι R) (x : ι → R) : ι → R :=
  g.lin.val *ᵥ x + g.offset

instance instMul : Mul (AGL ι R) := ⟨fun g h => ⟨g.lin * h.lin, g.act h.offset⟩⟩
instance instOne : One (AGL ι R) := ⟨⟨1, 0⟩⟩
instance instInv : Inv (AGL ι R) := ⟨fun g => ⟨g.lin⁻¹, -(g.lin⁻¹.val *ᵥ g.offset)⟩⟩

section
variable (g h : AGL ι R)

@[simp] lemma lin_mul : (g * h).lin = g.lin * h.lin := rfl
@[simp] lemma lin_one : (1 : AGL ι R).lin = 1 := rfl
@[simp] lemma lin_inv : g⁻¹.lin = g.lin⁻¹ := rfl

@[simp] lemma offset_mul : (g * h).offset = g.act h.offset := rfl
@[simp] lemma offset_one : (1 : AGL ι R).offset = 0 := rfl
lemma offset_inv : g⁻¹.offset = -(g.lin⁻¹.val *ᵥ g.offset) := rfl

@[simp] lemma act_zero : g.act 0 = g.offset := by simp [act]
@[simp] lemma act_one (x : ι → R) : (1 : AGL ι R).act x = x := by simp [act]
lemma act_mul (x : ι → R) : (g * h).act x = g.act (h.act x) := by
  simp [act, mulVec_add, add_assoc]

end

instance instGroup : Group (AGL ι R) where
  one_mul g := AGL.ext (by simp) (by simp)
  mul_one g := AGL.ext (by simp) (by simp)
  mul_assoc g h i := AGL.ext (by simp [mul_assoc]) (by simp [act_mul])
  inv_mul_cancel g := AGL.ext (by simp) (by simp [act, offset_inv])

/-- Embed the linear group. -/
def linear : GL ι R →* AGL ι R where
  toFun A := ⟨A, 0⟩
  map_one' := rfl
  map_mul' A B := AGL.ext rfl (by simp)

@[simp] lemma lin_linear (A : GL ι R) : (linear A).lin = A := rfl
@[simp] lemma offset_linear (A : GL ι R) : (linear A).offset = 0 := rfl
@[simp] lemma act_linear (A : GL ι R) (x) : (linear A).act x = A.val *ᵥ x := by simp [act]

/-- Translation. -/
def shift (x : ι → R) : AGL ι R := ⟨1, x⟩

section
variable (x y : ι → R)

@[simp] lemma lin_shift : (shift x).lin = 1 := rfl
@[simp] lemma offset_shift : (shift x).offset = x := rfl
@[simp] lemma act_shift : (shift x).act y = y + x := by simp [act]

@[simp] lemma shift_zero : shift (0 : ι → R) = 1 := rfl

end

/-- Change of scalars. -/
def map (f : R →+* S) : AGL ι R →* AGL ι S where
  toFun g := ⟨GeneralLinearGroup.map f g.lin, f ∘ g.offset⟩
  map_one' := AGL.ext (by simp) (by ext; simp)
  map_mul' g h := AGL.ext (by simp) (by
    funext i
    simp [act, RingHom.map_mulVec])

section

variable (f : R →+* S) (g : AGL ι R)

@[simp] lemma lin_map : (map f g).lin = GeneralLinearGroup.map f g.lin := rfl
@[simp] lemma offset_map : (map f g).offset = f ∘ g.offset := rfl

@[simp] lemma map_linear (A : GL ι R) :
    map f (linear A) = linear (GeneralLinearGroup.map f A) :=
  AGL.ext rfl (by ext; simp)

@[simp] lemma map_shift (x : ι → R) : map f (shift x) = shift (f ∘ x) :=
  AGL.ext (by simp) rfl

@[simp] lemma map_id : map (RingHom.id R) g = g := rfl

end

end AGL
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and monomial evaluation

Basic conversions between polynomials of total degree ≤ d and coordinate vectors
indexed by `Mon σ d`; evaluation on these vectors is dot product with `evalVec d x`.

We include the option-variable description useful for homogenization and for the
monomial count.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {d : ℕ}

lemma degree_opt (m : Option σ →₀ ℕ) : m.degree = m none + m.some.degree :=
  m.sum_option_index (fun _ x => x) (by intros; rfl) (by intros; rfl)

/-- Homogenize a monomial by including one extra variable. -/
def Mon.homogEquiv : Mon σ d ≃ {m : Option σ →₀ ℕ // m.degree = d} where
  toFun m := ⟨m.val.optionElim (d - m.val.degree), by
    rw [degree_opt, Finsupp.some_optionElim, Finsupp.optionElim_apply_none,
      Nat.sub_add_cancel m.le]⟩
  invFun m := ⟨m.val.some, by
    exact le_trans (Nat.le_add_left _ (m.val none))
      ((degree_opt m.val).symm.trans m.property).le⟩
  left_inv m := Mon.ext (Finsupp.some_optionElim _ _)
  right_inv m := Subtype.ext <| by
    change m.val.some.optionElim (d - m.val.some.degree) = m.val
    rw [show d - m.val.some.degree = m.val none by
          have := (degree_opt m.val).symm.trans m.property
          omega, Finsupp.optionElim_some]

@[simp] lemma Mon.homogEquiv_apply (m : Mon σ d) :
    (Mon.homogEquiv m).val = m.val.optionElim (d - m.val.degree) :=
  rfl

variable {R S : Type*}

section

variable [CommMonoid R] [CommMonoid S]

@[simp] lemma evalVec_apply_zero (x : σ → R) : evalVec d x 0 = 1 := by
  simp [evalVec]

end

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

section

variable [CommMonoid R] [CommMonoid S]

/-- Value of a monomial. -/
def monoEval (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun i n => x i ^ n)

@[simp] lemma monoEval_zero (x : σ → R) : monoEval 0 x = 1 := by
  simp [monoEval]

@[simp] lemma monoEval_single (i : σ) (n : ℕ) (x : σ → R) :
    monoEval (Finsupp.single i n) x = (x i) ^ n := by
  simp [monoEval]

lemma map_monoEval {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (m : σ →₀ ℕ) (x : σ → R) :
    f (monoEval m x) = monoEval m (fun i => f (x i)) := by
  simp [monoEval, map_finsuppProd]

end

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

lemma monoEval_X (m : σ →₀ ℕ) :
    monoEval m X = monomial m (1 : R) := by
  rw [monomial_eq, map_one, one_mul, monoEval]

lemma bind₁_monomial_eq (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) (c : R) :
    bind₁ f (monomial m c) = C c * monoEval m f :=
  bind₁_monomial f m c

lemma bind₁_monomial_one (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) :
    bind₁ f (monomial m 1) = monoEval m f := by
  rw [bind₁_monomial_eq, map_one, one_mul]

lemma sum_monomial_coeff_on [Fintype I] (idx : I → σ →₀ ℕ)
    (hi : Function.Injective idx) (p : MvPolynomial σ R)
    (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ∑ i, monomial (idx i) (coeff (idx i) p) = p := by
  classical
  ext m
  by_cases hm : m ∈ Set.range idx
  · obtain ⟨i, rfl⟩ := hm
    simp [coeff_sum, coeff_monomial, hi.eq_iff]
  · have hne (i : I) : idx i ≠ m := fun h => hm ⟨i, h⟩
    have hz : coeff m p = 0 := notMem_support_iff.mp fun h => hm (hp _ h)
    simp [coeff_sum, coeff_monomial, hne, hz]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

lemma subMat_apply (i : I) (j : J) :
    subMat out inp f i j = coeff (inp j) (monoEval (out i) f) :=
  rfl

lemma subMat_X [DecidableEq J] (hi : Function.Injective inp) :
    subMat inp inp X = (1 : Matrix J J R) := by
  classical
  ext i j
  simp [subMat_apply, monoEval_X, coeff_monomial, hi.eq_iff, Matrix.one_apply]

/-- Closure condition: the new monomials are supported on the given list of old ones.
For injective indexing, this is enough for the substitution matrix to compose
and act on evaluation vectors. -/
def ClosedOn : Prop :=
  ∀ i, ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp

variable {out inp f}

lemma coeff_bind₁_of_support [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (f : τ → MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (bind₁ f p) = ∑ i, coeff (out i) p * coeff m (monoEval (out i) f) := by
  conv_lhs => rw [← sum_monomial_coeff_on out hi p hp]
  simp_rw [map_sum, coeff_sum, bind₁_monomial_eq, coeff_C_mul]

variable [Fintype J]

lemma subMat_mul_apply_of_support (hi : Function.Injective inp) {i : I}
    (h : ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp)
    (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) (j : K) :
    (subMat out inp f * subMat inp inp' g) i j =
      subMat out inp' (fun k => bind₁ g (f k)) i j := by
  rw [subMat_apply, ← map_monoEval]
  exact (coeff_bind₁_of_support hi h g (inp' j)).symm

lemma subMat_mul_of_closed (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) :
    subMat out inp f * subMat inp inp' g = subMat out inp' (fun k => bind₁ g (f k)) := by
  ext i j
  exact subMat_mul_apply_of_support hi (h i) inp' g j

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma affine_eq :
    affine M b = M.map C *ᵥ X + C ∘ b :=
  rfl

lemma eval₂Hom_affine (φ : R →+* S) (x : σ → S) (i : τ) :
    eval₂Hom φ x (affine M b i) = (M.map φ *ᵥ x + φ ∘ b) i := by
  simp [affine, Matrix.mulVec, dotProduct]

lemma bind₁_affine (g : σ → MvPolynomial υ R) (i : τ) :
    bind₁ g (affine M b i) = (M.map C *ᵥ g) i + C (b i) :=
  eval₂Hom_affine M b C g i

lemma bind₁_affine_affine [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (i : τ) :
    bind₁ (affine N c) (affine M b i) =
      affine (M * N) (M *ᵥ c + b) i := by
  rw [bind₁_affine]
  simp [affine_eq, Matrix.mulVec_add, Matrix.map_mul, RingHom.map_mulVec,
    add_assoc]

@[simp] lemma affine_one [DecidableEq σ] :
    affine (1 : Matrix σ σ R) 0 = X := by
  funext i
  simp [affine, Matrix.one_apply]

@[simp] lemma coeff_zero_affine (i : τ) :
    coeff 0 (affine M b i) = b i := by
  classical
  simp [affine, coeff_sum, coeff_C_mul, coeff_X', coeff_C]

@[simp] lemma coeff_single_affine (i : τ) (j : σ) :
    coeff (Finsupp.single j 1) (affine M b i) = M i j := by
  classical
  have ne : 0 ≠ Finsupp.single j (1 : ℕ) := Ne.symm (by simp)
  simp [affine, coeff_sum, coeff_C_mul, coeff_X, coeff_X', coeff_C, ne,
    (Finsupp.single_left_injective (one_ne_zero (α := ℕ))).eq_iff]

lemma mem_support_affine (i : τ) (m : σ →₀ ℕ) :
    m ∈ (affine M b i).support ↔
      (∃ j, m = Finsupp.single j 1 ∧ M i j ≠ 0) ∨ (m = 0 ∧ b i ≠ 0) := by
  classical
  rw [mem_support_iff]
  change coeff m (affine M b i) ≠ 0 ↔ _
  constructor
  · intro h
    by_cases hz : 0 = m
    · subst m
      rw [coeff_zero_affine] at h
      exact .inr ⟨rfl, h⟩
    by_cases hs : ∃ j, Finsupp.single j 1 = m
    · obtain ⟨j, rfl⟩ := hs
      rw [coeff_single_affine] at h
      exact .inl ⟨j, rfl, h⟩
    push Not at hs
    simp [affine, coeff_sum, coeff_C_mul, coeff_X, coeff_X', coeff_C, hz, hs] at h
  · rintro (⟨j, rfl, hj⟩ | ⟨rfl, hb⟩)
    · rwa [coeff_single_affine]
    · rwa [coeff_zero_affine]

lemma totalDegree_affine_le (i : τ) :
    (affine M b i).totalDegree ≤ 1 := by
  refine totalDegree_le_iff.mpr fun m hm => ?_
  rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩ <;> simp

end affine

lemma totalDegree_monoEval_le {f : τ → MvPolynomial σ R}
    (hf : ∀ i, (f i).totalDegree ≤ d) (m : τ →₀ ℕ) :
    (monoEval m f).totalDegree ≤ m.degree * d := by
  rw [← bind₁_monomial_one]
  exact (totalDegree_bind₁_le hf _).trans
    (Nat.mul_le_mul_right d (totalDegree_monomial_le _ _))

lemma totalDegree_le_iff_Mon {p : MvPolynomial σ R} :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support, m ∈ Set.range (@Mon.val σ d) := by
  rw [totalDegree_le_iff]
  constructor
  · exact fun h m hm => ⟨⟨m, h m hm⟩, rfl⟩
  · intro h m hm
    obtain ⟨j, rfl⟩ := h m hm
    exact j.le

section affMat

variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)

lemma totalDegree_monoEval_affine_le (m : τ →₀ ℕ) :
    (monoEval m (affine M b)).totalDegree ≤ m.degree := by
  simpa using totalDegree_monoEval_le (totalDegree_affine_le M b) m

lemma closedOn_affine :
    ClosedOn (@Mon.val τ d) (@Mon.val σ d) (affine M b) :=
  fun m => totalDegree_le_iff_Mon.mp ((totalDegree_monoEval_affine_le M b m.val).trans m.le)

@[simp] lemma affMat_one [DecidableEq σ] :
    affMat d (1 : Matrix σ σ R) 0 = 1 := by
  rw [affMat, affine_one, subMat_X _ Mon.val_injective]

lemma affMat_mul [Fintype υ] (N : Matrix σ υ R) (c : σ → R) :
    affMat d M b * affMat d N c = affMat d (M * N) (M *ᵥ c + b) := by
  unfold affMat
  rw [subMat_mul_of_closed Mon.val_injective (closedOn_affine d M b)]
  simp_rw [bind₁_affine_affine]

end affMat

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/

namespace OAI.NumberTheory.Transcendence.AGL

open Matrix PolyAction

variable {ι R S : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S]
variable (d : ℕ)

/-- Representation on monomials of degree ≤ d (evaluation-column convention). -/
def sym : AGL ι R →* GL (Mon ι d) R :=
  MonoidHom.toHomUnits {
    toFun := fun g => affMat d g.lin.val g.offset
    map_one' := affMat_one d
    map_mul' := fun g h => (affMat_mul d g.lin.val g.offset h.lin.val h.offset).symm
  }

open MvPolynomial (aeval X)

end OAI.NumberTheory.Transcendence.AGL
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Samples
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resolving samples and plane covers

Interpolation criteria and stability rules. Also estimates for the
multivariate Lagrange basis, and affine-plane covering criteria.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MvPolynomial
open Fintype (card)
open Real (exp)
open scoped Matrix

namespace Compiler.Samples

/-! ## Resolution calculus -/

variable {A B S T : Type}

/-- Recover evaluation at a single point x. -/
def Recovers [Fintype S] (d : ℕ) (h : ℝ) (W : S → B → ℂ) (x : B → ℂ) : Prop :=
  ∃ a : S → ℂ,
    (∑ i, ‖a i‖) ≤ exp h ∧
    ∀ p : MvPolynomial B ℂ, p.totalDegree ≤ d →
      eval x p = ∑ i, a i * eval (W i) p

/-! ## Grids -/

open Grid

end Compiler.Samples

namespace Grid

/-- Unit grid in [0,1]. -/
def unitPoint (n : ℕ) (i : Fin n) : ℂ := (i.val : ℂ) / n

theorem unitPoint_norm {n : ℕ} (i : Fin n) : ‖unitPoint n i‖ ≤ 1 := by
  rw [unitPoint, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr i.isLt.le) (by positivity)

end Grid

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Core_Encode
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomials for the reading operation

Use two nested cube grids, both in the unit polydisk, of width k
and 3k. The latter provides padding so that evaluating at `z - w`
always lands exactly on-grid at target queries w and z.

`pin` is the small-grid Lagrange indicator (used both on the base
point and on the exchanging state variable).
`ask` is a joint large-grid Lagrange indicator (on both memory
variables).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open MvPolynomial
open Fintype (card)
open Real (exp)

/-! ## Coefficients in spanning exponents -/

namespace Spans
open PolyAction

variable {σ U : Type} {d : ℕ} {a : U → σ →₀ ℕ} (h : Spans d a)

def letter (h : Spans d a) (m : Mon σ d) : U := (h m.val m.le).choose

def encode (h : Spans d a) (p : MvPolynomial σ ℂ) : U → ℂ :=
  Function.extend h.letter (fun m => coeff m.val p) (fun _ => 0)

end Spans

/-! ## Nested grids -/

namespace Setup

open Classical Grid
variable (s : Setup) {σ : Type}

def shortFin (i : Fin s.k) : Fin (3*s.k) := ⟨i, by have := i.isLt; omega⟩

def tiny (i : Fin s.k) := unitPoint (3*s.k) (s.shortFin i)

def node (x : σ → Fin s.k) : σ → ℂ := fun i => s.tiny (x i)

theorem node_norm (x : σ → Fin s.k) (i : σ) : ‖s.node x i‖ ≤ 1 := unitPoint_norm _

def zShift (z : s.ZGrid) (i : s.B) : Fin (3*s.k) :=
  ⟨(z i).val + s.k, by have := (z i).isLt; omega⟩

def zNode (z : s.ZGrid) : s.B → ℂ := fun i => unitPoint _ (s.zShift z i)

def joint (x : s.XGrid) (y : s.YGrid) : s.B ⊕ s.H → Fin (3*s.k) :=
  Sum.elim (fun i => ⟨(x i).val + s.k, by have := (x i).isLt; omega⟩)
    (fun i => s.shortFin (y i))

def diff (z : s.ZGrid) (w : s.XGrid) (y : s.YGrid) : s.B ⊕ s.H → Fin (3*s.k) :=
  Sum.elim (fun i => ⟨(s.zShift z i).val - (w i).val,
    (Nat.sub_le ..).trans_lt (s.zShift z i).isLt⟩)
    (fun i => s.shortFin (y i))

variable [Fintype σ]

def pin (x : σ → Fin s.k) : MvPolynomial σ ℂ := mvL (fun _ => s.tiny) x

def ask (x : s.XGrid) (y : s.YGrid) : MvPolynomial (s.B ⊕ s.H) ℂ :=
  mvL (fun _ => unitPoint _) (s.joint x y)

end Setup

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Change of coordinates

`Coord m n K` is a change of coordinates (mutually inverse pair of
matrices), from `n` to `m`. For `G : Coord m n K`, `H : Coord p q K`,
`G.change H` takes a matrix from `q` to `n` and returns a matrix from
`p` to `m`.

* Composition: `Coord.comp_change`, `Coord.change_mul`.
* Constructors: `Coord.of` (check inverse with any decidable equalities),
  `perm`, `refl`, `map`, `diagonal`, `kronecker`, `blockDiagonal`, ...
* Estimates `Near.change`, `Coord.Small.comp`, ...
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

open scoped Kronecker

variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]

namespace Coord

section

variable [Semiring K]

@[simps]
def of [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K)
    (h : A * B = 1) (h' : B * A = 1) : Coord m n K where
  mat := A
  inv := B
  mat_inv := by intro; rw [h]; congr; exact Subsingleton.elim ..
  inv_mat := by intro; rw [h']; congr; exact Subsingleton.elim ..

@[ext]
theorem ext {G H : Coord m n K} (h : G.mat = H.mat) : G = H := by
  classical
  have e : G.inv = H.inv := by
    rw [← Matrix.mul_one G.inv, ← H.mat_inv, ← Matrix.mul_assoc, ← h,
        inv_mat, Matrix.one_mul]
  cases G; cases H
  exact Coord.mk.injEq .. |>.mpr ⟨h, e⟩

end

section

variable [CommSemiring K]

@[simps (rhsMd := .default)]
def kronecker (G : Coord m n K) (H : Coord p q K) :
    Coord (m × p) (n × q) K := by
  classical
  exact of (G.mat ⊗ₖ H.mat) (G.inv ⊗ₖ H.inv)
    (by rw [← mul_kronecker_mul, mat_inv, mat_inv, one_kronecker_one])
    (by rw [← mul_kronecker_mul, inv_mat, inv_mat, one_kronecker_one])

@[simps]
def transpose (G : Coord m n K) : Coord n m K where
  mat := G.matᵀ
  inv := G.invᵀ
  mat_inv := by intro; rw [← transpose_mul, inv_mat, transpose_one]
  inv_mat := by intro; rw [← transpose_mul, mat_inv, transpose_one]

end

section

variable [Semiring K]

@[simps (rhsMd := .default)]
def ofUnits [DecidableEq m] (U : (Matrix m m K)ˣ) : Coord m m K :=
  of U (↑U⁻¹) U.mul_inv U.inv_mul

variable [DecidableEq ι] [Fintype ι]

@[simps (rhsMd := .default)]
def blockDiagonal (G : ι → Coord m n K) : Coord (m × ι) (n × ι) K := by
  classical
  refine of (Matrix.blockDiagonal fun i => (G i).mat)
    (Matrix.blockDiagonal fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)

variable {μ ν ρ τ : ι → Type*}
  [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  [∀ i, Fintype (ρ i)] [∀ i, Fintype (τ i)]

@[simps (rhsMd := .default)]
def blockDiagonal' (G : ∀ i, Coord (μ i) (ν i) K) :
    Coord (Σ i, μ i) (Σ i, ν i) K := by
  classical
  refine of (Matrix.blockDiagonal' fun i => (G i).mat)
    (Matrix.blockDiagonal' fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)

end

end Coord


end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Core_Extract
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open Classical
open Tensor.Sensor MatrixApprox MvPolynomial
open MumfordTate.L (layout)
open Real (exp)

variable {S Y M Y' M' : Type}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
variable {A : Matrix (S × Y' × M') (S × Y × M) ℂ}

namespace Setup.Demonstration

variable {s : Setup} {q : ℝ} (d : s.Demonstration A q)

theorem recovers (i : s.I) (w : s.XGrid) :
    Samples.Recovers s.degree q (d.sample i) (s.node w) := by
  simpa [Samples.Recovers] using d.solves i 0 le_rfl (s.node w)
    (fun b => (s.node_norm w b).trans (Real.exp_zero.symm.le))

def weight (i : s.I) (w : s.XGrid) : d.J → ℂ := (d.recovers i w).choose

def sector (i : s.I) (j : d.J) := d.pick (i,j)

-- Explicit d binder, because predicate/term returns fixed type.
def extraction (d : s.Demonstration A q) :
    Restr ⟨S × Y, M, S × Y', M'⟩ s.raw.ports ℂ where
  a := Matrix.of fun ky iwh =>
    Function.extend d.pick
      (fun ij =>
        if ij.1 = iwh.1 then
          eval (d.sample ij.1 ij.2) (s.pin iwh.2.1) *
          d.states.encode (s.pin iwh.2.2) ky.2
        else 0)
      (fun _ => 0) ky.1
  w := Matrix.of fun m xy => d.memory.encode (s.ask xy.1 xy.2) m
  c := Matrix.of fun iwt ky =>
    Function.extend (d.sector iwt.1)
      (fun j => d.weight iwt.1 iwt.2.1 j * powMon (d.y' ky.2) (s.node iwt.2.2))
      (fun _ => 0) ky.1
  b := Matrix.of fun zv m =>
    powMon (d.m' m) (Sum.elim (s.zNode zv.1) (s.node zv.2))

/-! ## Decoding reduces to selected sectors -/

/-! ## Reading at one sample -/

/-! ## Interpolate -/

/-! ## Bounds on the restriction -/

open Fintype (card)

end Setup.Demonstration

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Core_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Terminal packing by degeneration

Given a terminal expansion, cover the sector points by planes, and
choose lifts to plane coordinates consistently within each sector-point
fiber. Each plane gets a standard interpolation grid. We cannot pay the
grid cardinality factor in horizontal mass without somehow packing. But it may be
impossible to choose a grid that physically contains the sector points!
Our solution:

* Borrow k^d permanent idle copies (one small grid of plane coordinates).
* Use these to split each sector point into a tiny grid in plane
  coordinates. Perturb the plane kernel accordingly; we only have to
  pack this perturbed gate since it tends to the desired one.
* Interpolate between the tiny and standard grids, allowing degree
  padding by the degree of the kernel.
* Thus make one cell per plane and standard-grid point on it.
  The horizontal only carries a sector (and remaining copies), and
  the slants only state letters other than sector. The vertical carries
  the terminal tag.

No size estimates on the planes, kernels, or interpolants are needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Setup

open Classical
open Tensor.Sensor MvPolynomial Grid PolyAction
open MumfordTate.L (layout)
open Fintype (card)
open Real (exp log)
open scoped Matrix

/-! ## Cell lemma -/

/-! ## The grid interpolation identity -/

namespace Tiny

variable {d k n : ℕ}

abbrev Point (d k : ℕ) := Fin d → Fin k

def std (_ : Fin d) (i : Fin k) : ℂ := i.val

def axis (z : Fin d → ℂ) (ε : ℂ) (b : Fin d) (i : Fin k) : ℂ :=
  z b + ε * i.val

def coord (m : Point d k) : Fin d → ℂ := fun b => std b (m b)

def shift (z : Fin d → ℂ) (ε : ℂ) (a : Point d k) : Fin d → ℂ :=
  fun b => axis z ε b (a b)

def left (z : Fin d → ℂ) (ε : ℂ) (a : Point d k) (m : Point d (k+n)) :=
  eval (coord m) (mvL (axis z ε) a)

def right (z : Fin d → ℂ) (ε : ℂ) (a : Point d k) (m : Point d (k+n)) :=
  eval (shift z ε a) (mvL std m)

end Tiny

/-! ## Planar model -/

variable {D S Y M Y' M' : Type}
variable {W : S → D → ℂ}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']

structure Plan (s : Setup) (E : Expansion W (Y' × M') (Y × M)) where
  terminal : s.Terminal E
  n : ℕ
  hn : (n : ℝ) ≤ exp s.Λ * s.k
  d : ℕ
  hd : d ≤ s.b
  G : Type
  [finiteG : Fintype G]
  hg : card G * (s.k : ℝ)^d ≤ exp (((s.b : ℝ) - s.Λ⁻¹) * log s.k)
  group : S → G
  pos : S → Fin d → ℂ
  consistent : ∀ t i j, E.aux t i j ≠ 0 → group i = group j ∧ pos i = pos j
  poly : G → E.Tag → Y' × M' → Y × M → MvPolynomial (Fin d) ℂ
  deg : ∀ g t u v, (poly g t u v).totalDegree ≤ n
  center : ∀ i t u v, eval (pos i) (poly (group i) t u v) = eval (W i) (E.ker t u v)

attribute [instance] Plan.finiteG

variable {s : Setup} {E : Expansion W (Y' × M') (Y × M)}

abbrev portsOf (s : Setup) (_E : Expansion W (Y' × M') (Y × M)) : Ports :=
  Idle.ports s.Extra ⟨S × Y, M, S × Y', M'⟩

namespace Plan

variable (p : Plan s E)

abbrev Rest := Fin (s.k^(s.b-p.d))

def idle : s.Extra ≃ p.Rest × Tiny.Point p.d s.k :=
  Fintype.equivOfCardEq (by
    simp [Extra, Rest, Tiny.Point, ← pow_add, Nat.sub_add_cancel p.hd])

/-- Inflate the gate; use each copy's own perturbed point. -/
def perturbed (ε : ℂ) : Gate (s.portsOf E) ℂ :=
  Matrix.of fun ((b,i,y'),w') ((a,j,y),w) =>
    if b = a then
      ∑ t, E.aux t i j * eval (Tiny.shift (p.pos i) ε (p.idle b).2)
        (p.poly (p.group i) t (y',w') (y,w))
    else 0

/-! ## Cells -/

abbrev Index := p.G × Tiny.Point p.d (s.k+p.n)
abbrev Wire := p.Rest × S

def shape (l : p.Index) : CellShape where
  P := {w : p.Wire // p.group w.2 = l.1}
  U := Y ⊕ Y'
  V := E.Tag

def wireCoeff (j i : p.Wire) (t : E.Tag) : ℂ :=
  if i.1 = j.1 then E.aux t i.2 j.2 else 0

def cell (ε : ℂ) (l : p.Index) : Gate (s.portsOf E) ℂ :=
  Matrix.of fun ((b,i,y'),w') ((a,j,y),w) =>
    if p.group i = l.1 then
      ∑ t,
        Tiny.left (p.pos i) ε (p.idle a).2 l.2 *
        Tiny.right (p.pos i) ε (p.idle b).2 l.2 *
        p.wireCoeff ((p.idle a).1,j) ((p.idle b).1,i) t *
        eval (Tiny.coord l.2) (p.poly (p.group i) t (y',w') (y,w))
    else 0

/-! ## Accounting -/

end Plan

end Setup

/-! ## Compiler principle -/

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Drive_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A path-drive interface

Gate to translate by an integral vector in arbitrary polynomial registers.
This interface unifies the loop/path analytic inputs used by the circuits.

* `Vertex`: a matrix of periods and an integral Galois action.
* `Deck`: auxiliary labels required for accurate arithmetic simulation of
  translations in period coordinates. Includes a frame modulo `n` and local
  lifts of offsets to small tiles.
* `Gate`: transfer estimates from the path construction. Ideal simulation at
  the distinguished embedding; at much higher accuracy, localization into
  tiles with small rank loss. Galois equivariance permits using localized
  simulations at many embeddings.
* `Vertex.Ready`: existence with the scalability we need (the analytic
  proof uses an explicit-precision version of Cauchy matrices). This includes
  uniformity as all the finite parameters vary. As in the circuit methods,
  constants depending on *fixed* paths/vertices are harmless here.

Throughout, matrices act on columns and `P` sends Betti coordinates to de Rham.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The auxiliary sheets and labels, common to several gates. -/
structure Deck (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) where
  H : Type
  [decEq : DecidableEq H]
  [fin : Fintype H]
  [ne : Nonempty H]
  frame : H → AGL ι (ZMod n)
  gal : GK K →* Equiv.Perm H
  move : (ι → ℤ) → Equiv.Perm H
  threshold : ℕ
  tile : ℕ → H → AGL ι ℤ

attribute [instance] Deck.decEq Deck.fin Deck.ne

end OAI.NumberTheory.Transcendence.Drive
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Groups_RSys_Matrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix tensor operations and tensor expressions

Low-level API over arbitrary commutative rings. Column vectors.
* `FI` bundles finite index types.
* `glSum`, `glTens`, `glDual`: blocks, Kronecker product, contragredient,
  bundled as group morphisms.
* `TensorExpr`: formal +,⊗,dual expressions in a generator and the tensor unit.
  `TensorExpr.eval` on invertible matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker TensorProduct

/-- Bundle index types. Unlike `FintypeCat`, remembers both instances, so that
e.g. square matrices have definitionally the expected "one" and multiplication.
Use for quantification/packaging; ordinary declarations can just use unbundled
`(n : Type) [DecidableEq n] [Fintype n]`. -/
structure FI where
  α : Type
  [dec : DecidableEq α]
  [fin : Fintype α]

attribute [instance] FI.dec FI.fin

instance instCoeSortFIType : CoeSort FI Type := ⟨FI.α⟩

/-! ## Column vectors and the usual direct sum, tensor product and dual

We give the correspondence also on general rectangular matrices (not just GL).
-/

end OAI.NumberTheory.Transcendence.Groups
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_Kalman
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The label game

Shared by papers 2, 4 and 5. For context see paper 1 Sections D,L,S (the
sensors and their use in de Rham rigidity); we use a different multistep
strategy in a setting of unipotent curve transports. The mathematical
idea of the game is elementary control over a finite field, iterated many
times. The main point of this interface is to isolate the control argument
from the sensor construction and price obstruction.

The labels are points in the Betti lattice mod a fixed modulus. To simplify
normalizations at infinity we work with their **numerators** (divide by the
modulus on passage from a label lift to a point in a real torus). A single
move of the game includes a simultaneous Galois conjugation on all labels,
followed by small label corrections, individually. One may restrict the
conjugation to a chosen positive density event; the adversary is free to
choose the actual conjugating element within that event.

`Obstacle` is the quantitative interface on the sensor side. It roughly
says that if we start with a grid transverse to a functional, then there
is no winning strategy (i.e. no way to make the labels coalesce) in which
all the corrections are in the direction of a short approximate zero.
`Rigid` is the corresponding interface on the application side; a much
easier condition on an orbit span is enough in place of the winning
strategy.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
open Arith Matrix

/-! ## Scale choices

Very generous exponents; all applications use unbounded `s`. The
definitions of large parameters are opaque; e.g., use `digits_def`
to unfold when needed.
-/

/-- Nominal memory alphabet size. -/
irreducible_def alphabet (s : ℕ) : ℕ := 2 ^ (s ^ 10000)

/-- Number of p-adic digits we try to eliminate. -/
irreducible_def digits (s : ℕ) : ℕ := s ^ 20000

/-- Primary part of the modulus, controlling each correction's numerator. -/
def primary (s : ℕ) (p : Nat.Primes) : ℕ := p.val ^ digits s

/-- Smaller auxiliary factor: we accept a residual uncertainty of labels at
this level. Its role is to make the corrections tiny at infinity. -/
irreducible_def extra (s : ℕ) : ℕ := 2 ^ (s ^ 5000) + 1

def level (s : ℕ) (p : Nat.Primes) : ℕ := primary s p * extra s

theorem primary_dvd_level (s : ℕ) (p : Nat.Primes) : primary s p ∣ level s p :=
  dvd_mul_right ..

instance instNeZeroNatAlphabet (s : ℕ) : NeZero (alphabet s) :=
  ⟨by rw [alphabet_def]; positivity⟩

instance instNeZeroNatPrimary (s : ℕ) (p : Nat.Primes) : NeZero (primary s p) :=
  ⟨pow_ne_zero _ p.2.ne_zero⟩

instance instNeZeroNatExtra (s : ℕ) : NeZero (extra s) :=
  ⟨by rw [extra_def]; exact Nat.succ_ne_zero _⟩

instance instNeZeroNatLevel (s : ℕ) (p : Nat.Primes) : NeZero (level s p) :=
  ⟨mul_ne_zero (NeZero.ne (primary s p)) (NeZero.ne (extra s))⟩

/-- Terminal number of allowed distinct labels. -/
irreducible_def lastWidth (s : ℕ) : ℕ := 2 ^ (s ^ 6000)

/-- Requested precision / height ratio. -/
irreducible_def precision (s : ℕ) : ℝ := Real.exp ((s:ℝ) ^ 30000)

variable (s : ℕ) (p : Nat.Primes) (K : IntermediateField ℚ ℂ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A successful strategy with `d` rounds remaining for the set `W`.
Conjugations are restricted to a specified positive-mass event in the
absolute Galois group. The strategy can depend on which element of the
event was used. -/
def Win (gal : GK K →* GL ι (ZMod (level s p))) (e : ι → ℤ) :
    ℕ → Set (ι → ZMod (level s p)) → Prop
  | 0, W => W.ncard ≤ lastWidth s
  | d+1, W =>
      Often (Real.exp (-((s:ℝ)^2))) fun g =>
        ∃ hg : g ∈ GK K, ∃ W', Win gal e d W' ∧
          ∀ x ∈ W, ∃ c : ℕ, c ≤ primary s p ∧
            (gal ⟨g, hg⟩).val *ᵥ x + (fun i => c * (e i : ZMod (level s p))) ∈ W'

/-- Numerical tests common to both interfaces.

* `f`: an algebraic de Rham functional, with coordinates in `K` and
  logarithmic height bounded by `B`.
* `e`: a short integral Betti vector with tiny evaluation.
* `v`: an integral Betti vector whose evaluation, on the contrary, is
  well separated from zero. We will start with all multiples of `v`
  at the game modulus.
-/
structure Test (P : GL ι ℂ) (B : ℝ) (f : ι → qbar) (e v : ι → ℤ) : Prop where
  dim_le : Fintype.card ι ^ 2 ≤ s
  prime_le : p.val ≤ s
  field_le : Module.finrank ℚ K ≤ 2 ^ s
  height_ge : 1 ≤ B
  defined_over (i : ι) : (f i : ℂ) ∈ K
  height_le : affineHeight f ≤ B
  impulse_le (i : ι) : ‖e i‖ ≤ 2 ^ s
  tiny : ‖(fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))‖ ≤
    Real.exp (-(precision s * B))
  lift_le (i : ι) : ‖v i‖ * (alphabet s : ℝ) ^ 100 ≤ level s p
  separation : Real.exp (-B) ≤
    ‖(fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (v i : ℂ)))‖

/-- Label game obstruction (to be proved by sensor arguments). -/
def Obstacle (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (B : ℝ) : Prop :=
  ∀ f e v, Test s p K P B f e v →
  ∀ d : ℕ, (d:ℝ) ≤ Real.exp ((s:ℝ)^2) →
  ∀ W, (∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) →
  ¬ Win s p K gal e d W

def project (s : ℕ) (p : Nat.Primes) : ZMod (level s p) →+* ZMod (primary s p) :=
  ZMod.castHom (primary_dvd_level s p) _

/-- Linear span of the orbit of `e` modulo `primary s p`. -/
def reachable (gal : GK K →* GL ι (ZMod (level s p))) (e : ι → ℤ) :
    Submodule (ZMod (primary s p)) (ι → ZMod (primary s p)) :=
  Submodule.span _ (Set.range fun g =>
    ((gal g).val.map (project s p)) *ᵥ (fun i => (e i : ZMod (primary s p))))

/-- Quantitative rigidity test: the orbit of a tiny direction cannot span
a transverse direction, even modulo the primary part. -/
def Rigid (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (B : ℝ) : Prop :=
  ∀ f e v, Test s p K P B f e v →
  (fun i => (v i : ZMod (primary s p))) ∉ reachable s p K gal e

/-- Passing from the game to rigidity by digital control. -/
def ControlLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (_ : Continuous gal)
    (B : ℝ), Obstacle s p K P gal B → Rigid s p K P gal B

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_Kalman_Reach
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The positive law of control
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
open Arith Matrix

/-- Universal control law (independent of any obstruction on the world side).

For every sufficiently large scale `s`, every admissible dimension, modulus,
Galois system, etc., one has a strategy in the label game controlling all the
labels reachable by the given impulse. -/
def ReachLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes), p.val ≤ s →
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K], Module.finrank ℚ K ≤ 2 ^ s →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ^ 2 ≤ s →
  ∀ (gal : GK K →* GL ι (ZMod (level s p))), Continuous gal →
  ∀ e, ∃ d : ℕ, (d:ℝ) ≤ Real.exp ((s:ℝ)^2) ∧
    Win s p K gal e d {x | (fun i => project s p (x i)) ∈ reachable s p K gal e}

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_Kalman_Game
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A digital winning strategy

Think of eliminating one p-adic digit at a time — not in the full lattice
but in the **reachable module** L, which need not be saturated.

On a layer p^j L / p^(j+1) L, the directions p^j g·e span by definition.
Use a bound on the layer cardinality twice:

* We only need a bounded number of such directions.
* We can arrange (with the required Haar mass) to swing any chosen
  direction into the controllable position p^j e.

Thus if the labels are in the span of k directions, one move puts them
in the span of k−1 (the others in the swung frame).

At the end everything is zero modulo the primary part of the modulus;
the terminal width easily covers the rest.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman

open Matrix Arith Function Submodule


/-! ## Two uses of torsion counting -/

variable {ι : Type} [Fintype ι]

variable {s : ℕ} {p : Nat.Primes} {K : IntermediateField ℚ ℂ}

def proj (x : ι → ZMod (level s p)) : ι → ZMod (primary s p) :=
  fun i => project s p (x i)

/-! ## A covering lemma -/

/-! ## Layers -/

structure Plant (s : ℕ) (p : Nat.Primes) (K : IntermediateField ℚ ℂ)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  gal : GK K →* GL ι (ZMod (level s p))
  e : ι → ℤ
  continuous : Continuous gal
  mass : Real.exp (-((s:ℝ)^2)) ≤ ((↑(p.val ^ Fintype.card ι) : ℝ) * Module.finrank ℚ K)⁻¹

namespace Plant

variable [DecidableEq ι] (V : Plant s p K ι)
local notation "R" => ZMod (primary s p)

def act (g : GK K) : (ι → R) →ₗ[R] (ι → R) :=
  ((V.gal g).val.map (project s p)).mulVecLin

def impulse : ι → R := fun i => (V.e i : R)

/-- Scaled impulse in a moved frame. -/
def dir (j : ℕ) (g : GK K) : ι → R :=
  ((p.val : R)^j) • V.act g V.impulse

def layer (j : ℕ) : Submodule R (ι → R) :=
  span _ (Set.range (V.dir j))

variable (j : ℕ)

/-! ## Packets -/

def Good (d : ℕ) (L : Submodule R (ι → R)) : Prop :=
  Win s p K V.gal V.e d {x | proj x ∈ L}

def packet {k : ℕ} (w : Fin k → GK K) : Submodule R (ι → R) :=
  V.layer (j+1) ⊔ span R (Set.range (V.dir j ∘ w))

end Plant

/-! ## Estimates -/

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_LoopD_Lower
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading test and lower bound -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith MixedTate.Kalman Matrix
open Real (exp)

variable {b : Type} [Fintype b]

/-- Basic test data: the common hypotheses in rigidity and amplification arguments. -/
structure Admissible (s : ℕ) (K : IntermediateField ℚ ℂ)
    (B : ℝ) (f : b → qbar) (e : b → ℤ) : Prop where
  dim_le : Fintype.card b ^ 2 ≤ s
  field_le : Module.finrank ℚ K ≤ 2 ^ s
  height_ge : 1 ≤ B
  defined_over (i : b) : (f i : ℂ) ∈ K
  height_le : affineHeight f ≤ B
  impulse_le (i : b) : ‖e i‖ ≤ 2 ^ s

variable [DecidableEq b]

def reading (P : GL b ℂ) (f : b → qbar) (e : b → ℤ) : ℂ :=
  (fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))

end OAI.NumberTheory.Transcendence.LoopD
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The mobile sensor

This development centers on a finite obstruction, `MobilePrinciple`, for arithmetic
matrices implementing operations along short paths. It is an abstraction
and variant of parts of the sensor constructions in the manuscripts.
Instead of a sheaf with many readers and a class of allowed loops or
extensions, it talks about matrices simulating the transportation of a
single "mobile" register to and from a probe where a reading can be made.

* There are two vertices, base (`false`) and probe (`true`). `B` is a
  basis index for a local system, same at both vertices.
* A `World` contains complex comparison matrices `P` (Betti → de Rham),
  and arithmetic "moves" in both directions, one per index in `B`.
  Moves should be thought of as linear combinations of the operations
  on a register induced by parallel transport along paths; outgoing
  ideal paths should give a basis of readings on combining with the
  coordinate reader at the probe.
* `Samples` provides the inputs to be detected using the register. It
  contains torsion labels `λ` at a level `n`, and de Rham vectors `η`
  polynomial in parameters. At an archimedean place the quantity we
  care about is `W=P^{-1}η+λ`, with some lift to characteristic zero.
* Good behavior consists of having sufficiently many distinct values of
  `W`, and being able to simulate the ideal paths. Both require a control
  on precision.
* `Collapse` is a strategy ending with labels occupying few parallel
  hyperplanes. There are two ways to descend: by tiny shifts of labels
  after archimedean Galois transfer, or by p-adic identification of worlds.
  The archimedean steps, including the last, require the ability to localize
  the moves.
* The principle says that, with appropriate sizes, good behavior is
  incompatible with such a strategy.

Norm bounds are entrywise, using natural logs. "Unit" bounds on parameters
mean norm ≤ 1, not necessarily units of the local ring.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open Arith
open PolyAction
open MatrixApprox

/-- Global scales, independent of world and sample data. -/
structure Config where
  /-- complexity scale; assumed sufficiently large -/
  s : ℕ
  /-- basic interpolation scale -/
  k : ℕ
  /-- torsion level -/
  n : ℕ
  /-- lower-order bit scale -/
  ℓ : ℝ

namespace Config

variable (c : Config)

structure Valid (B : Type) [Fintype B] : Prop where
  b_pos : 0 < Fintype.card B
  b_le : Fintype.card B ≤ c.s
  k_ge : exp ((c.s:ℝ)^1000) ≤ c.k
  n_ge : exp ((c.s:ℝ)^250) ≤ c.n
  n_le : (c.n:ℝ) ≤ exp c.ℓ
  ell_ge : (c.k:ℝ) ^ (Fintype.card B + 10) ≤ c.ℓ

/-- joint degree, also sample count along one axis -/
def D (B : Type) [Fintype B] : ℕ :=
  200 * Fintype.card B * c.k

def goodPrec : ℝ := (c.k:ℝ)^1000 * c.ℓ

def stepPrec (H : ℝ) : ℝ := exp ((c.s:ℝ)^10) * H

def rankRatio : ℝ := exp (- ((c.s:ℝ)^50))

def mass : ℝ := exp (- ((c.s:ℝ)^2))

def maxDepth : ℝ := exp (2 * (c.s:ℝ)^2)

def frameBound : ℝ := (c.s:ℝ)^200

def tiny : ℝ := exp (- ((c.s:ℝ)^250))

def planeCount : ℝ := (c.k:ℝ) ^ (1 - (c.s:ℝ)⁻¹)

end Config

abbrev Joint (B : Type) [Fintype B] (c : Config) :=
  Mon (B ⊕ B ⊕ B) (c.D B)

abbrev Sample (B : Type) [Fintype B] (c : Config) :=
  B → Fin (c.D B)

/-- Arithmetic data of the moves.

`J` is an auxiliary index. Each position at a vertex has a handle, a
frame for the local system modulo `n`. Moving between positions transports
torsion elements by identifying the frames.

The matrix of a move acts on the auxiliary and joint monomial indices:
we use total degree on a mobile register plus two memory registers. Our
convention is forwards: evaluation vectors of monomials should go to
linear combinations of evaluation vectors of monomials as columns.
-/
structure World (B : Type) [Fintype B] [DecidableEq B] (c : Config) (J : Type) where
  P : Bool → GL B ℂ
  r : B
  handle : Bool → J → GL B (ZMod c.n)
  Param : Type
  /-- indexed by source vertex (so `false` means outbound move) and path choice -/
  move : Bool → B → Matrix (J × Joint B c) (J × Joint B c) (MvPolynomial Param qbar)
  /-- height charge -/
  H : ℝ

/-- Labels together with de Rham vectors, indexed by "samples". -/
structure Samples (B : Type) [Fintype B] (c : Config) where
  label : Sample B c → B → ZMod c.n
  Param : Type
  η : Sample B c → B → MvPolynomial Param qbar

variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}

def World.atPlace (w : World B c J) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : w.Param → K) (v : Bool) (a : B) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  (w.move v a).map (MvPolynomial.eval₂Hom σ u)

def Samples.atPlace (z : Samples B c) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : z.Param → K) (s : Sample B c) (i : B) : K :=
  MvPolynomial.eval₂Hom σ u (z.η s i)

/-! ### Conventions -/

def UnitBound {ι K : Type} [Norm K] (u : ι → K) : Prop :=
  ∀ i, ‖u i‖ ≤ 1

abbrev refHom : qbar →+* ℂ := qbar.val.toRingHom

def conjHom (g : GQ) : qbar →+* ℂ :=
  refHom.comp g.toRingEquiv.toRingHom

def GLBound {K : Type} [CommRing K] [Norm K] (r : ℝ) (g : GL B K) : Prop :=
  (∀ i j, ‖g.val i j‖ ≤ exp r) ∧ (∀ i j, ‖(g⁻¹).val i j‖ ≤ exp r)

abbrev glCast (K : Type) [CommRing K] : GL B ℤ →* GL B K :=
  GeneralLinearGroup.map (Int.castRingHom K)

def reduce (n : ℕ) (v : B → ℤ) : B → ZMod n :=
  fun i => (v i : ZMod n)

def frac (n : ℕ) (v : B → ℤ) : B → ℂ :=
  fun i => (v i : ℂ) / n

def registerMat (c : Config) {K : Type} [CommRing K] (T : Matrix B B K) :
    Matrix (Joint B c) (Joint B c) K :=
  affMat (c.D B) (Matrix.fromBlocks T 0 0 1) 0

/-- The de Rham transport for an integral path action. -/
def World.action (w : World B c J) (v : Bool) (T : GL B ℤ) : GL B ℂ :=
  w.P (!v) * glCast ℂ T * (w.P v)⁻¹

/-- Absolute allowed rank for a single move. -/
def Config.moveRank (c : Config) (B : Type) [Fintype B] [DecidableEq B]
    (J : Type) [Fintype J] : ℝ :=
  c.rankRatio * Fintype.card (J × Joint B c)

/-! ### Good behavior -/

/-- Ideal matrix: permutation of positions times substitution by transport. -/
def World.ideal [DecidableEq J] (w : World B c J) (v : Bool) (T : GL B ℤ) (p : Equiv.Perm J) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j => if i.1 = p j.1 then
    registerMat c (w.action v T).val i.2 j.2 else 0

/-- Span test for the transported readers. -/
def reads (r : B) (T : B → GL B ℤ) : Matrix B B ℂ :=
  .of fun a i => ((T a).val r i : ℂ)

/-- Simultaneous simulation of outward and return paths (inverse permutations).
No bound is needed on the chosen parameters. -/
def World.Good [DecidableEq J] [Fintype J] (w : World B c J) : Prop :=
  ∃ (T : B → GL B ℤ) (p : B → Equiv.Perm J) (u : w.Param → ℂ),
    (∀ a, GLBound c.s (T a)) ∧
    (∃ L : Matrix B B ℂ, MatSmall c.s L ∧ L * reads w.r T = 1) ∧
    (∀ a i, w.handle true (p a i) = glCast _ (T a) * w.handle false i) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u false a)
        (w.ideal false (T a) (p a))) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u true a)
        (w.ideal true (T a)⁻¹ (p a).symm))

def SumPoint (P : GL B ℂ) (n : ℕ) (η : B → ℂ) (x : B → ℤ) : B → ℂ :=
  (P⁻¹).val *ᵥ η + frac n x

/-! ### Localization

Near any move we ask for a matrix supported on short transports. For
simplicity they are differences of local frames, chosen one per position;
thus a block of the matrix is supported on *one* path action. We need
no bound on the scalars multiplying these path substitutions.
-/

def World.fromFrames (w : World B c J) (v : Bool)
    (F : Bool → J → GL B ℤ) (U : Matrix J J ℂ) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j =>
    U i.1 j.1 * registerMat c (w.action v (F (!v) i.1 * (F v j.1)⁻¹)).val i.2 j.2

def World.Localizes [Fintype J] (w : World B c J) : Prop :=
  ∀ u, UnitBound u → ∃ F : Bool → J → GL B ℤ,
    (∀ v i, GLBound c.frameBound (F v i)) ∧
    ∀ v a, ∃ U : Matrix J J ℂ,
      (∀ i j, U i j ≠ 0 →
        glCast _ (F (!v) i * (F v j)⁻¹) = w.handle (!v) i * (w.handle v j)⁻¹) ∧
      Near (c.moveRank B J) (-c.stepPrec w.H) (w.atPlace refHom u v a)
        (w.fromFrames v F U)

/-! ### Finite-system identifications -/

/-- Reindex the positions in another world by `p`. The finite register change
at the base must be `g`. Allow another such change `g'` at the probe and
a common change of source frame `h`. -/
def HandleMatch (w w' : World B c J) (g : GL B (ZMod c.n))
    (p : Bool → Equiv.Perm J) : Prop :=
  ∃ g' h : GL B (ZMod c.n),
    (∀ i, w'.handle false (p false i) * h = g * w.handle false i) ∧
    (∀ i, w'.handle true (p true i) * h = g' * w.handle true i) ∧
    ∀ x : B → ZMod c.n, (g'.val *ᵥ x) w'.r = x w.r

def reindexed {K : Type} (p : Bool → Equiv.Perm J) (v : Bool)
    (A : Matrix (J × Joint B c) (J × Joint B c) K) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  Matrix.of fun i j => A (p (!v) i.1, i.2) (p v j.1, j.2)

/-- Return to the reference complex world after conjugation. -/
def World.Remarks (w : World B c J) (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∃ p : Bool → Equiv.Perm J,
    HandleMatch w w g p ∧
    ∀ u, UnitBound u → ∃ u', UnitBound u' ∧
      ∀ v a, w.atPlace (conjHom σ) u v a =
        reindexed p v (w.atPlace refHom u' v a)

/-! ### Sample transitions -/

/-- Terminal test: applying σ and returning to reference complex markings
squeezes all the points into a few parallel hyperplanes. -/
def Terminal (z : Samples B c) (P : GL B ℂ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u →
    ∃ (x : Sample B c → B → ℤ) (f : B → ℂ) (values : Finset ℂ),
      (∀ s, reduce c.n (x s) = g.val *ᵥ z.label s) ∧
      (∀ s i, ‖frac c.n (x s) i‖ ≤ exp c.frameBound) ∧
      f ≠ 0 ∧ (values.card : ℝ) ≤ c.planeCount ∧
      ∀ s, f ⬝ᵥ SumPoint P c.n (z.atPlace (conjHom σ) u s) (x s) ∈ values

/-- Tiny relabeling after conjugation. Change de Rham vectors in the
opposite direction so the sum points are preserved to high precision. -/
def Tiny (z z' : Samples B c) (P : GL B ℂ) (H : ℝ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u → ∃ (u' : z'.Param → ℂ) (d : Sample B c → B → ℤ),
    (∀ s, g.val *ᵥ z.label s + reduce c.n (d s) = z'.label s) ∧
    (∀ s i, ‖frac c.n (d s) i‖ ≤ c.tiny) ∧
    ∀ s i,
      ‖z'.atPlace refHom u' s i -
        (z.atPlace (conjHom σ) u s i - (P.val *ᵥ frac c.n (d s)) i)‖ ≤
        exp (-c.stepPrec H)

/-! ### Nonarchimedean transitions -/

section

variable {K : Type} [NormedField K]

open scoped Kronecker

/-- Compare moves between two worlds, in (possibly) different embeddings.
`D` is the de Rham change, `g` the base finite change. -/
def MoveBridge [DecidableEq J] [Fintype J] (w w' : World B c J) (σ τ : qbar →+* K)
    (D : Bool → GL B K) (g : GL B (ZMod c.n)) : Prop :=
  (∀ v, GLBound c.ℓ (D v)) ∧
  (∀ x : B → K, ((D true).val *ᵥ x) w'.r = x w.r) ∧
  ∃ p : Bool → Equiv.Perm J, HandleMatch w w' g p ∧
    ∀ u, UnitBound u → ∃ u', ∀ v a,
      MatSmall (-c.stepPrec w.H)
        (((1 : Matrix J J K) ⊗ₖ registerMat c (D (!v)).val) *
            w.atPlace σ u v a -
          reindexed p v (w'.atPlace τ u' v a) *
            ((1 : Matrix J J K) ⊗ₖ registerMat c (D v).val))

def SampleBridge (z z' : Samples B c) (σ τ : qbar →+* K)
    (D : GL B K) (g : GL B (ZMod c.n)) (H : ℝ) : Prop :=
  (∀ s, z'.label s = g.val *ᵥ z.label s) ∧
  ∀ u, UnitBound u → ∃ u', ∀ s i,
    ‖z'.atPlace τ u' s i - (D.val *ᵥ z.atPlace σ u s) i‖ ≤
      exp (-c.stepPrec H)

def Bridge [DecidableEq J] [Fintype J] (w w' : World B c J) (z z' : Samples B c)
    (σ : qbar →+* K) : Prop :=
  ∃ (τ : qbar →+* K) (D : Bool → GL B K) (g : GL B (ZMod c.n)),
    MoveBridge w w' σ τ D g ∧ SampleBridge z z' σ τ (D false) g w.H

end

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The mobile sensor: statement -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open Arith
open MatrixApprox

variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}

/-! ### Admissible data -/

/-- Use local height bounds on actual specializations over the complete fields. -/
def Charge (H : ℝ) (Bound : Emb qbar → ℝ → Prop) : Prop :=
  ∃ h : Emb qbar → ℝ, Emb.light h ∧ (∀ v, 0 ≤ h v) ∧ Emb.mean qbar h ≤ H ∧
    ∀ v, Bound v (h v)

structure World.Valid [Fintype J] (w : World B c J) : Prop where
  P_bound : ∀ v, GLBound c.s (w.P v)
  reader : ∀ x : B → ℂ, ((w.P true).val *ᵥ x) w.r = x w.r
  H_ge : c.goodPrec ≤ w.H
  height : Charge w.H fun v h =>
    ∀ u, UnitBound u → ∀ p a, MatSmall h (w.atPlace v.cHom u p a)

def Samples.Valid (z : Samples B c) : Prop :=
  Charge c.ℓ fun v h =>
    ∀ u, UnitBound u → ∀ s i, ‖z.atPlace v.cHom u s i‖ ≤ exp h

/-! ### The collapse game -/

variable [Fintype J] [DecidableEq J]

/-- Strategy tree of depth `d`, including one final terminal test at
each leaf. At each step the player chooses a positive-mass set of embeddings
and continues at all of them (independently). -/
def Collapse (w : World B c J) (z : Samples B c) : ℕ → Prop
  | 0 => w.Valid ∧ z.Valid ∧ w.Localizes ∧ Often c.mass fun σ =>
      ∃ g, w.Remarks σ g ∧ Terminal z (w.P false) σ g
  | d+1 => w.Valid ∧ z.Valid ∧ (
      (w.Localizes ∧ Often c.mass (fun σ =>
        ∃ g z', w.Remarks σ g ∧ Tiny z z' (w.P false) w.H σ g ∧ Collapse w z' d))
      ∨ ∃ (p : ℕ) (_ : Fact p.Prime) (σ : qbar →+* ℂ_[p]), Often c.mass fun a =>
        ∃ w' z', Bridge w w' z z' (σ.comp a.toRingEquiv.toRingHom) ∧ Collapse w' z' d)

/-! ### Amplified good behavior (for quantitation)

A variant less demanding on good precision versus grid separation.
The labels themselves must be very small, and the moves must permit a
second, finer localization (with larger frames) at the good parameters.
-/

structure Config.ValidAmp (c : Config) (F U : ℝ) : Prop where
  frame : (c.s:ℝ)^250 ≤ F
  level : exp (100 * F) ≤ c.n
  ample : c.goodPrec ≤ U

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_LoopD_World
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Label game via mobile sensor: statements

We state the two laws deduced from the `MobilePrinciple` and
`AmpPrinciple` respectively. The first is for qualitative rigidity
(and feeds into P5), while the second is for quantitation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp)

/-- Budget of smaller-order logarithmic errors (e.g. dimension costs). -/
irreducible_def overhead (s : ℕ) (B : ℝ) : ℝ :=
  exp ((s:ℝ)^25000) * B

abbrev cfg (s : ℕ) (p : Nat.Primes) (B : ℝ) : Config where
  s
  k := alphabet s
  n := level s p
  ℓ := overhead s B

/-- Move height ceiling. -/
irreducible_def hcap (s : ℕ) (B : ℝ) : ℝ :=
  precision s * B / exp ((s:ℝ)^90)

/-- World conditions at which we can apply both laws. -/
structure WorldInputs {s p B}
    {K : IntermediateField ℚ ℂ}
    {b : Type} [Fintype b] [DecidableEq b]
    {J : Type} [Fintype J] [DecidableEq J]
    (w : World b (cfg s p B) J) (gal : GK K →* GL b (ZMod (level s p))) : Prop where
  card_le : (Fintype.card J : ℝ) ≤ exp (overhead s B)
  valid : w.Valid
  capped : w.H ≤ hcap s B
  localizes : w.Localizes
  remarks : ∀ σ : GK K, w.Remarks σ (gal σ)

/-- If a world has good behavior, there is a label game obstruction. -/
def WorldLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (B : ℝ) (K : IntermediateField ℚ ℂ) [NumberField K]
    (b : Type) [Fintype b] [DecidableEq b]
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (w : World b (cfg s p B) J)
    (gal : GK K →* GL b (ZMod (level s p))),
    WorldInputs w gal → w.Good → Obstacle s p K (w.P false) gal B

/-- Large frame budget (amplification only). -/
irreducible_def ampFrame (s : ℕ) : ℝ := (s:ℝ)^12000

/-- Allows grid separation even a bit below requested precision! -/
def ampU (s : ℕ) (B : ℝ) : ℝ := 2 * (precision s * B)

end OAI.NumberTheory.Transcendence.LoopD
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Machine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open PolyAction

/-- Bundle the data constant through the proof. -/
structure Layout extends Config where
  B : Type
  J : Type
  [finB : Fintype B]
  [finJ : Fintype J]
  [decB : DecidableEq B]
  [decJ : DecidableEq J]
  [nonemptyJ : Nonempty J]
  valid : toConfig.Valid B
  cardJ : (Fintype.card J : ℝ) ≤ exp ℓ

namespace Layout

attribute [instance] finB finJ decB decJ nonemptyJ

variable (e : Layout)

instance instNeZeroNatN : NeZero e.n := by
  have hn : 0 < (e.n : ℝ) := (Real.exp_pos _).trans_le e.valid.n_ge
  exact ⟨by exact_mod_cast hn.ne'⟩

instance instCoeConfig : Coe Layout Config := ⟨Layout.toConfig⟩

abbrev Z := ZMod e.n
abbrev SampleIdx := Sample e.B e
abbrev Memory := e.B ⊕ e.B
abbrev JointIdx := e.B ⊕ e.Memory
abbrev deg := e.D e.B
abbrev MonIdx := Mon e.JointIdx e.deg

/-- Range for one carry guess. -/
def carryRadius : ℤ := ⌈exp (5 * e.s : ℝ)⌉

abbrev Carry := ↥(Finset.Icc (-e.carryRadius) e.carryRadius)

abbrev Clock := Matrix e.B e.B e.Z

@[ext]
structure Slot where
  tag : e.SampleIdx
  u : e.B → e.Z
  S : e.Clock
  guess : Bool → e.B → e.Carry
deriving DecidableEq

abbrev Guess := Bool → e.B → e.Carry

def slotEquiv :
    e.Slot ≃ e.SampleIdx × (e.B → e.Z) × e.Clock × e.Guess where
  toFun s := (s.tag, s.u, s.S, s.guess)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

instance instFintypeSlot : Fintype e.Slot := Fintype.ofEquiv _ e.slotEquiv.symm

abbrev Sector := e.Slot × e.J
abbrev Full := e.Sector × e.MonIdx

/-- Parameters controlling our exact instructions. -/
structure Control (R : Type) where
  /-- coefficients for reads -/
  speed : Bool → e.B → e.Memory → R
  /-- writer matrix -/
  pen : Matrix e.B e.B R

/-- Input to the compilation. `move` is indexed by source vertex and path choice. -/
structure Machine (R : Type) where
  tagLabel : e.SampleIdx → e.B → e.Z
  handle : Bool → e.J → GL e.B e.Z
  r : e.B
  η : e.SampleIdx → e.B → R
  move : Bool → e.B → Matrix (e.J × e.MonIdx) (e.J × e.MonIdx) R
  ctl : e.Control R

/-- Elementary instruction. -/
inductive Inst
  | step (src : Bool) (a : e.B)
  | scan (phase : Bool) (a : e.B)
  | pulse (reverse : Bool)
  | write

variable {e} {R : Type}

@[simp]
def Inst.src : e.Inst → Bool
  | .step v _ => v
  | .scan .. => true
  | .pulse .. => false
  | .write => false

@[simp]
def Inst.dst : e.Inst → Bool
  | .step v _ => !v
  | .scan .. => true
  | .pulse .. => false
  | .write => false

variable (e)

variable {e}

def signed {X : Type*} [Neg X] (b : Bool) (x : X) : X :=
  if b then -x else x

namespace Machine

variable (m : e.Machine R)

def position (v : Bool) (i : e.Sector) : e.B → e.Z :=
  (m.handle v i.2).val *ᵥ i.1.u

def pulseFn (b : Bool) (i : e.Sector) : e.Sector :=
  let g := (m.handle false i.2)⁻¹.val
  let x := m.tagLabel i.1.tag
  ({ i.1 with
     u := i.1.u + signed b (g *ᵥ x)
     S := i.1.S + signed b g }, i.2)

def pulsePerm (b : Bool) : Equiv.Perm e.Sector where
  toFun := m.pulseFn b
  invFun := m.pulseFn (!b)
  left_inv i := by cases b <;> simp [pulseFn, signed]
  right_inv i := by cases b <;> simp [pulseFn, signed]

end Machine

/-- Place a matrix on each sector, rerouted along a permutation. -/
def routed {S V U : Type} [DecidableEq S] [Zero R]
    (p : Equiv.Perm S) (A : S → Matrix V U R) : Matrix (S × V) (S × U) R :=
  Matrix.of fun i j => if i.1 = p j.1 then A j.1 i.2 j.2 else 0

/-- Replicate a matrix on the right pair of coordinates. -/
def copied {S I V U : Type} [DecidableEq S] [Zero R]
    (A : Matrix (I × V) (I × U) R) : Matrix ((S × I) × V) ((S × I) × U) R :=
  Matrix.of fun i j => if i.1.1 = j.1.1 then A (i.1.2, i.2) (j.1.2, j.2) else 0

variable [CommRing R]

/-- Joint monomial matrix of a register shift. -/
def shiftMat (b : e.B → R) : Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg 1 (Sum.elim b 0)

/-- Joint monomial matrix of a memory translation linear in z plus constant. -/
def readMat (M : Matrix e.Memory e.B R) (b : e.Memory → R) :
    Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg (Matrix.fromBlocks 1 0 M 1) (Sum.elim 0 b)

/-- Joint monomial matrix adding to z a linear function of y. -/
def writeMat (P : Matrix e.B e.B R) : Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg (Matrix.fromBlocks 1 (Matrix.fromCols 0 P) 0 1) 0

namespace Machine

variable (m : e.Machine R)

/-- Coefficient matrix for a read. -/
def scanM (b : Bool) (a : e.B) : Matrix e.Memory e.B R :=
  Matrix.of fun i j => if j = m.r then m.ctl.speed b a i * e.n else 0

/-- Constant scalar for a read: lift minus n times guess. -/
def scanCarry (b : Bool) (a : e.B) (s : e.Sector) : R :=
  (m.position true s m.r).val - (e.n : R) * (s.1.guess b a).val

def scanMat (b : Bool) (a : e.B) (s : e.Sector) : Matrix e.MonIdx e.MonIdx R :=
  readMat (m.scanM b a) (m.scanCarry b a s • m.ctl.speed b a)

/-- Matrix implementing one instruction. -/
def op : e.Inst → Matrix e.Full e.Full R
  | .step v a => copied (m.move v a)
  | .scan b a => routed 1 (m.scanMat b a)
  | .pulse b => routed (m.pulsePerm b) fun s => shiftMat (signed b (m.η s.1.tag))
  | .write => routed 1 fun _ => writeMat m.ctl.pen

/-- Composite instruction. -/
def run (li : List e.Inst) : Matrix e.Full e.Full R :=
  (li.map m.op).prod

end Machine

/-! ### Instantiation and polynomial presentation -/

variable (e)

abbrev WorldData := World e.B e e.J
abbrev SampleData := Samples e.B e

variable {e}

/-- Load a machine with a specialization of arithmetic world and samples. -/
def load (w : e.WorldData) (z : e.SampleData) (σ : qbar →+* R)
    (u : w.Param → R) (v : z.Param → R) (ctl : e.Control R) : e.Machine R where
  tagLabel := z.label
  handle := w.handle
  r := w.r
  η := z.atPlace σ v
  move := w.atPlace σ u
  ctl := ctl

section

variable (w : e.WorldData) (z : e.SampleData)

inductive Param where
  | move (a : w.Param)
  | sample (a : z.Param)
  | speed (b : Bool) (a : e.B) (i : e.Memory)
  | pen (i j : e.B)

/-- The polynomial version is obtained by taking `σ = C`, `t = X`. -/
def family (σ : qbar →+* R) (t : Param w z → R) : e.Machine R :=
  load w z σ (fun a => t (.move a)) (fun a => t (.sample a))
    ⟨fun b a i => t (.speed b a i), Matrix.of fun i j => t (.pen i j)⟩

end

/-! ### Some basic API -/

@[simp] lemma signed_false {X : Type*} [Neg X] (x : X) : signed false x = x := rfl
@[simp] lemma signed_true {X : Type*} [Neg X] (x : X) : signed true x = -x := rfl

namespace Machine

section
omit [CommRing R]

variable (m : e.Machine R) (b : Bool) (i : e.Sector)

@[simp] lemma pulsePerm_tag : (m.pulsePerm b i).1.tag = i.1.tag := rfl
@[simp] lemma pulsePerm_guess : (m.pulsePerm b i).1.guess = i.1.guess := rfl
@[simp] lemma pulsePerm_j : (m.pulsePerm b i).2 = i.2 := rfl

end

variable (m : e.Machine R)

@[simp] lemma run_nil : m.run [] = 1 := rfl

end Machine

end Layout
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carries

Recipes use lifts of residue classes modulo the level `n`. If a
coordinate changes by a short amount, its least nonnegative lift
will usually change by that amount; below we make this quantitative
by an elementary summation along a permutation. We also use a faster
sawtooth to trade off frequency of exceptions for smaller amplitude.
This requires no extra arithmetic on the level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

section Saw
variable {n : ℕ}

/-- Short sawtooth (not necessarily a lift of `x`). -/
def saw (k : ℕ) (x : ZMod n) : ℤ := ((k*x).val : ℤ) / k

@[simp] lemma saw_one (x : ZMod n) : saw 1 x = x.val := by simp [saw]

end Saw

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

/-- Vector analogue of `MatSmall`. -/
def VecSmall {R : Type} [Norm R] (r : ℝ) (x : B → R) : Prop :=
  ∀ i, ‖x i‖ ≤ exp r

lemma glCast_apply [Fintype B] [DecidableEq B] (R : Type) [CommRing R]
    (g : GL B ℤ) (i j) :
    (glCast R g).val i j = (g.val i j : R) := rfl

namespace GLBound

variable [Fintype B] [DecidableEq B]

section
variable {R : Type} [CommRing R] [Norm R] {g : GL B R}

lemma mat (h : GLBound r g) : MatSmall r g.val := h.1

end

variable {K : Type} [NormedField K]

lemma complex {g : GL B ℤ} (h : GLBound r g) : GLBound r (glCast ℂ g) := by
  constructor
  · intro i j
    rw [glCast_apply, Complex.norm_intCast]
    exact h.1 i j
  · rw [← _root_.map_inv]
    intro i j
    rw [glCast_apply, Complex.norm_intCast]
    exact h.2 i j

end GLBound

namespace Layout

variable {n : ℕ}

def vals (x : B → ZMod n) : B → ℤ := fun i => (x i).val

variable [NeZero n]

@[simp] lemma reduce_vals (x : B → ZMod n) : reduce n (vals x) = x := by
  ext i; exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)

variable {e : Layout}

/-- A finite collection for expansion tags (frames, carries, guesses). -/
@[ext]
structure Tile (e : Layout) (r : ℝ) where
  frame : GL e.B ℤ
  carry : e.B → ℤ
  guess : e.Carry
  frame_bnd : GLBound r frame
  carry_bnd : VecSmall r carry

end Layout

section SawVec
variable {n : ℕ}

/-- Vector of saws at log frequency `r`. -/
def sawVec (r : ℝ) (x : B → ZMod n) (i : B) : ℤ :=
  saw ⌈exp r⌉₊ (x i)

end SawVec

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Graph
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hyperplane samples

A family of sample data for the mobile sensor. At each label we want to
allow the full range of de Rham inputs in a hyperplane kernel. The
hyperplane can itself be parametrized, but by common parameters across
all samples (useful in the p-adic application).

`graph` is the simpler case of a single hyperplane. The main result
`exists_good_graph` says good sample behavior follows from having enough
torsion labels transverse (in an archimedean sense) to this hyperplane.
The proof transports a grid by elementary linear algebra. All size
assumptions are explicit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix MatrixApprox
open MvPolynomial (C X eval₂Hom)
open Real (exp log)

variable {B : Type} [Fintype B]

variable {τ : Type} [Fintype τ]

abbrev Labels (B : Type) [Fintype B] (c : Config) :=
  Sample B c → B → ZMod c.n

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_LoopD_WorldProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# World rigidity: interpreting the label game

The `MobilePrinciple` (respectively `AmpPrinciple`) is violated if we can find
samples that are simultaneously good and collapsing.

* Choose the `graph` samples, allowing **all** de Rham inputs annihilated
  by the test functional. Good sample behavior now just needs many distinct
  readings from a short set of lift vectors; the graph lemma lets us
  coordinate these into a high-dimensional grid.
* A winning strategy collapses the samples via tiny shifts. After a Galois
  action and return to the reference marking the de Rham inputs are still
  in the same kernel (coefficients fixed). Thus to make the shift of
  labels by a multiple of the impulse, we just need to correct back into
  that kernel after the compensating change to the de Rham vectors. This
  is a high-precision correction because reading the impulse gives almost
  zero!
* Ordinary test: multiples of the transverse vector give the distinct readings.
* Amplification test: use multiples of the impulse itself. The small
  separation is adequate here, and now a winning strategy *always* exists
  by the control law. This is what forbids readings of the borderline size.

All dependencies on numerical scale inequalities are isolated in
`WorldScales`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp log)

/-- Minor bit budget covering functional coefficients. -/
def bits (s : ℕ) (B : ℝ) : ℝ := 2 ^ s * B

structure WorldBounds (s : ℕ) (p : Nat.Primes) (B : ℝ)
    (b : Type) [Fintype b] : Prop where
  valid : (cfg s p B).Valid b
  validAmp : (cfg s p B).ValidAmp (ampFrame s) (ampU s B)
  cap_margin : exp ((s:ℝ)^40) * (cfg s p B).goodPrec ≤ hcap s B
  log_alphabet : log (alphabet s) ≤ exp s
  log_level : log (level s p) ≤ exp s
  fixed_lift : (2:ℝ)^s * (alphabet s:ℝ)^100 ≤ level s p
  ell : 10 * bits s B + log (level s p) ≤ overhead s B
  ample : overhead s B ≤ precision s * B
  plane : (lastWidth s:ℝ) ≤ (cfg s p B).planeCount
  tiny : (primary s p:ℝ) * 2^s / level s p ≤ (cfg s p B).tiny
  step : (cfg s p B).stepPrec (hcap s B) + bits s B ≤ precision s * B
  grid : ((cfg s p B).D b : ℝ) ≤ (alphabet s:ℝ)^100
  ampLift : ((cfg s p B).D b : ℝ) * 2^s / level s p ≤ exp (-100 * ampFrame s)

def WorldScales : Prop :=
  ∀ᶠ s in Filter.atTop,
    ∀ (p : Nat.Primes), p.val ≤ s →
    ∀ B : ℝ, 1 ≤ B →
    ∀ (b : Type) [Fintype b] [Nonempty b], Fintype.card b ≤ s →
      WorldBounds s p B b

end OAI.NumberTheory.Transcendence.LoopD

end
end

noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp log)

variable {s : ℕ} {p : Nat.Primes} {B : ℝ} {b : Type}

section Multiples

/-- Ordinary integer numerator lift. -/
def multiple (t : ℕ) (v : b → ℤ) : b → ℤ :=
  fun i => t * v i

end Multiples

/-! ## Tiny shifts -/

/-! ## Applying the test data -/

/-! ## Grids -/

/-! ## Terminality and collapse -/

/-! ## World laws -/

end OAI.NumberTheory.Transcendence.LoopD
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra for mobile sensors

This file provides:
* blocks of matrices with pair indices; composition of matrices
  routed along a permutation on the first index
* the action of our instruction blocks on evaluation vectors
* functoriality of arithmetic programs under change of ring
* the gauge group and its action on programs
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction

variable {R K : Type}

lemma ite_hMul {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a a' : A) (b : B) :
    (if p then a else a') * b = if p then a * b else a' * b := by split <;> rfl

lemma hMul_ite {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a : A) (b b' : B) :
    a * (if p then b else b') = if p then a * b else a * b' := by split <;> rfl

section Blocks
variable {I J L S U V W : Type}

def blk (A : Matrix (I × V) (J × U) R) (i : I) (j : J) : Matrix V U R :=
  A.submatrix (Prod.mk i) (Prod.mk j)

lemma blk_apply (A : Matrix (I × V) (J × U) R) (i j v u) :
    blk A i j v u = A (i,v) (j,u) := rfl

lemma blk_ext {A B : Matrix (I × V) (J × U) R}
    (h : ∀ i j, blk A i j = blk B i j) : A = B := by
  ext ⟨i,v⟩ ⟨j,u⟩
  exact congrFun (congrFun (h i j) v) u

section
variable [Semiring R]

lemma blk_mul [Fintype J] [Fintype V]
    (A : Matrix (I × W) (J × V) R) (B : Matrix (J × V) (L × U) R) (i k) :
    blk (A * B) i k = ∑ j, blk A i j * blk B j k := by
  ext w u
  rw [blk_apply, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl

lemma blk_one [DecidableEq I] [DecidableEq U] (i j : I) :
    blk (1 : Matrix (I × U) (I × U) R) i j = if i = j then 1 else 0 := by
  ext
  by_cases h : i = j <;> simp [blk_apply, Matrix.one_apply, h]

lemma blk_routed [DecidableEq S] (p : Equiv.Perm S)
    (A : S → Matrix V U R) (i j) :
    blk (routed p A) i j = if i = p j then A j else 0 := by
  ext
  by_cases h : i = p j <;> simp [blk_apply, routed, h]

variable [DecidableEq S]

lemma routed_one [DecidableEq U] :
    routed (1 : Equiv.Perm S) (fun _ => (1 : Matrix U U R)) = 1 := by
  apply blk_ext; intro i j
  rw [blk_routed, blk_one]
  rfl

variable [Fintype S] [Fintype V]

lemma blk_mul_routed
    (A : Matrix (I × W) (S × V) R)
    (p : Equiv.Perm S) (B : S → Matrix V U R) (i j) :
    blk (A * routed p B) i j = blk A i (p j) * B j := by
  simp [blk_mul, blk_routed, hMul_ite]

lemma routed_mul_routed (p q : Equiv.Perm S)
    (A : S → Matrix W V R) (B : S → Matrix V U R) :
    routed p A * routed q B = routed (p*q) (fun i => A (q i) * B i) := by
  apply blk_ext; intro i j
  simp [blk_mul_routed, blk_routed, ite_hMul]; rfl

end
end Blocks

variable {e : Layout} [CommRing R]

/-! ## Change of rings -/

/-! ## Gauge group

Permutations of sectors with affine changes on the mobile register.
-/

/-- Sector routing with affine changes. -/
@[ext]
structure Gauge (e : Layout) (R : Type) [CommRing R] where
  perm : Equiv.Perm e.Sector
  aff : e.Sector → AGL e.B R

/-- Joint monomial matrix of a gauge block. -/
def reg : AGL e.B R →* Matrix e.MonIdx e.MonIdx R where
  toFun f := affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0)
  map_one' := by simp
  map_mul' f g := by
    simp [affMat_mul, AGL.act, fromBlocks_multiply, fromBlocks_mulVec, ← Sum.elim_add_add]

namespace Gauge

variable (g h : e.Gauge R)

instance instOne : One (e.Gauge R) := ⟨⟨1, fun _ => 1⟩⟩

instance instMul : Mul (e.Gauge R) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun s => g.aff (h.perm s) * h.aff s⟩⟩

instance instInv : Inv (e.Gauge R) :=
  ⟨fun g => ⟨g.perm⁻¹, fun s => (g.aff (g.perm⁻¹ s))⁻¹⟩⟩

@[simp] lemma perm_one : (1 : e.Gauge R).perm = 1 := rfl
@[simp] lemma aff_one (s) : (1 : e.Gauge R).aff s = 1 := rfl
@[simp] lemma perm_mul : (g * h).perm = g.perm * h.perm := rfl
@[simp] lemma aff_mul (s) : (g * h).aff s = g.aff (h.perm s) * h.aff s := rfl
@[simp] lemma perm_inv : g⁻¹.perm = g.perm⁻¹ := rfl
@[simp] lemma aff_inv (s) : g⁻¹.aff s = (g.aff (g.perm⁻¹ s))⁻¹ := rfl

instance instGroup : Group (e.Gauge R) where
  mul_assoc g h k := Gauge.ext (mul_assoc ..) (by funext s; simp [mul_assoc])
  one_mul g := Gauge.ext (by simp) (by funext s; simp)
  mul_one g := Gauge.ext (by simp) (by funext s; simp)
  inv_mul_cancel g := Gauge.ext (by simp) (by funext s; simp)

section Representation

variable {V : Type} [Fintype V] [DecidableEq V] (ρ : AGL e.B R →* Matrix V V R)

/-- Representation built from a representation of the affine block group. -/
def repr : e.Gauge R →* Matrix (e.Sector × V) (e.Sector × V) R where
  toFun g := routed g.perm (fun s => ρ (g.aff s))
  map_one' := by simp [routed_one]
  map_mul' g h := by simp [routed_mul_routed]

end Representation

/-- Matrix of the gauge in joint degrees. -/
def mat (g : e.Gauge R) : Matrix e.Full e.Full R := repr reg g

@[simp] lemma mat_one : (1 : e.Gauge R).mat = 1 := _root_.map_one _

end Gauge

abbrev FullMat (e : Layout) (R : Type) := Matrix e.Full e.Full R

section Twist

variable (g h : e.Gauge R) (A : e.FullMat R)

/-- Change gauge at the destination by `g`, source by `h`. -/
def twist : e.FullMat R := g.mat * A * h⁻¹.mat

@[simp] lemma twist_id : twist 1 1 A = A := by simp [twist]

end Twist

/-- Vertex gauges. -/
abbrev Dress (e : Layout) (R : Type) [CommRing R] := Bool → e.Gauge R

/-- An instruction list interpreted in a change of gauges. -/
def worn (g : e.Dress R) (ops : e.Inst → e.FullMat R) (a : e.Inst) : e.FullMat R :=
  twist (g a.dst) (g a.src) (ops a)

@[simp] lemma worn_id (ops : e.Inst → e.FullMat R) : worn 1 ops = ops :=
  funext fun _ => twist_id _

/-! ## Remarks

Exact reindexing along a match of handles, optionally with a change of
de Rham gauge. Used also as the first step of approximate comparisons.
-/

abbrev MoveMat (e : Layout) (R : Type) := Matrix (e.J × e.MonIdx) (e.J × e.MonIdx) R

def moveGauge (D : GL e.B R) : e.MoveMat R :=
  (1 : Matrix e.J e.J R) ⊗ₖ registerMat e D.val

/-- Change of the pen under remarking. -/
def Control.push (ctl : e.Control R) (D : GL e.B R) : e.Control R :=
  { ctl with pen := D.val * ctl.pen }

@[simp] lemma Control.push_one (ctl : e.Control R) : ctl.push 1 = ctl := by
  simp [push]

structure Alignment (m m' : e.Machine R) (p : Bool → Equiv.Perm e.J)
    (D : Bool → GL e.B R) (g g' h : GL e.B e.Z) : Prop where
  base i : m'.handle false (p false i) * h = g * m.handle false i
  probe i : m'.handle true (p true i) * h = g' * m.handle true i
  finite_obs (x) : (g'.val *ᵥ x) m'.r = x m.r
  obs (x) : ((D true).val *ᵥ x) m'.r = x m.r
  label s : m'.tagLabel s = g.val *ᵥ m.tagLabel s
  eta s : m'.η s = (D false).val *ᵥ m.η s
  ctl : m'.ctl = m.ctl.push (D false)
  step v a : moveGauge (D (!v)) * m.move v a =
    reindexed p v (m'.move v a) * moveGauge (D v)

namespace Alignment

variable (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R)
  (g h : GL e.B e.Z)

def rename (i : e.Slot) : e.Slot :=
  { i with u := h.val *ᵥ i.u
           S := h.val * i.S * g⁻¹.val }

lemma rename_cancel (i) : rename g⁻¹ h⁻¹ (rename g h i) = i := by
  simp [rename, ← Matrix.mul_assoc]

def slotPerm : Equiv.Perm e.Slot where
  toFun := rename g h
  invFun := rename g⁻¹ h⁻¹
  left_inv := rename_cancel g h
  right_inv i := by simpa using rename_cancel g⁻¹ h⁻¹ i

def change (v : Bool) : Equiv.Perm e.Sector :=
  (slotPerm g h).prodCongr (p v)

def dress : e.Dress R :=
  fun v => ⟨change p g h v, fun _ => AGL.linear (D v)⟩

@[simp] lemma change_fst (v s) : (change p g h v s).1 = slotPerm g h s.1 := rfl
@[simp] lemma change_snd (v s) : (change p g h v s).2 = p v s.2 := rfl

@[simp] lemma perm_dress (v) : (dress p D g h v).perm = change p g h v := rfl
@[simp] lemma aff_dress (v s) : (dress p D g h v).aff s = AGL.linear (D v) := rfl

end Alignment

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Clock
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox

variable {e : Layout}

/-- Data underlying a localization. -/
structure Net (w : e.WorldData) (R : ℝ) where
  F : Bool → e.J → GL e.B ℤ
  U : Bool → e.B → Matrix e.J e.J ℂ
  wide : (e.s : ℝ) ≤ R
  bounded : ∀ v i, GLBound R (F v i)
  valid : w.Valid
  active v a i j : U v a i j ≠ 0 →
    glCast e.Z (F (!v) i * (F v j)⁻¹) =
      w.handle (!v) i * (w.handle v j)⁻¹

variable {w : e.WorldData} {R : ℝ}

namespace Net
variable (f : Net w R)

/-- Map from handle coordinates to the flat frame. -/
def port (v : Bool) (j : e.J) : GL e.B e.Z :=
  (glCast e.Z (f.F v j))⁻¹ * w.handle v j

end Net

namespace ClockShift
variable (f : Net w R) (d : e.SampleIdx → e.B → ℤ)

/-- Clock in the finite flat frame. -/
def tick (k : GL e.B e.Z) (i : e.Slot) : e.B → e.Z :=
  k • (i.S *ᵥ reduce e.n (d i.tag))

/-- Integral vector used for the change, in Betti coordinates. -/
def jump (v : Bool) (s : e.Sector) : e.B → ℤ :=
  f.F v s.2 • sawVec (10 * R) (tick d (f.port v s.2) s.1)

def offset (v : Bool) (s : e.Sector) : e.B → ℂ :=
  -(w.P v • frac e.n (jump f d v s))

def slot (r : ℝ) (k : GL e.B e.Z) : Equiv.Perm e.Slot where
  toFun i :=
    { i with u := i.u + k⁻¹ • reduce e.n (sawVec (10 * r) (tick d k i)) }
  invFun i :=
    { i with u := i.u - k⁻¹ • reduce e.n (sawVec (10 * r) (tick d k i)) }
  left_inv i := by simp [tick]
  right_inv i := by simp [tick]

def perm (v : Bool) : Equiv.Perm e.Sector where
  toFun s := (slot d R (f.port v s.2) s.1, s.2)
  invFun s := ((slot d R (f.port v s.2)).symm s.1, s.2)
  left_inv s := by simp
  right_inv s := by simp

def dress : e.Dress ℂ :=
  fun v => ⟨perm f d v, fun s => AGL.shift (offset f d v s)⟩

@[simp] lemma perm_snd (v s) : (perm f d v s).2 = s.2 := rfl

@[simp] lemma perm_jump (v s) :
    jump f d v (perm f d v s) = jump f d v s := rfl

@[simp] lemma dress_perm (v) : (dress f d v).perm = perm f d v := rfl

@[simp] lemma dress_aff (v s) : (dress f d v).aff s = AGL.shift (offset f d v s) := rfl

end ClockShift

/-! ## Flat coordinates (for terminal play)

With localized moves and a given lift of each sample label, make a
different change of gauge using the net. Move blocks become scalar,
and the remaining blocks are described using frames, carries,
guesses, and the sum points.
-/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Costs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Instruction costs

* `Small a b`: small samples and controls (log entry bound `a`), and
  moves (bound `b`). Leads to bounds on the entire matrices
  (`Small.ops`, `OpBound.full`). We keep a charge factor for
  archimedean overhead, so this also works for height calculations.
* `Approx r p`: instructionwise near equality, with rank and precision.
  See `approx_move` and `approx`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}

/-! ## Size -/

structure Control.Small (ctl : e.Control K) (a : ℝ) : Prop where
  speed b i : VecSmall a (ctl.speed b i)
  pen : MatSmall a ctl.pen

namespace Machine

structure Small (m : e.Machine K) (a b : ℝ) : Prop where
  eta s : VecSmall a (m.η s)
  ctl : m.ctl.Small a
  move v i : MatSmall b (m.move v i)

end Machine

/-! ## Perturbations -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Ideal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ideal execution

In this file we execute the entire mobile recipe on the nose with
ideal path transportation. Read speeds are dialed by an inverse to
the system of transported readers. We work sector-by-sector with
correct guesses, using play of evaluation vectors. The result is
in the format needed to give demonstrations in the compiler, up
to endpoint projections for degree purposes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox
open Compiler (Plays)

variable {e : Layout}

/-- Idle channels in the Compiler's interpolation witness. -/
abbrev Idle (e : Layout) := (e.B → e.Z) × e.Clock × e.J

abbrev Aux (e : Layout) := e.Idle × e.Guess

def form (tag : e.SampleIdx) (q : e.Aux) : e.Sector :=
  (⟨tag, q.1.1, q.1.2.1, q.2⟩, q.1.2.2)

def idle (s : e.Sector) : e.Idle := (s.1.u, s.1.S, s.2)

def aux (s : e.Sector) : e.Aux := (idle s, s.1.guess)

@[simp] lemma form_tag (t : e.SampleIdx) (q) : (form t q).1.tag = t := rfl
@[simp] lemma aux_form (t : e.SampleIdx) (q) : aux (form t q) = q := rfl
@[simp] lemma form_aux (s : e.Sector) : form s.1.tag (aux s) = s := rfl

/-! ## Mixing and masking samples

We may use only a subset of samples as the output of an amplification step.
It is convenient to zero the columns outside that subset.
-/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout)

@[reducible] noncomputable def ec99905_771_1_1 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_771_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_771_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_12 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_771_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_771_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_4

@[reducible] noncomputable def ec99905_771_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec99905_771_1_11

@[reducible] noncomputable def ec99905_771_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) ec99905_771_1_3

@[reducible] noncomputable def ec99905_771_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec99905_771_1_8

@[reducible] noncomputable def ec99905_771_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) ec99905_771_1_7

@[reducible] noncomputable def ec99905_771_1_19 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_771_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_771_1_9

@[reducible] noncomputable def ec99905_771_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_771_1_10

@[reducible] noncomputable def ec99905_771_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_771_1_23 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_5 (ec99905_771_1_12 e)

@[reducible] noncomputable def ec99905_771_1_24 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_771_1_25 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_5 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_771_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_14

@[reducible] noncomputable def ec99905_771_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) ec99905_771_1_16

@[reducible] noncomputable def ec99905_771_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_771_1_21

@[reducible] noncomputable def ec99905_771_1_29 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_771_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec99905_771_1_15

@[reducible] noncomputable def ec99905_771_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_771_1_20

@[reducible] noncomputable def ec99905_771_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) ec99905_771_1_18

@[reducible] noncomputable def ec99905_771_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec99905_771_1_17

@[reducible] noncomputable def ec99905_771_1_41 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_23 e)

@[reducible] noncomputable def ec99905_771_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_5 (ec99905_771_1_19 e)

@[reducible] noncomputable def ec99905_771_1_45 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_25 e)

@[reducible] noncomputable def ec99905_771_1_50 :
    Real :=
  ec99905_771_1_5 ec99905_771_1_22

@[reducible] noncomputable def ec99905_771_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_26

@[reducible] noncomputable def ec99905_771_1_74 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 655360) (ec99905_771_1_41 e)

@[reducible] noncomputable def ec99905_771_1_75 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_771_1_41 e)

@[reducible] noncomputable def ec99905_771_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_771_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17177120410173440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17177120410173440) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17177120410173440))

@[reducible] noncomputable def ec99905_771_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7077892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7077892) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7077892))

@[reducible] noncomputable def ec99905_771_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))

@[reducible] noncomputable def ec99905_771_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4980740))

@[reducible] noncomputable def ec99905_771_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4718596))

@[reducible] noncomputable def ec99905_771_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148))

@[reducible] noncomputable def ec99905_771_1_105 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_771_1_129 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_29 (ec99905_771_1_41 e)

@[reducible] noncomputable def ec99905_771_1_133 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_771_1_19 e) ec99905_771_1_22

@[reducible] noncomputable def ec99905_771_1_137 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_771_1_141 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_5 (ec99905_771_1_133 e)

@[reducible] noncomputable def ec99905_771_1_143 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_129 e ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_147 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_105 (ec99905_771_1_25 e) ec99905_771_1_13

@[reducible] noncomputable def ec99905_771_1_148 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_129 e ec99905_771_1_50

@[reducible] noncomputable def ec99905_771_1_150 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_129 e (ec99905_771_1_44 e)

@[reducible] noncomputable def ec99905_771_1_152 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_771_1_147 e)

@[reducible] noncomputable def ec99905_771_1_153 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7077892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) ec99905_771_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7077892) ec99905_771_1_7 (ec99905_771_1_41 e) ec99905_771_1_87

@[reducible] noncomputable def ec99905_771_1_156 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17177120410173440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) ec99905_771_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17177120410173440) ec99905_771_1_3 (ec99905_771_1_41 e) ec99905_771_1_78

@[reducible] noncomputable def ec99905_771_1_162 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_147 e)

@[reducible] noncomputable def ec99905_771_1_164 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_771_1_148 e)

@[reducible] noncomputable def ec99905_771_1_167 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_152 e)

@[reducible] noncomputable def ec99905_771_1_171 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_29 (ec99905_771_1_141 e)

@[reducible] noncomputable def ec99905_771_1_179 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_171 e ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_181 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_171 e (ec99905_771_1_41 e)

@[reducible] noncomputable def ec99905_771_1_182 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_105 (ec99905_771_1_23 e) (ec99905_771_1_133 e)

@[reducible] noncomputable def ec99905_771_1_183 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_182 e)

@[reducible] noncomputable def ec99905_771_1_184 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_771_1_181 e)

@[reducible] noncomputable def ec99905_771_1_186 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_771_1_183 e)

@[reducible] noncomputable def ec99905_771_1_188 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) ec99905_771_1_4 (ec99905_771_1_150 e) ec99905_771_1_96

@[reducible] noncomputable def ec99905_771_1_189 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_771_1_9) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_771_1_9 (ec99905_771_1_162 e) ec99905_771_1_77

@[reducible] noncomputable def ec99905_771_1_190 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_771_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) ec99905_771_1_10 (ec99905_771_1_162 e) ec99905_771_1_104

@[reducible] noncomputable def ec99905_771_1_192 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_771_1_150 e) (ec99905_771_1_148 e)

@[reducible] noncomputable def ec99905_771_1_194 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_171 e (ec99905_771_1_143 e)

@[reducible] noncomputable def ec99905_771_1_196 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec99905_771_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) ec99905_771_1_11 (ec99905_771_1_182 e) ec99905_771_1_95

@[reducible] noncomputable def ec99905_771_1_197 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec99905_771_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) ec99905_771_1_8 (ec99905_771_1_183 e) ec99905_771_1_103

@[reducible] noncomputable def ec99905_771_1_198 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7077892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) ec99905_771_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7077892) ec99905_771_1_18 (ec99905_771_1_148 e) (ec99905_771_1_153 e)

@[reducible] noncomputable def ec99905_771_1_200 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_771_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_771_1_20 (ec99905_771_1_45 e) (ec99905_771_1_189 e)

@[reducible] noncomputable def ec99905_771_1_201 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17177120410173440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) ec99905_771_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17177120410173440) ec99905_771_1_16 (ec99905_771_1_167 e) (ec99905_771_1_156 e)

@[reducible] noncomputable def ec99905_771_1_205 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)

@[reducible] noncomputable def ec99905_771_1_212 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)

@[reducible] noncomputable def ec99905_771_1_215 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)

@[reducible] noncomputable def ec99905_771_1_225 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) ec99905_771_1_14 (ec99905_771_1_148 e) (ec99905_771_1_188 e)

@[reducible] noncomputable def ec99905_771_1_226 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_771_1_21) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) ec99905_771_1_21 (ec99905_771_1_147 e) (ec99905_771_1_190 e)

@[reducible] noncomputable def ec99905_771_1_231 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)

@[reducible] noncomputable def ec99905_771_1_235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec99905_771_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) ec99905_771_1_15 (ec99905_771_1_183 e) (ec99905_771_1_196 e)

@[reducible] noncomputable def ec99905_771_1_236 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec99905_771_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) ec99905_771_1_17 (ec99905_771_1_181 e) (ec99905_771_1_197 e)

@[reducible] noncomputable def ec99905_771_1_239 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)

@[reducible] noncomputable def ec99905_771_1_247 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)

@[reducible] noncomputable def ec99905_771_1_253 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) ec99905_771_1_26 (ec99905_771_1_181 e) (ec99905_771_1_225 e)

@[reducible] noncomputable def ec99905_771_1_258 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)

@[reducible] noncomputable def ec99905_1511_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_4 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_1511_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_8 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_1511_1_9 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.n (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_1511_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_14 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_1511_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_19 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_1511_1_8 e)

@[reducible] noncomputable def ec99905_1511_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_2

@[reducible] noncomputable def ec99905_1511_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))

@[reducible] noncomputable def ec99905_1511_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_1511_1_7

@[reducible] noncomputable def ec99905_1511_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_1

@[reducible] noncomputable def ec99905_1511_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_1511_1_0

@[reducible] noncomputable def ec99905_1511_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_1511_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_16

@[reducible] noncomputable def ec99905_1511_1_32 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_1511_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_1511_1_15

@[reducible] noncomputable def ec99905_1511_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1511_1_13

@[reducible] noncomputable def ec99905_1511_1_35 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_8 e)

@[reducible] noncomputable def ec99905_1511_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_1511_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_5

@[reducible] noncomputable def ec99905_1511_1_38 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e)

@[reducible] noncomputable def ec99905_1511_1_40 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_1511_1_41 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_4 e)

@[reducible] noncomputable def ec99905_1511_1_42 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_1511_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_19 e)

@[reducible] noncomputable def ec99905_1511_1_45 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_9 e)

@[reducible] noncomputable def ec99905_1511_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_31

@[reducible] noncomputable def ec99905_1511_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1511_1_34

@[reducible] noncomputable def ec99905_1511_1_50 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_1511_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_37

@[reducible] noncomputable def ec99905_1511_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_24

@[reducible] noncomputable def ec99905_1511_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_1511_1_27

@[reducible] noncomputable def ec99905_1511_1_55 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_1511_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_1511_1_29

@[reducible] noncomputable def ec99905_1511_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_28

@[reducible] noncomputable def ec99905_1511_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_64 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_42 e)

@[reducible] noncomputable def ec99905_1511_1_65 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_41 e)

@[reducible] noncomputable def ec99905_1511_1_68 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_32 e)

@[reducible] noncomputable def ec99905_1511_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_45 e)

@[reducible] noncomputable def ec99905_1511_1_72 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_38 e)

@[reducible] noncomputable def ec99905_1511_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_47

@[reducible] noncomputable def ec99905_1511_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_51

@[reducible] noncomputable def ec99905_1511_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_52

@[reducible] noncomputable def ec99905_1511_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_1511_1_54

@[reducible] noncomputable def ec99905_1511_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_57

@[reducible] noncomputable def ec99905_1511_1_98 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) (nat_lit 1) (ec99905_1511_1_35 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820648800))

@[reducible] noncomputable def ec99905_1511_1_100 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_70 e)

@[reducible] noncomputable def ec99905_1511_1_105 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_1511_1_65 e)

@[reducible] noncomputable def ec99905_1511_1_106 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_72 e)

@[reducible] noncomputable def ec99905_1511_1_107 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)

@[reducible] noncomputable def ec99905_1511_1_108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417851565442282056540487680))

@[reducible] noncomputable def ec99905_1511_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_107 e)

@[reducible] noncomputable def ec99905_1511_1_110 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec99905_1511_1_44 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_1511_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_80

@[reducible] noncomputable def ec99905_1511_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_93

@[reducible] noncomputable def ec99905_1511_1_116 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_1511_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_82

@[reducible] noncomputable def ec99905_1511_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_1511_1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_1511_1_125 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_1511_1_126 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec99905_1511_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_115

@[reducible] noncomputable def ec99905_1511_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_112

@[reducible] noncomputable def ec99905_1511_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_119

@[reducible] noncomputable def ec99905_1511_1_140 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_64 e) (ec99905_1511_1_35 e)

@[reducible] noncomputable def ec99905_1511_1_142 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_70 e)

@[reducible] noncomputable def ec99905_1511_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_138

@[reducible] noncomputable def ec99905_1511_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_130

@[reducible] noncomputable def ec99905_1511_1_146 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_72 e)

@[reducible] noncomputable def ec99905_1511_1_147 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_68 e)

@[reducible] noncomputable def ec99905_1511_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_132

@[reducible] noncomputable def ec99905_1511_1_156 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)

@[reducible] noncomputable def ec99905_1511_1_161 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_1511_1_156 e)

@[reducible] noncomputable def ec99905_1511_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_152

@[reducible] noncomputable def ec99905_1511_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_143

@[reducible] noncomputable def ec99905_1511_1_172 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_125 (ec99905_1511_1_41 e)

@[reducible] noncomputable def ec99905_1511_1_174 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_156 e)

@[reducible] noncomputable def ec99905_1511_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_166

@[reducible] noncomputable def ec99905_1511_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_167

@[reducible] noncomputable def ec99905_1511_1_180 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1511_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_1511_1_13 (ec99905_1511_1_8 e) (ec99905_1511_1_110 e)

@[reducible] noncomputable def ec99905_1511_1_181 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_161 e)

@[reducible] noncomputable def ec99905_1511_1_184 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_126 (ec99905_1511_1_9 e) (ec99905_1511_1_32 e)

@[reducible] noncomputable def ec99905_1511_1_186 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_146 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_189 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec99905_1511_1_1 ec99905_1511_1_40 (ec99905_1511_1_98 e)

@[reducible] noncomputable def ec99905_1511_1_190 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_142 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_178

@[reducible] noncomputable def ec99905_1511_1_193 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_1511_1_36))))

@[reducible] noncomputable def ec99905_1511_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_175

@[reducible] noncomputable def ec99905_1511_1_198 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_147 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_5 (ec99905_1511_1_35 e) ec99905_1511_1_108

@[reducible] noncomputable def ec99905_1511_1_202 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_172 e ec99905_1511_1_25

@[reducible] noncomputable def ec99905_1511_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_191

@[reducible] noncomputable def ec99905_1511_1_204 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_184 e)

@[reducible] noncomputable def ec99905_1511_1_210 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_172 e ec99905_1511_1_30

@[reducible] noncomputable def ec99905_1511_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_196

@[reducible] noncomputable def ec99905_1511_1_212 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_125 (ec99905_1511_1_45 e) (ec99905_1511_1_32 e)

@[reducible] noncomputable def ec99905_1511_1_213 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_147 e (ec99905_1511_1_70 e)

@[reducible] noncomputable def ec99905_1511_1_216 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_1511_1_193

@[reducible] noncomputable def ec99905_1511_1_217 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_1511_1_202 e)

@[reducible] noncomputable def ec99905_1511_1_220 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_1511_1_210 e)

@[reducible] noncomputable def ec99905_1511_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_1511_1_16 ec99905_1511_1_58 ec99905_1511_1_123

@[reducible] noncomputable def ec99905_1511_1_233 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_210 e)

@[reducible] noncomputable def ec99905_1511_1_234 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_213 e)

@[reducible] noncomputable def ec99905_1511_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_211

@[reducible] noncomputable def ec99905_1511_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_203

@[reducible] noncomputable def ec99905_1511_1_239 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_204 e)

@[reducible] noncomputable def ec99905_1511_1_240 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_212 e)

@[reducible] noncomputable def ec99905_1511_1_241 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_217 e)

@[reducible] noncomputable def ec99905_1511_1_243 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_220 e)

@[reducible] noncomputable def ec99905_1511_1_244 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_239 e)

@[reducible] noncomputable def ec99905_1511_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_236

@[reducible] noncomputable def ec99905_1511_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_237

@[reducible] noncomputable def ec99905_1511_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_247

@[reducible] noncomputable def ec99905_1511_1_259 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_212 e)

@[reducible] noncomputable def ec99905_1511_1_261 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec99905_1511_1_239 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_1511_1_262 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_204 e)

@[reducible] noncomputable def ec99905_1511_1_281 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1511_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_1511_1_34 (ec99905_1511_1_70 e) (ec99905_1511_1_180 e)

@[reducible] noncomputable def ec99905_1511_1_290 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_262 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_291 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_147 e (ec99905_1511_1_190 e)

@[reducible] noncomputable def ec99905_1511_1_292 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_259 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_293 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_126 (ec99905_1511_1_184 e) (ec99905_1511_1_32 e)

@[reducible] noncomputable def ec99905_1511_1_300 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_1511_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_1511_1_15 ec99905_1511_1_193 ec99905_1511_1_116

@[reducible] noncomputable def ec99905_1511_1_302 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_146 e (ec99905_1511_1_212 e)

@[reducible] noncomputable def ec99905_1511_1_308 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_147 e (ec99905_1511_1_239 e)

@[reducible] noncomputable def ec99905_1511_1_309 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_125 (ec99905_1511_1_204 e) (ec99905_1511_1_32 e)

@[reducible] noncomputable def ec99905_1511_1_310 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_293 e)

@[reducible] noncomputable def ec99905_1511_1_311 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_302 e)

@[reducible] noncomputable def ec99905_1511_1_312 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_1511_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_1511_1_0 (ec99905_1511_1_233 e) ec99905_1511_1_120

@[reducible] noncomputable def ec99905_1511_1_318 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_1511_1_308 e)

@[reducible] noncomputable def ec99905_1511_1_319 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_309 e)

@[reducible] noncomputable def ec99905_1511_1_320 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_308 e)

@[reducible] noncomputable def ec99905_1511_1_321 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)

@[reducible] noncomputable def ec99905_1511_1_331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300

@[reducible] noncomputable def ec99905_1511_1_337 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) (nat_lit 1) (ec99905_1511_1_311 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 112))

@[reducible] noncomputable def ec99905_1511_1_339 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_302 e)

@[reducible] noncomputable def ec99905_1511_1_345 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_310 e)

@[reducible] noncomputable def ec99905_1511_1_353 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_37 ec99905_1511_1_193 (ec99905_1511_1_199 e)

@[reducible] noncomputable def ec99905_1511_1_355 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_55 (ec99905_1511_1_293 e) (ec99905_1511_1_38 e)

@[reducible] noncomputable def ec99905_1511_1_364 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_146 e (ec99905_1511_1_292 e)

@[reducible] noncomputable def ec99905_1511_1_368 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_355 e)

@[reducible] noncomputable def ec99905_1511_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_1511_1_31 ec99905_1511_1_193 ec99905_1511_1_223

@[reducible] noncomputable def ec99905_1511_1_378 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_345 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_380 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec99905_1511_1_28 (ec99905_1511_1_243 e) (ec99905_1511_1_189 e)

@[reducible] noncomputable def ec99905_1511_1_383 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_345 e (ec99905_1511_1_72 e)

@[reducible] noncomputable def ec99905_1511_1_385 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_1511_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_1511_1_29 (ec99905_1511_1_65 e) (ec99905_1511_1_312 e)

@[reducible] noncomputable def ec99905_1511_1_389 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_368 e)

@[reducible] noncomputable def ec99905_1511_1_390 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_1511_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_1511_1_7 (ec99905_1511_1_240 e) (ec99905_1511_1_261 e)

@[reducible] noncomputable def ec99905_1511_1_396 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)

@[reducible] noncomputable def ec99905_1511_1_399 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_389 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_401 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_320 e) ec99905_1511_1_216

@[reducible] noncomputable def ec99905_1511_1_404 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_146 e (ec99905_1511_1_378 e)

@[reducible] noncomputable def ec99905_1511_1_418 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_55 (ec99905_1511_1_184 e) (ec99905_1511_1_355 e))

@[reducible] noncomputable def ec99905_1511_1_423 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_418 e)

@[reducible] noncomputable def ec99905_1511_1_425 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_262 e (ec99905_1511_1_368 e)

@[reducible] noncomputable def ec99905_1511_1_426 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_389 e (ec99905_1511_1_212 e)

@[reducible] noncomputable def ec99905_1511_1_430 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_259 e (ec99905_1511_1_378 e)

@[reducible] noncomputable def ec99905_1511_1_431 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_51) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_51 (ec99905_1511_1_234 e) (ec99905_1511_1_353 e)

@[reducible] noncomputable def ec99905_1511_1_434 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_425 e)

@[reducible] noncomputable def ec99905_1511_1_435 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_57) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec99905_1511_1_57 ec99905_1511_1_193 (ec99905_1511_1_380 e)

@[reducible] noncomputable def ec99905_1511_1_437 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_339 e (ec99905_1511_1_309 e)

@[reducible] noncomputable def ec99905_1511_1_438 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_259 e (ec99905_1511_1_383 e)

@[reducible] noncomputable def ec99905_1511_1_440 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_1511_1_47 (ec99905_1511_1_233 e) ec99905_1511_1_370

@[reducible] noncomputable def ec99905_1511_1_444 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_437 e)

@[reducible] noncomputable def ec99905_1511_1_453 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_1511_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_1511_1_27 (ec99905_1511_1_213 e) (ec99905_1511_1_390 e)

@[reducible] noncomputable def ec99905_1511_1_459 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_389 e (ec99905_1511_1_292 e)

@[reducible] noncomputable def ec99905_1511_1_460 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_262 e (ec99905_1511_1_399 e)

@[reducible] noncomputable def ec99905_1511_1_464 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)

@[reducible] noncomputable def ec99905_1511_1_467 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_146 e (ec99905_1511_1_430 e)

@[reducible] noncomputable def ec99905_1511_1_478 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_80 (ec99905_1511_1_107 e) (ec99905_1511_1_431 e)

@[reducible] noncomputable def ec99905_1511_1_482 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_1511_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_1511_1_54 (ec99905_1511_1_70 e) (ec99905_1511_1_453 e)

@[reducible] noncomputable def ec99905_1511_1_487 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)

@[reducible] noncomputable def ec99905_1511_1_488 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec99905_1511_1_93 (ec99905_1511_1_210 e) (ec99905_1511_1_435 e)

@[reducible] noncomputable def ec99905_1511_1_502 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_112) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_112 (ec99905_1511_1_100 e) (ec99905_1511_1_478 e)

@[reducible] noncomputable def ec99905_1511_1_504 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_2 (ec99905_1511_1_423 e) (ec99905_1511_1_337 e)

@[reducible] noncomputable def ec99905_1511_1_510 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_115) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec99905_1511_1_115 (ec99905_1511_1_174 e) (ec99905_1511_1_488 e)

@[reducible] noncomputable def ec99905_1511_1_513 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_132) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_132 (ec99905_1511_1_243 e) (ec99905_1511_1_502 e)

@[reducible] noncomputable def ec99905_1511_1_514 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_130) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec99905_1511_1_130 (ec99905_1511_1_64 e) (ec99905_1511_1_510 e)

@[reducible] noncomputable def ec99905_1511_1_523 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)

@[reducible] noncomputable def ec99905_1511_1_534 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_152) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_152 (ec99905_1511_1_210 e) (ec99905_1511_1_513 e)

@[reducible] noncomputable def ec99905_1511_1_535 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_24 (ec99905_1511_1_434 e) (ec99905_1511_1_504 e)

@[reducible] noncomputable def ec99905_1511_1_537 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_52 (ec99905_1511_1_8 e) (ec99905_1511_1_535 e)

@[reducible] noncomputable def ec99905_1511_1_544 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_166) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_166 (ec99905_1511_1_320 e) (ec99905_1511_1_534 e)

@[reducible] noncomputable def ec99905_1511_1_545 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_82 (ec99905_1511_1_240 e) (ec99905_1511_1_537 e)

@[reducible] noncomputable def ec99905_1511_1_551 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_119) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_119 (ec99905_1511_1_213 e) (ec99905_1511_1_545 e)

@[reducible] noncomputable def ec99905_1511_1_553 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_175) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_175 (ec99905_1511_1_244 e) (ec99905_1511_1_544 e)

@[reducible] noncomputable def ec99905_1511_1_554 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_138 (ec99905_1511_1_106 e) (ec99905_1511_1_551 e)

@[reducible] noncomputable def ec99905_1511_1_557 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_196) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_196 (ec99905_1511_1_233 e) (ec99905_1511_1_553 e)

@[reducible] noncomputable def ec99905_1511_1_559 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_143) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_143 (ec99905_1511_1_319 e) (ec99905_1511_1_554 e)

@[reducible] noncomputable def ec99905_1511_1_560 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_211) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_211 (ec99905_1511_1_65 e) (ec99905_1511_1_557 e)

@[reducible] noncomputable def ec99905_1511_1_563 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_236) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_236 (ec99905_1511_1_174 e) (ec99905_1511_1_560 e)

@[reducible] noncomputable def ec99905_1511_1_564 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_167) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_167 (ec99905_1511_1_308 e) (ec99905_1511_1_559 e)

@[reducible] noncomputable def ec99905_1511_1_565 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_178) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_178 (ec99905_1511_1_44 e) (ec99905_1511_1_564 e)

@[reducible] noncomputable def ec99905_1511_1_566 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_247) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_247 (ec99905_1511_1_64 e) (ec99905_1511_1_563 e)

@[reducible] noncomputable def ec99905_1511_1_571 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)

@[reducible] noncomputable def ec99905_1511_1_581 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_191) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_191 (ec99905_1511_1_181 e) (ec99905_1511_1_565 e)

@[reducible] noncomputable def ec99905_1511_1_589 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_203) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_203 (ec99905_1511_1_156 e) (ec99905_1511_1_581 e)

@[reducible] noncomputable def ec99905_1511_1_592 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_237) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_237 (ec99905_1511_1_444 e) (ec99905_1511_1_589 e)

@[reducible] noncomputable def ec99905_1511_1_594 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)

@[reducible] noncomputable def ec99905_1801_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_1801_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_7 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_1801_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_1

@[reducible] noncomputable def ec99905_1801_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_3

@[reducible] noncomputable def ec99905_1801_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_1801_1_11

@[reducible] noncomputable def ec99905_1801_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_12

@[reducible] noncomputable def ec99905_1801_1_17 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_1801_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_1801_1_0

@[reducible] noncomputable def ec99905_1801_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_1801_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_1801_1_6

@[reducible] noncomputable def ec99905_1801_1_22 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_4 (ec99905_1801_1_7 e)

@[reducible] noncomputable def ec99905_1801_1_25 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_1801_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_13

@[reducible] noncomputable def ec99905_1801_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_14

@[reducible] noncomputable def ec99905_1801_1_31 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec99905_1801_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_16

@[reducible] noncomputable def ec99905_1801_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_1801_1_21

@[reducible] noncomputable def ec99905_1801_1_38 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1801_1_22 e)

@[reducible] noncomputable def ec99905_1801_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1801_1_25

@[reducible] noncomputable def ec99905_1801_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_4 (ec99905_1801_1_17 e)

@[reducible] noncomputable def ec99905_1801_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_30

@[reducible] noncomputable def ec99905_1801_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_34

@[reducible] noncomputable def ec99905_1801_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_28

@[reducible] noncomputable def ec99905_1801_1_59 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_1801_1_38 e)

@[reducible] noncomputable def ec99905_1801_1_60 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1801_1_44 e)

@[reducible] noncomputable def ec99905_1801_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_56

@[reducible] noncomputable def ec99905_1801_1_64 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640))

@[reducible] noncomputable def ec99905_1801_1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_1801_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216))

@[reducible] noncomputable def ec99905_1801_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec99905_1801_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_57

@[reducible] noncomputable def ec99905_1801_1_70 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206512))

@[reducible] noncomputable def ec99905_1801_1_75 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42200))

@[reducible] noncomputable def ec99905_1801_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_69

@[reducible] noncomputable def ec99905_1801_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_63

@[reducible] noncomputable def ec99905_1801_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_83

@[reducible] noncomputable def ec99905_1801_1_114 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_1801_1_122 :
    Real :=
  Real.exp ec99905_1801_1_114

@[reducible] noncomputable def ec99905_1801_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_1801_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1801_1_122

@[reducible] noncomputable def ec99905_1801_1_136 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1801_1_22 e) ec99905_1801_1_20

@[reducible] noncomputable def ec99905_1801_1_143 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) ec99905_1801_1_1 (ec99905_1801_1_44 e) ec99905_1801_1_70

@[reducible] noncomputable def ec99905_1801_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_1801_1_3 ec99905_1801_1_43 ec99905_1801_1_64

@[reducible] noncomputable def ec99905_1801_1_146 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1801_1_136 e)

@[reducible] noncomputable def ec99905_1801_1_163 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_31 ec99905_1801_1_114 (ec99905_1801_1_44 e)

@[reducible] noncomputable def ec99905_1801_1_165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_1801_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec99905_1801_1_0 ec99905_1801_1_114 ec99905_1801_1_67

@[reducible] noncomputable def ec99905_1801_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_12 ec99905_1801_1_128 ec99905_1801_1_75

@[reducible] noncomputable def ec99905_1801_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_1801_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_1801_1_11 ec99905_1801_1_128 ec99905_1801_1_65

@[reducible] noncomputable def ec99905_1801_1_170 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_1801_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) ec99905_1801_1_6 (ec99905_1801_1_146 e) ec99905_1801_1_66

@[reducible] noncomputable def ec99905_1801_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165

@[reducible] noncomputable def ec99905_1801_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167

@[reducible] noncomputable def ec99905_1801_1_192 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_31 (ec99905_1801_1_163 e) (ec99905_1801_1_44 e)

@[reducible] noncomputable def ec99905_1801_1_197 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_1801_1_14 ec99905_1801_1_128 ec99905_1801_1_144

@[reducible] noncomputable def ec99905_1801_1_199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) ec99905_1801_1_13 (ec99905_1801_1_136 e) (ec99905_1801_1_143 e)

@[reducible] noncomputable def ec99905_1801_1_201 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_1801_1_21) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) ec99905_1801_1_21 (ec99905_1801_1_38 e) (ec99905_1801_1_170 e)

@[reducible] noncomputable def ec99905_1801_1_210 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)

@[reducible] noncomputable def ec99905_1801_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_16 ec99905_1801_1_133 ec99905_1801_1_166

@[reducible] noncomputable def ec99905_1801_1_221 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_1801_1_30 (ec99905_1801_1_146 e) ec99905_1801_1_197

@[reducible] noncomputable def ec99905_1801_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_34 ec99905_1801_1_114 ec99905_1801_1_212

@[reducible] noncomputable def ec99905_1801_1_227 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)

@[reducible] noncomputable def ec99905_1801_1_238 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) ec99905_1801_1_28 (ec99905_1801_1_192 e) (ec99905_1801_1_199 e)

@[reducible] noncomputable def ec99905_1801_1_241 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_56 (ec99905_1801_1_146 e) ec99905_1801_1_224

@[reducible] noncomputable def ec99905_1801_1_244 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_57) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) ec99905_1801_1_57 ec99905_1801_1_114 (ec99905_1801_1_238 e)

@[reducible] noncomputable def ec99905_1801_1_245 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_63 (ec99905_1801_1_38 e) (ec99905_1801_1_241 e)

@[reducible] noncomputable def ec99905_1801_1_248 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_83 (ec99905_1801_1_60 e) (ec99905_1801_1_245 e)

@[reducible] noncomputable def ec99905_1801_1_250 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_69) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) ec99905_1801_1_69 (ec99905_1801_1_163 e) (ec99905_1801_1_244 e)

@[reducible] noncomputable def ec99905_1801_1_255 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)

@[reducible] noncomputable def ec99905_1801_1_265 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)

@[reducible] noncomputable def ec99905_1892_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) (nat_lit 1)

@[reducible] noncomputable def ec99905_1892_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_1892_1_3 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_1892_1_6 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec99905_1892_1_7 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_1892_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1892_1_2

@[reducible] noncomputable def ec99905_1892_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_1

@[reducible] noncomputable def ec99905_1892_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_1892_1_11 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_3 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_1892_1_12 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_3 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_1892_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_1892_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1892_1_8

@[reducible] noncomputable def ec99905_1892_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_9

@[reducible] noncomputable def ec99905_1892_1_16 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.log (ec99905_1892_1_11 e)

@[reducible] noncomputable def ec99905_1892_1_18 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_11 e)

@[reducible] noncomputable def ec99905_1892_1_20 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_12 e)

@[reducible] noncomputable def ec99905_1892_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_15

@[reducible] noncomputable def ec99905_1892_1_24 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_18 e)

@[reducible] noncomputable def ec99905_1892_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_22

@[reducible] noncomputable def ec99905_1892_1_28 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_1892_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_27

@[reducible] noncomputable def ec99905_1892_1_30 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec99905_1892_1_18 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_1892_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_29

@[reducible] noncomputable def ec99905_1892_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_32

@[reducible] noncomputable def ec99905_1892_1_37 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_28 (ec99905_1892_1_12 e)

@[reducible] noncomputable def ec99905_1892_1_39 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_1892_1_41 :
    Real :=
  Real.exp ec99905_1892_1_39

@[reducible] noncomputable def ec99905_1892_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1892_1_41

@[reducible] noncomputable def ec99905_1892_1_51 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_37 e ec99905_1892_1_10

@[reducible] noncomputable def ec99905_1892_1_53 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_37 e ec99905_1892_1_7

@[reducible] noncomputable def ec99905_1892_1_55 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_1892_1_51 e)

@[reducible] noncomputable def ec99905_1892_1_58 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_51 e)

@[reducible] noncomputable def ec99905_1892_1_59 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_53 e)

@[reducible] noncomputable def ec99905_1892_1_64 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_55 e)

@[reducible] noncomputable def ec99905_1892_1_71 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) (nat_lit 1) (ec99905_1892_1_59 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290012))

@[reducible] noncomputable def ec99905_1892_1_76 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_28 (ec99905_1892_1_53 e) ec99905_1892_1_6

@[reducible] noncomputable def ec99905_1892_1_77 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_1 ec99905_1892_1_13 (ec99905_1892_1_71 e)

@[reducible] noncomputable def ec99905_1892_1_78 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_76 e)

@[reducible] noncomputable def ec99905_1892_1_79 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1892_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_1892_1_2 (ec99905_1892_1_64 e) (ec99905_1892_1_30 e)

@[reducible] noncomputable def ec99905_1892_1_94 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_9) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_9 (ec99905_1892_1_58 e) (ec99905_1892_1_77 e)

@[reducible] noncomputable def ec99905_1892_1_95 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1892_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_1892_1_8 (ec99905_1892_1_51 e) (ec99905_1892_1_79 e)

@[reducible] noncomputable def ec99905_1892_1_96 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)

@[reducible] noncomputable def ec99905_1892_1_102 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_15 (ec99905_1892_1_20 e) (ec99905_1892_1_94 e)

@[reducible] noncomputable def ec99905_1892_1_105 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_22 (ec99905_1892_1_24 e) (ec99905_1892_1_102 e)

@[reducible] noncomputable def ec99905_1892_1_107 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_27 ec99905_1892_1_48 (ec99905_1892_1_105 e)

@[reducible] noncomputable def ec99905_1892_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_29 ec99905_1892_1_39 (ec99905_1892_1_107 e)

@[reducible] noncomputable def ec99905_1892_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_32 (ec99905_1892_1_78 e) (ec99905_1892_1_109 e)

@[reducible] noncomputable def ec99905_1892_1_114 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)

@[reducible] noncomputable def ec99905_2041_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26210205700) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18889465931478601255774876) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_13 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_2041_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_17 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_2041_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_22 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_2041_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_25 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_2041_1_26

@[reducible] noncomputable def ec99905_2041_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18889465931478601255774876) ec99905_2041_1_12

@[reducible] noncomputable def ec99905_2041_1_49 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_2041_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_18

@[reducible] noncomputable def ec99905_2041_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99905_2041_1_24

@[reducible] noncomputable def ec99905_2041_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) ec99905_2041_1_21

@[reducible] noncomputable def ec99905_2041_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec99905_2041_1_35

@[reducible] noncomputable def ec99905_2041_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_32

@[reducible] noncomputable def ec99905_2041_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_2041_1_11

@[reducible] noncomputable def ec99905_2041_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_30

@[reducible] noncomputable def ec99905_2041_1_57 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_2041_1_18

@[reducible] noncomputable def ec99905_2041_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) ec99905_2041_1_15

@[reducible] noncomputable def ec99905_2041_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_16

@[reducible] noncomputable def ec99905_2041_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_39

@[reducible] noncomputable def ec99905_2041_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) ec99905_2041_1_8

@[reducible] noncomputable def ec99905_2041_1_62 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_2041_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)

@[reducible] noncomputable def ec99905_2041_1_64 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_2041_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_29

@[reducible] noncomputable def ec99905_2041_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_20

@[reducible] noncomputable def ec99905_2041_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26210205700) ec99905_2041_1_6

@[reducible] noncomputable def ec99905_2041_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_2041_1_7

@[reducible] noncomputable def ec99905_2041_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) ec99905_2041_1_28

@[reducible] noncomputable def ec99905_2041_1_70 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_2041_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) ec99905_2041_1_27

@[reducible] noncomputable def ec99905_2041_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) ec99905_2041_1_37

@[reducible] noncomputable def ec99905_2041_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_2041_1_38

@[reducible] noncomputable def ec99905_2041_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2041_1_33

@[reducible] noncomputable def ec99905_2041_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) ec99905_2041_1_10

@[reducible] noncomputable def ec99905_2041_1_77 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec99905_2041_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) ec99905_2041_1_19

@[reducible] noncomputable def ec99905_2041_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_4

@[reducible] noncomputable def ec99905_2041_1_84 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_17 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_2041_1_88 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_2041_1_93 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_17 (ec99905_2041_1_22 e)

@[reducible] noncomputable def ec99905_2041_1_98 :
    (e : OAI.NumberTheory.Transcendence.Mobile.Layout) → Fintype (ZMod (OAI.NumberTheory.Transcendence.Mobile.Config.n (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @ZMod.fintype (OAI.NumberTheory.Transcendence.Mobile.Config.n (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN e)

@[reducible] noncomputable def ec99905_2041_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) ec99905_2041_1_52

@[reducible] noncomputable def ec99905_2041_1_102 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_2041_1_50

@[reducible] noncomputable def ec99905_2041_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_2041_1_47

@[reducible] noncomputable def ec99905_2041_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_50

@[reducible] noncomputable def ec99905_2041_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_60

@[reducible] noncomputable def ec99905_2041_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_66

@[reducible] noncomputable def ec99905_2041_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_63 e)

@[reducible] noncomputable def ec99905_2041_1_112 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) ec99905_2041_1_59

@[reducible] noncomputable def ec99905_2041_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_2041_1_55

@[reducible] noncomputable def ec99905_2041_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2041_1_74

@[reducible] noncomputable def ec99905_2041_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) ec99905_2041_1_72

@[reducible] noncomputable def ec99905_2041_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_56

@[reducible] noncomputable def ec99905_2041_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_79

@[reducible] noncomputable def ec99905_2041_1_119 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) ec99905_2041_1_54

@[reducible] noncomputable def ec99905_2041_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_2041_1_68

@[reducible] noncomputable def ec99905_2041_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) ec99905_2041_1_78

@[reducible] noncomputable def ec99905_2041_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) ec99905_2041_1_75

@[reducible] noncomputable def ec99905_2041_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_59

@[reducible] noncomputable def ec99905_2041_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) ec99905_2041_1_61

@[reducible] noncomputable def ec99905_2041_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) ec99905_2041_1_71

@[reducible] noncomputable def ec99905_2041_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) ec99905_2041_1_69

@[reducible] noncomputable def ec99905_2041_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) ec99905_2041_1_58

@[reducible] noncomputable def ec99905_2041_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99905_2041_1_51

@[reducible] noncomputable def ec99905_2041_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_54

@[reducible] noncomputable def ec99905_2041_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_65

@[reducible] noncomputable def ec99905_2041_1_132 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_2041_1_138 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)

@[reducible] noncomputable def ec99905_2041_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_152 :
    Real :=
  ec99905_2041_1_17 ec99905_2041_1_49

@[reducible] noncomputable def ec99905_2041_1_154 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_17 (ec99905_2041_1_64 e)

@[reducible] noncomputable def ec99905_2041_1_155 :
    Real :=
  ec99905_2041_1_17 ec99905_2041_1_62

@[reducible] noncomputable def ec99905_2041_1_159 :
    Real :=
  ec99905_2041_1_17 ec99905_2041_1_77

@[reducible] noncomputable def ec99905_2041_1_165 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_84 e)

@[reducible] noncomputable def ec99905_2041_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) ec99905_2041_1_126

@[reducible] noncomputable def ec99905_2041_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_131

@[reducible] noncomputable def ec99905_2041_1_188 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106

@[reducible] noncomputable def ec99905_2041_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_2041_1_120

@[reducible] noncomputable def ec99905_2041_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_108

@[reducible] noncomputable def ec99905_2041_1_211 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_154 e)

@[reducible] noncomputable def ec99905_2041_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) ec99905_2041_1_101

@[reducible] noncomputable def ec99905_2041_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) ec99905_2041_1_127

@[reducible] noncomputable def ec99905_2041_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) ec99905_2041_1_116

@[reducible] noncomputable def ec99905_2041_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_107

@[reducible] noncomputable def ec99905_2041_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) ec99905_2041_1_123

@[reducible] noncomputable def ec99905_2041_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_124 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124

@[reducible] noncomputable def ec99905_2041_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) ec99905_2041_1_122

@[reducible] noncomputable def ec99905_2041_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130

@[reducible] noncomputable def ec99905_2041_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_117

@[reducible] noncomputable def ec99905_2041_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_118

@[reducible] noncomputable def ec99905_2041_1_248 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_138 e)

@[reducible] noncomputable def ec99905_2041_1_258 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_154 e)

@[reducible] noncomputable def ec99905_2041_1_262 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) (ec99905_2041_1_138 e)

@[reducible] noncomputable def ec99905_2041_1_263 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_2041_1_138 e)

@[reducible] noncomputable def ec99905_2041_1_271 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_2041_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_245

@[reducible] noncomputable def ec99905_2041_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700))

@[reducible] noncomputable def ec99905_2041_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56))

@[reducible] noncomputable def ec99905_2041_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec99905_2041_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064684))

@[reducible] noncomputable def ec99905_2041_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078088))

@[reducible] noncomputable def ec99905_2041_1_293 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462088))

@[reducible] noncomputable def ec99905_2041_1_294 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 151257188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 151257188) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 151257188))

@[reducible] noncomputable def ec99905_2041_1_297 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078188))

@[reducible] noncomputable def ec99905_2041_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_187

@[reducible] noncomputable def ec99905_2041_1_302 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148))

@[reducible] noncomputable def ec99905_2041_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26210205700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26210205700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26210205700) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26210205700))

@[reducible] noncomputable def ec99905_2041_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 188894659314786012559131160))

@[reducible] noncomputable def ec99905_2041_1_308 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28039050992038518462160))

@[reducible] noncomputable def ec99905_2041_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17000519338330722773639600))

@[reducible] noncomputable def ec99905_2041_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462188))

@[reducible] noncomputable def ec99905_2041_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2508))

@[reducible] noncomputable def ec99905_2041_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_210

@[reducible] noncomputable def ec99905_2041_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_2041_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22432))

@[reducible] noncomputable def ec99905_2041_1_321 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99905_2041_1_25 ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_2041_1_325 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18889465931478601255774876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18889465931478601255774876) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18889465931478601255774876) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18889465931478601255774876))

@[reducible] noncomputable def ec99905_2041_1_330 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_2041_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94447329657393006280161280))

@[reducible] noncomputable def ec99905_2041_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096))

@[reducible] noncomputable def ec99905_2041_1_351 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_248 e)

@[reducible] noncomputable def ec99905_2041_1_354 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_2041_1_355 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_2041_1_64 e)

@[reducible] noncomputable def ec99905_2041_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_278

@[reducible] noncomputable def ec99905_2041_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_300

@[reducible] noncomputable def ec99905_2041_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_314

@[reducible] noncomputable def ec99905_2041_1_399 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) (nat_lit 1) (ec99905_2041_1_138 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116056878683004400840999208))

@[reducible] noncomputable def ec99905_2041_1_427 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_362

@[reducible] noncomputable def ec99905_2041_1_433 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_132 (ec99905_2041_1_138 e)

@[reducible] noncomputable def ec99905_2041_1_436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_363

@[reducible] noncomputable def ec99905_2041_1_439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_389

@[reducible] noncomputable def ec99905_2041_1_456 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_132 (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)

@[reducible] noncomputable def ec99905_2041_1_461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_427

@[reducible] noncomputable def ec99905_2041_1_463 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_211 e ec99905_2041_1_155

@[reducible] noncomputable def ec99905_2041_1_464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_436

@[reducible] noncomputable def ec99905_2041_1_465 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_439

@[reducible] noncomputable def ec99905_2041_1_467 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_355 e ec99905_2041_1_77

@[reducible] noncomputable def ec99905_2041_1_469 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_2041_1_456 e)

@[reducible] noncomputable def ec99905_2041_1_471 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_355 e ec99905_2041_1_62

@[reducible] noncomputable def ec99905_2041_1_494 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_456 e)

@[reducible] noncomputable def ec99905_2041_1_495 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_354 (ec99905_2041_1_93 e)

@[reducible] noncomputable def ec99905_2041_1_499 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_464

@[reducible] noncomputable def ec99905_2041_1_506 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_469 e)

@[reducible] noncomputable def ec99905_2041_1_507 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec99905_2041_1_509 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_465

@[reducible] noncomputable def ec99905_2041_1_511 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_461

@[reducible] noncomputable def ec99905_2041_1_513 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec99905_2041_1_30 ec99905_2041_1_42 ec99905_2041_1_340

@[reducible] noncomputable def ec99905_2041_1_516 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_17 (ec99905_2041_1_467 e)

@[reducible] noncomputable def ec99905_2041_1_517 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_17 (ec99905_2041_1_471 e)

@[reducible] noncomputable def ec99905_2041_1_521 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_433 e ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_499

@[reducible] noncomputable def ec99905_2041_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_509

@[reducible] noncomputable def ec99905_2041_1_529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_511

@[reducible] noncomputable def ec99905_2041_1_530 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec99905_2041_1_77 (@Nat.instNeZeroSucc ec99905_2041_1_49))))

@[reducible] noncomputable def ec99905_2041_1_534 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_433 e (ec99905_2041_1_154 e)

@[reducible] noncomputable def ec99905_2041_1_537 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_2041_1_530

@[reducible] noncomputable def ec99905_2041_1_540 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_433 e ec99905_2041_1_159

@[reducible] noncomputable def ec99905_2041_1_541 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_2041_1_530

@[reducible] noncomputable def ec99905_2041_1_542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_525

@[reducible] noncomputable def ec99905_2041_1_543 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_529

@[reducible] noncomputable def ec99905_2041_1_545 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_354 (ec99905_2041_1_84 e) ec99905_2041_1_70

@[reducible] noncomputable def ec99905_2041_1_547 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_495 e ec99905_2041_1_62

@[reducible] noncomputable def ec99905_2041_1_548 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_433 e ec99905_2041_1_155

@[reducible] noncomputable def ec99905_2041_1_549 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_527

@[reducible] noncomputable def ec99905_2041_1_551 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26210205700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26210205700) ec99905_2041_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26210205700) ec99905_2041_1_6 (ec99905_2041_1_138 e) ec99905_2041_1_304

@[reducible] noncomputable def ec99905_2041_1_552 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_2041_1_545 e)

@[reducible] noncomputable def ec99905_2041_1_553 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_4 (ec99905_2041_1_138 e) ec99905_2041_1_311

@[reducible] noncomputable def ec99905_2041_1_555 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_2041_1_39 ec99905_2041_1_139 ec99905_2041_1_330

@[reducible] noncomputable def ec99905_2041_1_556 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_20 ec99905_2041_1_88 (ec99905_2041_1_399 e)

@[reducible] noncomputable def ec99905_2041_1_557 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290

@[reducible] noncomputable def ec99905_2041_1_558 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) ec99905_2041_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) ec99905_2041_1_19 ec99905_2041_1_139 ec99905_2041_1_320

@[reducible] noncomputable def ec99905_2041_1_559 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_29 (ec99905_2041_1_138 e) ec99905_2041_1_308

@[reducible] noncomputable def ec99905_2041_1_560 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e)

@[reducible] noncomputable def ec99905_2041_1_561 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_18) :=
  ec99905_2041_1_57 ec99905_2041_1_152 ec99905_2041_1_321

@[reducible] noncomputable def ec99905_2041_1_565 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_2041_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec99905_2041_1_7 ec99905_2041_1_155 ec99905_2041_1_284

@[reducible] noncomputable def ec99905_2041_1_569 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_534 e)

@[reducible] noncomputable def ec99905_2041_1_570 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_549

@[reducible] noncomputable def ec99905_2041_1_575 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_543

@[reducible] noncomputable def ec99905_2041_1_576 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)

@[reducible] noncomputable def ec99905_2041_1_577 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_534 e)

@[reducible] noncomputable def ec99905_2041_1_580 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_542

@[reducible] noncomputable def ec99905_2041_1_583 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_545 e)

@[reducible] noncomputable def ec99905_2041_1_589 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_552 e)

@[reducible] noncomputable def ec99905_2041_1_595 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_132 (ec99905_2041_1_517 e)

@[reducible] noncomputable def ec99905_2041_1_598 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_570

@[reducible] noncomputable def ec99905_2041_1_599 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_569 e)

@[reducible] noncomputable def ec99905_2041_1_600 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_132 (ec99905_2041_1_516 e)

@[reducible] noncomputable def ec99905_2041_1_602 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_575

@[reducible] noncomputable def ec99905_2041_1_603 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_580

@[reducible] noncomputable def ec99905_2041_1_613 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_602

@[reducible] noncomputable def ec99905_2041_1_616 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_603

@[reducible] noncomputable def ec99905_2041_1_619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_598

@[reducible] noncomputable def ec99905_2041_1_623 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_576 e) (ec99905_2041_1_63 e)

@[reducible] noncomputable def ec99905_2041_1_625 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec99905_2041_1_56 ec99905_2041_1_45 ec99905_2041_1_513

@[reducible] noncomputable def ec99905_2041_1_626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_616

@[reducible] noncomputable def ec99905_2041_1_634 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_619

@[reducible] noncomputable def ec99905_2041_1_635 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)

@[reducible] noncomputable def ec99905_2041_1_636 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_613

@[reducible] noncomputable def ec99905_2041_1_654 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_132 (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)

@[reducible] noncomputable def ec99905_2041_1_655 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_595 e ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_666 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_600 e ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_676 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_495 e (ec99905_2041_1_467 e)

@[reducible] noncomputable def ec99905_2041_1_684 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_495 e (ec99905_2041_1_471 e)

@[reducible] noncomputable def ec99905_2041_1_690 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_654 e)

@[reducible] noncomputable def ec99905_2041_1_691 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_600 e (ec99905_2041_1_138 e)

@[reducible] noncomputable def ec99905_2041_1_692 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_595 e (ec99905_2041_1_138 e)

@[reducible] noncomputable def ec99905_2041_1_697 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_676 e)

@[reducible] noncomputable def ec99905_2041_1_703 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_2041_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_2041_1_38 ec99905_2041_1_530 ec99905_2041_1_271

@[reducible] noncomputable def ec99905_2041_1_704 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) ec99905_2041_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) ec99905_2041_1_21 ec99905_2041_1_530 ec99905_2041_1_306

@[reducible] noncomputable def ec99905_2041_1_705 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_684 e)

@[reducible] noncomputable def ec99905_2041_1_707 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99905_2041_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec99905_2041_1_24 ec99905_2041_1_530 ec99905_2041_1_281

@[reducible] noncomputable def ec99905_2041_1_712 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_676 e)

@[reducible] noncomputable def ec99905_2041_1_715 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec99905_2041_1_676 e)

@[reducible] noncomputable def ec99905_2041_1_717 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_692 e)

@[reducible] noncomputable def ec99905_2041_1_719 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_690 e)

@[reducible] noncomputable def ec99905_2041_1_720 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2041_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99905_2041_1_33 ec99905_2041_1_530 ec99905_2041_1_286

@[reducible] noncomputable def ec99905_2041_1_730 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_2041_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) ec99905_2041_1_11 (ec99905_2041_1_545 e) ec99905_2041_1_302

@[reducible] noncomputable def ec99905_2041_1_738 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_102 (ec99905_2041_1_154 e) ec99905_2041_1_561

@[reducible] noncomputable def ec99905_2041_1_740 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_705 e)

@[reducible] noncomputable def ec99905_2041_1_745 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) ec99905_2041_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) ec99905_2041_1_78 (ec99905_2041_1_248 e) ec99905_2041_1_558

@[reducible] noncomputable def ec99905_2041_1_746 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) ec99905_2041_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) ec99905_2041_1_37 (ec99905_2041_1_569 e) ec99905_2041_1_313

@[reducible] noncomputable def ec99905_2041_1_747 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_2041_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_2041_1_26 (ec99905_2041_1_583 e) ec99905_2041_1_317

@[reducible] noncomputable def ec99905_2041_1_750 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 151257188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) ec99905_2041_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 151257188) ec99905_2041_1_8 (ec99905_2041_1_569 e) ec99905_2041_1_294

@[reducible] noncomputable def ec99905_2041_1_762 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_117) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec99905_2041_1_117 ec99905_2041_1_46 ec99905_2041_1_625

@[reducible] noncomputable def ec99905_2041_1_765 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703

@[reducible] noncomputable def ec99905_2041_1_775 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_560 e (ec99905_2041_1_540 e)

@[reducible] noncomputable def ec99905_2041_1_784 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_560 e (ec99905_2041_1_548 e)

@[reducible] noncomputable def ec99905_2041_1_788 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_595 e (ec99905_2041_1_521 e)

@[reducible] noncomputable def ec99905_2041_1_789 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_433 e (ec99905_2041_1_666 e)

@[reducible] noncomputable def ec99905_2041_1_791 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2041_1_74) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99905_2041_1_74 ec99905_2041_1_45 ec99905_2041_1_720

@[reducible] noncomputable def ec99905_2041_1_793 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99905_2041_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec99905_2041_1_51 ec99905_2041_1_46 ec99905_2041_1_707

@[reducible] noncomputable def ec99905_2041_1_794 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_188 (ec99905_2041_1_738 e)

@[reducible] noncomputable def ec99905_2041_1_810 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) ec99905_2041_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) ec99905_2041_1_27 (ec99905_2041_1_690 e) ec99905_2041_1_297

@[reducible] noncomputable def ec99905_2041_1_811 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) ec99905_2041_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) ec99905_2041_1_28 (ec99905_2041_1_692 e) ec99905_2041_1_312

@[reducible] noncomputable def ec99905_2041_1_816 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_2041_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec99905_2041_1_68 (ec99905_2041_1_517 e) ec99905_2041_1_565

@[reducible] noncomputable def ec99905_2041_1_820 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_79 ec99905_2041_1_530 (ec99905_2041_1_553 e)

@[reducible] noncomputable def ec99905_2041_1_824 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_2041_1_60 ec99905_2041_1_530 ec99905_2041_1_555

@[reducible] noncomputable def ec99905_2041_1_825 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_65 ec99905_2041_1_530 (ec99905_2041_1_559 e)

@[reducible] noncomputable def ec99905_2041_1_831 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293

@[reducible] noncomputable def ec99905_2041_1_835 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_119 (ec99905_2041_1_548 e) (ec99905_2041_1_557 e)

@[reducible] noncomputable def ec99905_2041_1_836 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762

@[reducible] noncomputable def ec99905_2041_1_849 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_119 (ec99905_2041_1_576 e) (ec99905_2041_1_557 e)

@[reducible] noncomputable def ec99905_2041_1_851 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_2041_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_2041_1_47 (ec99905_2041_1_165 e) (ec99905_2041_1_747 e)

@[reducible] noncomputable def ec99905_2041_1_857 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793

@[reducible] noncomputable def ec99905_2041_1_859 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791

@[reducible] noncomputable def ec99905_2041_1_873 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) ec99905_2041_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) ec99905_2041_1_72 (ec99905_2041_1_258 e) (ec99905_2041_1_746 e)

@[reducible] noncomputable def ec99905_2041_1_881 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Idle e) (@instFintypeProd (OAI.NumberTheory.Transcendence.Mobile.Layout.B e → OAI.NumberTheory.Transcendence.Mobile.Layout.Z e) (Prod (OAI.NumberTheory.Transcendence.Mobile.Layout.Clock e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e)) (@Pi.instFintype (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (fun (a : OAI.NumberTheory.Transcendence.Mobile.Layout.B e) ↦ OAI.NumberTheory.Transcendence.Mobile.Layout.Z e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) fun (a : OAI.NumberTheory.Transcendence.Mobile.Layout.B e) ↦ ec99905_2041_1_98 e) (@instFintypeProd (OAI.NumberTheory.Transcendence.Mobile.Layout.Clock e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (@Matrix.instFintypeOfDecidableEq (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.Z e) (ec99905_2041_1_98 e)) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e)))

@[reducible] noncomputable def ec99905_2041_1_891 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_712 e) ec99905_2041_1_541

@[reducible] noncomputable def ec99905_2041_1_896 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_230 (ec99905_2041_1_835 e)

@[reducible] noncomputable def ec99905_2041_1_898 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_17 (ec99905_2041_1_881 e)

@[reducible] noncomputable def ec99905_2041_1_900 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.log (ec99905_2041_1_898 e)

@[reducible] noncomputable def ec99905_2041_1_905 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

@[reducible] noncomputable def ec99905_2041_1_906 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_230 (ec99905_2041_1_849 e)

@[reducible] noncomputable def ec99905_2041_1_907 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_898 e)

@[reducible] noncomputable def ec99905_2041_1_910 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_112 (ec99905_2041_1_63 e) (ec99905_2041_1_831 e)

@[reducible] noncomputable def ec99905_2041_1_916 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_66) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_66 (ec99905_2041_1_676 e) (ec99905_2041_1_556 e)

@[reducible] noncomputable def ec99905_2041_1_917 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_907 e)

@[reducible] noncomputable def ec99905_2041_1_919 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_2041_1_120) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec99905_2041_1_120 (ec99905_2041_1_154 e) (ec99905_2041_1_816 e)

@[reducible] noncomputable def ec99905_2041_1_921 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) (ec99905_2041_1_917 e)

@[reducible] noncomputable def ec99905_2041_1_922 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_25 (ec99905_2041_1_907 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_2041_1_923 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) ec99905_2041_1_122) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) ec99905_2041_1_122 ec99905_2041_1_530 (ec99905_2041_1_745 e)

@[reducible] noncomputable def ec99905_2041_1_925 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_2041_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) ec99905_2041_1_55 (ec99905_2041_1_583 e) (ec99905_2041_1_730 e)

@[reducible] noncomputable def ec99905_2041_1_926 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 151257188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) ec99905_2041_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 151257188) ec99905_2041_1_61 (ec99905_2041_1_534 e) (ec99905_2041_1_750 e)

@[reducible] noncomputable def ec99905_2041_1_930 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_226 (ec99905_2041_1_910 e)

@[reducible] noncomputable def ec99905_2041_1_942 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) ec99905_2041_1_116) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) ec99905_2041_1_116 (ec99905_2041_1_248 e) (ec99905_2041_1_873 e)

@[reducible] noncomputable def ec99905_2041_1_948 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)

@[reducible] noncomputable def ec99905_2041_1_949 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_118) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_118 (ec99905_2041_1_494 e) (ec99905_2041_1_820 e)

@[reducible] noncomputable def ec99905_2041_1_961 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)

@[reducible] noncomputable def ec99905_2041_1_962 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)

@[reducible] noncomputable def ec99905_2041_1_967 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) ec99905_2041_1_69) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) ec99905_2041_1_69 (ec99905_2041_1_534 e) (ec99905_2041_1_811 e)

@[reducible] noncomputable def ec99905_2041_1_971 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)

@[reducible] noncomputable def ec99905_2041_1_980 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) ec99905_2041_1_71) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) ec99905_2041_1_71 (ec99905_2041_1_576 e) (ec99905_2041_1_810 e)

@[reducible] noncomputable def ec99905_2041_1_981 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18889465931478601255774876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18889465931478601255774876) ec99905_2041_1_12) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18889465931478601255774876) ec99905_2041_1_12 (ec99905_2041_1_917 e) ec99905_2041_1_325

@[reducible] noncomputable def ec99905_2041_1_996 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_107) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_2041_1_107 (ec99905_2041_1_583 e) ec99905_2041_1_824

@[reducible] noncomputable def ec99905_2041_1_1009 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)

@[reducible] noncomputable def ec99905_2041_1_1026 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e)

@[reducible] noncomputable def ec99905_2041_1_1029 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_917 e) ec99905_2041_1_537

@[reducible] noncomputable def ec99905_2041_1_1034 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_57 (ec99905_2041_1_506 e) (ec99905_2041_1_922 e)

@[reducible] noncomputable def ec99905_2041_1_1038 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_112 (ec99905_2041_1_692 e) (ec99905_2041_1_831 e)

@[reducible] noncomputable def ec99905_2041_1_1043 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

@[reducible] noncomputable def ec99905_2041_1_1046 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) ec99905_2041_1_126) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) ec99905_2041_1_126 (ec99905_2041_1_63 e) (ec99905_2041_1_980 e)

@[reducible] noncomputable def ec99905_2041_1_1054 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_131) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_131 (ec99905_2041_1_712 e) (ec99905_2041_1_825 e)

@[reducible] noncomputable def ec99905_2041_1_1069 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_226 (ec99905_2041_1_1038 e)

@[reducible] noncomputable def ec99905_2041_1_1077 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_2041_1_676 e) (ec99905_2041_1_900 e)

@[reducible] noncomputable def ec99905_2041_1_1079 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_1077 e)

@[reducible] noncomputable def ec99905_2041_1_1082 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_2041_1_1077 e)

@[reducible] noncomputable def ec99905_2041_1_1083 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)

@[reducible] noncomputable def ec99905_2041_1_1091 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) (ec99905_2041_1_1079 e)

@[reducible] noncomputable def ec99905_2041_1_1093 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec99905_2041_1_1077 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec99905_2041_1_1096 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_1079 e) ec99905_2041_1_42

@[reducible] noncomputable def ec99905_2041_1_1097 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) ec99905_2041_1_127) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) ec99905_2041_1_127 (ec99905_2041_1_548 e) (ec99905_2041_1_967 e)

@[reducible] noncomputable def ec99905_2041_1_1100 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_245) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_245 (ec99905_2041_1_589 e) (ec99905_2041_1_949 e)

@[reducible] noncomputable def ec99905_2041_1_1103 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_102 (ec99905_2041_1_456 e) (ec99905_2041_1_1034 e)

@[reducible] noncomputable def ec99905_2041_1_1113 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)

@[reducible] noncomputable def ec99905_2041_1_1124 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_188 (ec99905_2041_1_1103 e)

@[reducible] noncomputable def ec99905_2041_1_1129 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_132 ec99905_2041_1_507 (ec99905_2041_1_1077 e)

@[reducible] noncomputable def ec99905_2041_1_1133 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_1129 e)

@[reducible] noncomputable def ec99905_2041_1_1135 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_1133 e)

@[reducible] noncomputable def ec99905_2041_1_1141 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_108 (ec99905_2041_1_907 e) (ec99905_2041_1_916 e)

@[reducible] noncomputable def ec99905_2041_1_1144 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_187) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_187 (ec99905_2041_1_691 e) (ec99905_2041_1_1054 e)

@[reducible] noncomputable def ec99905_2041_1_1150 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) ec99905_2041_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) ec99905_2041_1_15 (ec99905_2041_1_1133 e) ec99905_2041_1_292

@[reducible] noncomputable def ec99905_2041_1_1151 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) ec99905_2041_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) ec99905_2041_1_10 (ec99905_2041_1_1133 e) ec99905_2041_1_336

@[reducible] noncomputable def ec99905_2041_1_1152 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) ec99905_2041_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) ec99905_2041_1_52 (ec99905_2041_1_1079 e) ec99905_2041_1_704

@[reducible] noncomputable def ec99905_2041_1_1153 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_278) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_278 (ec99905_2041_1_545 e) (ec99905_2041_1_1100 e)

@[reducible] noncomputable def ec99905_2041_1_1170 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_300) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_300 (ec99905_2041_1_534 e) (ec99905_2041_1_1144 e)

@[reducible] noncomputable def ec99905_2041_1_1179 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_210) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_210 (ec99905_2041_1_712 e) (ec99905_2041_1_1141 e)

@[reducible] noncomputable def ec99905_2041_1_1180 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) ec99905_2041_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) ec99905_2041_1_58 (ec99905_2041_1_690 e) (ec99905_2041_1_1150 e)

@[reducible] noncomputable def ec99905_2041_1_1181 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

@[reducible] noncomputable def ec99905_2041_1_1194 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_363 (ec99905_2041_1_548 e) (ec99905_2041_1_1170 e)

@[reducible] noncomputable def ec99905_2041_1_1199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) ec99905_2041_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) ec99905_2041_1_101 (ec99905_2041_1_917 e) (ec99905_2041_1_1152 e)

@[reducible] noncomputable def ec99905_2041_1_1206 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_314) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_314 (ec99905_2041_1_691 e) (ec99905_2041_1_1179 e)

@[reducible] noncomputable def ec99905_2041_1_1212 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)

@[reducible] noncomputable def ec99905_2041_1_1219 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec99905_2041_1_35) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec99905_2041_1_35 (ec99905_2041_1_1129 e) (ec99905_2041_1_1093 e)

@[reducible] noncomputable def ec99905_2041_1_1228 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)

@[reducible] noncomputable def ec99905_2041_1_1231 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_436) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_436 (ec99905_2041_1_540 e) (ec99905_2041_1_1194 e)

@[reducible] noncomputable def ec99905_2041_1_1235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) ec99905_2041_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) ec99905_2041_1_75 (ec99905_2041_1_1079 e) (ec99905_2041_1_1151 e)

@[reducible] noncomputable def ec99905_2041_1_1239 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) ec99905_2041_1_123) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) ec99905_2041_1_123 ec99905_2041_1_42 (ec99905_2041_1_1235 e)

@[reducible] noncomputable def ec99905_2041_1_1242 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_389 (ec99905_2041_1_654 e) (ec99905_2041_1_1206 e)

@[reducible] noncomputable def ec99905_2041_1_1247 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)

@[reducible] noncomputable def ec99905_2041_1_1257 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_362) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_362 (ec99905_2041_1_1133 e) (ec99905_2041_1_1153 e)

@[reducible] noncomputable def ec99905_2041_1_1258 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_464) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_464 (ec99905_2041_1_589 e) (ec99905_2041_1_1231 e)

@[reducible] noncomputable def ec99905_2041_1_1263 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_439) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_439 (ec99905_2041_1_534 e) (ec99905_2041_1_1242 e)

@[reducible] noncomputable def ec99905_2041_1_1266 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_499) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_499 (ec99905_2041_1_545 e) (ec99905_2041_1_1258 e)

@[reducible] noncomputable def ec99905_2041_1_1276 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_525) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_525 (ec99905_2041_1_705 e) (ec99905_2041_1_1266 e)

@[reducible] noncomputable def ec99905_2041_1_1279 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_427) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_427 (ec99905_2041_1_1079 e) (ec99905_2041_1_1257 e)

@[reducible] noncomputable def ec99905_2041_1_1287 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_542) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_542 (ec99905_2041_1_692 e) (ec99905_2041_1_1276 e)

@[reducible] noncomputable def ec99905_2041_1_1289 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_465) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_465 (ec99905_2041_1_1129 e) (ec99905_2041_1_1263 e)

@[reducible] noncomputable def ec99905_2041_1_1294 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_461) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_461 (ec99905_2041_1_917 e) (ec99905_2041_1_1279 e)

@[reducible] noncomputable def ec99905_2041_1_1295 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_509) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_509 (ec99905_2041_1_548 e) (ec99905_2041_1_1289 e)

@[reducible] noncomputable def ec99905_2041_1_1297 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_580) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_580 (ec99905_2041_1_690 e) (ec99905_2041_1_1287 e)

@[reducible] noncomputable def ec99905_2041_1_1301 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_527) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_527 (ec99905_2041_1_540 e) (ec99905_2041_1_1295 e)

@[reducible] noncomputable def ec99905_2041_1_1302 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_511) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_511 (ec99905_2041_1_690 e) (ec99905_2041_1_1294 e)

@[reducible] noncomputable def ec99905_2041_1_1303 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_603) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_603 (ec99905_2041_1_576 e) (ec99905_2041_1_1297 e)

@[reducible] noncomputable def ec99905_2041_1_1306 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_529) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_529 (ec99905_2041_1_576 e) (ec99905_2041_1_1302 e)

@[reducible] noncomputable def ec99905_2041_1_1307 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_549) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_549 (ec99905_2041_1_589 e) (ec99905_2041_1_1301 e)

@[reducible] noncomputable def ec99905_2041_1_1308 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_616) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_616 (ec99905_2041_1_63 e) (ec99905_2041_1_1303 e)

@[reducible] noncomputable def ec99905_2041_1_1310 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_543) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_543 ec99905_2041_1_42 (ec99905_2041_1_1306 e)

@[reducible] noncomputable def ec99905_2041_1_1312 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)

@[reducible] noncomputable def ec99905_2041_1_1329 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_570) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_570 (ec99905_2041_1_545 e) (ec99905_2041_1_1307 e)

@[reducible] noncomputable def ec99905_2041_1_1331 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_575) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_575 (ec99905_2041_1_63 e) (ec99905_2041_1_1310 e)

@[reducible] noncomputable def ec99905_2041_1_1334 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_602) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_602 ec99905_2041_1_45 (ec99905_2041_1_1331 e)

@[reducible] noncomputable def ec99905_2041_1_1335 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_598) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_598 (ec99905_2041_1_692 e) (ec99905_2041_1_1329 e)

@[reducible] noncomputable def ec99905_2041_1_1337 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_613) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_613 ec99905_2041_1_46 (ec99905_2041_1_1334 e)

@[reducible] noncomputable def ec99905_2041_1_1342 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)

@[reducible] noncomputable def ec99905_2041_1_1359 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_619) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_619 (ec99905_2041_1_1077 e) (ec99905_2041_1_1335 e)

@[reducible] noncomputable def ec99905_2041_1_1363 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)

@[reducible] noncomputable def ec99905_2545_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_4 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_2545_1_5 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_2545_1_6 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_2545_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2545_1_2

@[reducible] noncomputable def ec99905_2545_1_17 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_2545_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_7

@[reducible] noncomputable def ec99905_2545_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec99905_2545_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_2545_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec99905_2545_1_3

@[reducible] noncomputable def ec99905_2545_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_2545_1_0

@[reducible] noncomputable def ec99905_2545_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_2545_1_25 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_6 (ec99905_2545_1_4 e)

@[reducible] noncomputable def ec99905_2545_1_26 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_2545_1_29 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_6 (ec99905_2545_1_5 e)

@[reducible] noncomputable def ec99905_2545_1_31 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_2545_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2545_1_16

@[reducible] noncomputable def ec99905_2545_1_35 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_2545_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_2545_1_22

@[reducible] noncomputable def ec99905_2545_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_18

@[reducible] noncomputable def ec99905_2545_1_38 :
    Real :=
  ec99905_2545_1_6 ec99905_2545_1_19

@[reducible] noncomputable def ec99905_2545_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_29 e)

@[reducible] noncomputable def ec99905_2545_1_45 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_25 e)

@[reducible] noncomputable def ec99905_2545_1_46 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_6 (ec99905_2545_1_17 e)

@[reducible] noncomputable def ec99905_2545_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_37

@[reducible] noncomputable def ec99905_2545_1_55 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_46 e)

@[reducible] noncomputable def ec99905_2545_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_50

@[reducible] noncomputable def ec99905_2545_1_61 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec99905_2545_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_2545_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec99905_2545_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_2545_1_66 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_31 (ec99905_2545_1_29 e)

@[reducible] noncomputable def ec99905_2545_1_69 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) (nat_lit 1) (ec99905_2545_1_46 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804))

@[reducible] noncomputable def ec99905_2545_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_59

@[reducible] noncomputable def ec99905_2545_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_70

@[reducible] noncomputable def ec99905_2545_1_74 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_35 ec99905_2545_1_19 (ec99905_2545_1_17 e)

@[reducible] noncomputable def ec99905_2545_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_72

@[reducible] noncomputable def ec99905_2545_1_76 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2545_1_25 e)

@[reducible] noncomputable def ec99905_2545_1_77 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_66 e ec99905_2545_1_26

@[reducible] noncomputable def ec99905_2545_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_75

@[reducible] noncomputable def ec99905_2545_1_80 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_2545_1_82 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_6 (ec99905_2545_1_74 e)

@[reducible] noncomputable def ec99905_2545_1_83 :
    Real :=
  Real.exp ec99905_2545_1_80

@[reducible] noncomputable def ec99905_2545_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_2545_1_20))))

@[reducible] noncomputable def ec99905_2545_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_78

@[reducible] noncomputable def ec99905_2545_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2545_1_83

@[reducible] noncomputable def ec99905_2545_1_93 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_31 ec99905_2545_1_38 (ec99905_2545_1_46 e)

@[reducible] noncomputable def ec99905_2545_1_94 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_76 e ec99905_2545_1_23

@[reducible] noncomputable def ec99905_2545_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_89

@[reducible] noncomputable def ec99905_2545_1_96 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_76 e (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))

@[reducible] noncomputable def ec99905_2545_1_98 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_94 e)

@[reducible] noncomputable def ec99905_2545_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_95

@[reducible] noncomputable def ec99905_2545_1_100 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_93 e)

@[reducible] noncomputable def ec99905_2545_1_102 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_31 (ec99905_2545_1_82 e)

@[reducible] noncomputable def ec99905_2545_1_103 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_35 (ec99905_2545_1_74 e) (ec99905_2545_1_5 e)

@[reducible] noncomputable def ec99905_2545_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_99

@[reducible] noncomputable def ec99905_2545_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_104

@[reducible] noncomputable def ec99905_2545_1_107 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_6 (ec99905_2545_1_103 e)

@[reducible] noncomputable def ec99905_2545_1_108 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) (nat_lit 1) (ec99905_2545_1_100 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6586800))

@[reducible] noncomputable def ec99905_2545_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_106

@[reducible] noncomputable def ec99905_2545_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_107 e)

@[reducible] noncomputable def ec99905_2545_1_113 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_102 e ec99905_2545_1_26

@[reducible] noncomputable def ec99905_2545_1_114 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_102 e (ec99905_2545_1_29 e)

@[reducible] noncomputable def ec99905_2545_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_110

@[reducible] noncomputable def ec99905_2545_1_117 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_114 e)

@[reducible] noncomputable def ec99905_2545_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_115

@[reducible] noncomputable def ec99905_2545_1_120 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_31 (ec99905_2545_1_94 e) (ec99905_2545_1_29 e)

@[reducible] noncomputable def ec99905_2545_1_121 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_66 e (ec99905_2545_1_93 e)

@[reducible] noncomputable def ec99905_2545_1_122 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_107 e) ec99905_2545_1_26

@[reducible] noncomputable def ec99905_2545_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_118

@[reducible] noncomputable def ec99905_2545_1_126 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_121 e)

@[reducible] noncomputable def ec99905_2545_1_128 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_120 e)

@[reducible] noncomputable def ec99905_2545_1_131 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_7 ec99905_2545_1_26 (ec99905_2545_1_108 e)

@[reducible] noncomputable def ec99905_2545_1_134 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec99905_2545_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec99905_2545_1_3 (ec99905_2545_1_93 e) (ec99905_2545_1_69 e)

@[reducible] noncomputable def ec99905_2545_1_138 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_2545_1_107 e) ec99905_2545_1_26

@[reducible] noncomputable def ec99905_2545_1_142 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_138 e)

@[reducible] noncomputable def ec99905_2545_1_145 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_66 e (ec99905_2545_1_113 e)

@[reducible] noncomputable def ec99905_2545_1_146 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2545_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_2545_1_2 (ec99905_2545_1_107 e) ec99905_2545_1_63

@[reducible] noncomputable def ec99905_2545_1_147 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_2545_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_2545_1_0 (ec99905_2545_1_107 e) ec99905_2545_1_61

@[reducible] noncomputable def ec99905_2545_1_154 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_2545_1_21 (ec99905_2545_1_134 e)

@[reducible] noncomputable def ec99905_2545_1_171 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_18 (ec99905_2545_1_55 e) (ec99905_2545_1_131 e)

@[reducible] noncomputable def ec99905_2545_1_191 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_37 ec99905_2545_1_87 (ec99905_2545_1_171 e)

@[reducible] noncomputable def ec99905_2545_1_196 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2545_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_2545_1_16 (ec99905_2545_1_138 e) (ec99905_2545_1_146 e)

@[reducible] noncomputable def ec99905_2545_1_197 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_2545_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_2545_1_22 (ec99905_2545_1_138 e) (ec99905_2545_1_147 e)

@[reducible] noncomputable def ec99905_2545_1_199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e)

@[reducible] noncomputable def ec99905_2545_1_203 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e)

@[reducible] noncomputable def ec99905_2545_1_204 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e)

@[reducible] noncomputable def ec99905_2545_1_224 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_59 ec99905_2545_1_12 (ec99905_2545_1_199 e)

@[reducible] noncomputable def ec99905_2545_1_237 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e)

@[reducible] noncomputable def ec99905_2545_1_243 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_72 ec99905_2545_1_13 (ec99905_2545_1_237 e)

@[reducible] noncomputable def ec99905_2545_1_254 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_75 (ec99905_2545_1_142 e) (ec99905_2545_1_243 e)

@[reducible] noncomputable def ec99905_2545_1_257 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_78 (ec99905_2545_1_112 e) (ec99905_2545_1_254 e)

@[reducible] noncomputable def ec99905_2545_1_263 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_89) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_89 ec99905_2545_1_92 (ec99905_2545_1_257 e)

@[reducible] noncomputable def ec99905_2545_1_264 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_95) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_95 ec99905_2545_1_80 (ec99905_2545_1_263 e)

@[reducible] noncomputable def ec99905_2545_1_266 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_99) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_99 (ec99905_2545_1_128 e) (ec99905_2545_1_264 e)

@[reducible] noncomputable def ec99905_2545_1_272 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_104) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_104 (ec99905_2545_1_98 e) (ec99905_2545_1_266 e)

@[reducible] noncomputable def ec99905_2545_1_274 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_106) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_106 (ec99905_2545_1_44 e) (ec99905_2545_1_272 e)

@[reducible] noncomputable def ec99905_2545_1_275 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_110) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_110 (ec99905_2545_1_45 e) (ec99905_2545_1_274 e)

@[reducible] noncomputable def ec99905_2545_1_276 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_115) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_115 (ec99905_2545_1_117 e) (ec99905_2545_1_275 e)

@[reducible] noncomputable def ec99905_2545_1_278 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_118) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_118 (ec99905_2545_1_126 e) (ec99905_2545_1_276 e)

@[reducible] noncomputable def ec99905_2545_1_279 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

@[reducible] noncomputable def ec99905_2639_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727636) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_8 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_2639_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_15 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_17 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_2639_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_20 :
    [Pow Real Nat] → HPow Real Nat Real :=
  @instHPow Real Nat

@[reducible] noncomputable def ec99905_2639_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_26 :
    Nat → Real :=
  fun (m : Nat) ↦ ec99905_2639_1_17 m

@[reducible] noncomputable def ec99905_2639_1_27 :
    [self : HPow Real Nat Real] → Real → Nat → Real :=
  @HPow.hPow Real Nat Real

@[reducible] noncomputable def ec99905_2639_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec99905_2639_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) ec99905_2639_1_16

@[reducible] noncomputable def ec99905_2639_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_2639_1_19

@[reducible] noncomputable def ec99905_2639_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_22

@[reducible] noncomputable def ec99905_2639_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_2639_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) ec99905_2639_1_3

@[reducible] noncomputable def ec99905_2639_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2639_1_14

@[reducible] noncomputable def ec99905_2639_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) ec99905_2639_1_21

@[reducible] noncomputable def ec99905_2639_1_36 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99905_2639_1_18

@[reducible] noncomputable def ec99905_2639_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_2639_1_10

@[reducible] noncomputable def ec99905_2639_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727636) ec99905_2639_1_2

@[reducible] noncomputable def ec99905_2639_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_2639_1_23

@[reducible] noncomputable def ec99905_2639_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_18

@[reducible] noncomputable def ec99905_2639_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) ec99905_2639_1_11

@[reducible] noncomputable def ec99905_2639_1_42 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2639_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2639_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_2639_1_14

@[reducible] noncomputable def ec99905_2639_1_43 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_2639_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) ec99905_2639_1_7

@[reducible] noncomputable def ec99905_2639_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_0

@[reducible] noncomputable def ec99905_2639_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_2639_1_52 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_17 (ec99905_2639_1_8 e)

@[reducible] noncomputable def ec99905_2639_1_53 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_26 m)

@[reducible] noncomputable def ec99905_2639_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) ec99905_2639_1_33

@[reducible] noncomputable def ec99905_2639_1_62 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_2639_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_40

@[reducible] noncomputable def ec99905_2639_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_45

@[reducible] noncomputable def ec99905_2639_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) ec99905_2639_1_29

@[reducible] noncomputable def ec99905_2639_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2639_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2639_1_34

@[reducible] noncomputable def ec99905_2639_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_31

@[reducible] noncomputable def ec99905_2639_1_76 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99905_2639_1_40

@[reducible] noncomputable def ec99905_2639_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) ec99905_2639_1_35

@[reducible] noncomputable def ec99905_2639_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) ec99905_2639_1_41

@[reducible] noncomputable def ec99905_2639_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) ec99905_2639_1_44

@[reducible] noncomputable def ec99905_2639_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_2639_1_30

@[reducible] noncomputable def ec99905_2639_1_88 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_52 e)

@[reducible] noncomputable def ec99905_2639_1_99 :
    Real :=
  ec99905_2639_1_17 ec99905_2639_1_32

@[reducible] noncomputable def ec99905_2639_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2639_1_88 e)

@[reducible] noncomputable def ec99905_2639_1_117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2639_1_65

@[reducible] noncomputable def ec99905_2639_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_70

@[reducible] noncomputable def ec99905_2639_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) ec99905_2639_1_77

@[reducible] noncomputable def ec99905_2639_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_75

@[reducible] noncomputable def ec99905_2639_1_142 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_88 e)

@[reducible] noncomputable def ec99905_2639_1_145 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_2639_1_88 e)

@[reducible] noncomputable def ec99905_2639_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335286009876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335286009876) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335286009876))

@[reducible] noncomputable def ec99905_2639_1_148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216))

@[reducible] noncomputable def ec99905_2639_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_131

@[reducible] noncomputable def ec99905_2639_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 787218472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 787218472) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 787218472))

@[reducible] noncomputable def ec99905_2639_1_164 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec99905_2639_1_62 (ec99905_2639_1_26 m)

@[reducible] noncomputable def ec99905_2639_1_165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 371327016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 371327016) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 371327016))

@[reducible] noncomputable def ec99905_2639_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_2639_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_137

@[reducible] noncomputable def ec99905_2639_1_170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1425961000))

@[reducible] noncomputable def ec99905_2639_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12120) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12120))

@[reducible] noncomputable def ec99905_2639_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec99905_2639_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec99905_2639_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727656) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335263727656))

@[reducible] noncomputable def ec99905_2639_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727636) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727636) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335263727636))

@[reducible] noncomputable def ec99905_2639_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_153

@[reducible] noncomputable def ec99905_2639_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_169

@[reducible] noncomputable def ec99905_2639_1_216 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_2639_1_32 (ec99905_2639_1_8 e)

@[reducible] noncomputable def ec99905_2639_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_196

@[reducible] noncomputable def ec99905_2639_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_217

@[reducible] noncomputable def ec99905_2639_1_230 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_17 (ec99905_2639_1_216 e)

@[reducible] noncomputable def ec99905_2639_1_231 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @ec99905_2639_1_27 (@ec99905_2639_1_20 (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e)

@[reducible] noncomputable def ec99905_2639_1_232 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_2639_1_235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_164 m (ec99905_2639_1_88 e)

@[reducible] noncomputable def ec99905_2639_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_228

@[reducible] noncomputable def ec99905_2639_1_238 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec99905_2639_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) ec99905_2639_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12120) ec99905_2639_1_21 ec99905_2639_1_28 ec99905_2639_1_172

@[reducible] noncomputable def ec99905_2639_1_240 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_230 e)

@[reducible] noncomputable def ec99905_2639_1_241 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_18) :=
  ec99905_2639_1_36 ec99905_2639_1_28 ec99905_2639_1_179

@[reducible] noncomputable def ec99905_2639_1_242 :
    Real :=
  Real.exp ec99905_2639_1_232

@[reducible] noncomputable def ec99905_2639_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_18) :=
  ec99905_2639_1_36 ec99905_2639_1_24 ec99905_2639_1_179

@[reducible] noncomputable def ec99905_2639_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_0 ec99905_2639_1_25 ec99905_2639_1_170

@[reducible] noncomputable def ec99905_2639_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_236

@[reducible] noncomputable def ec99905_2639_1_251 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_235 e m)

@[reducible] noncomputable def ec99905_2639_1_252 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2639_1_238

@[reducible] noncomputable def ec99905_2639_1_253 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_62 ec99905_2639_1_99 (ec99905_2639_1_52 e)

@[reducible] noncomputable def ec99905_2639_1_255 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2639_1_235 e m)

@[reducible] noncomputable def ec99905_2639_1_256 :
    Real :=
  @Inv.inv Real Real.instInv ec99905_2639_1_238

@[reducible] noncomputable def ec99905_2639_1_257 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2639_1_242

@[reducible] noncomputable def ec99905_2639_1_258 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_231 e ec99905_2639_1_32

@[reducible] noncomputable def ec99905_2639_1_263 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_231 e ec99905_2639_1_43

@[reducible] noncomputable def ec99905_2639_1_265 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_253 e)

@[reducible] noncomputable def ec99905_2639_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_248

@[reducible] noncomputable def ec99905_2639_1_271 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_2639_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) ec99905_2639_1_19 (ec99905_2639_1_88 e) ec99905_2639_1_148

@[reducible] noncomputable def ec99905_2639_1_276 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_263 e)

@[reducible] noncomputable def ec99905_2639_1_277 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_258 e)

@[reducible] noncomputable def ec99905_2639_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_270

@[reducible] noncomputable def ec99905_2639_1_300 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_15 (ec99905_2639_1_258 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_2639_1_314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_40) :=
  ec99905_2639_1_76 ec99905_2639_1_24 ec99905_2639_1_241

@[reducible] noncomputable def ec99905_2639_1_327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_2639_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec99905_2639_1_10 ec99905_2639_1_232 ec99905_2639_1_178

@[reducible] noncomputable def ec99905_2639_1_332 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_164 m (ec99905_2639_1_276 e)

@[reducible] noncomputable def ec99905_2639_1_335 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_2639_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_2639_1_23 ec99905_2639_1_252 ec99905_2639_1_166

@[reducible] noncomputable def ec99905_2639_1_336 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @ec99905_2639_1_27 (@ec99905_2639_1_20 (@NPow.toPow Real (@Monoid.toNPow Real (@CommMonoid.toMonoid Real Real.instCommMonoid)))) (ec99905_2639_1_263 e) m

@[reducible] noncomputable def ec99905_2639_1_345 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_336 e m)

@[reducible] noncomputable def ec99905_2639_1_346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_2639_1_117 ec99905_2639_1_314

@[reducible] noncomputable def ec99905_2639_1_347 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_2639_1_336 e m)

@[reducible] noncomputable def ec99905_2639_1_349 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_15 (ec99905_2639_1_332 e m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_2639_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327

@[reducible] noncomputable def ec99905_2639_1_363 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335

@[reducible] noncomputable def ec99905_2639_1_372 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) (ec99905_2639_1_345 e m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

@[reducible] noncomputable def ec99905_2639_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_40) :=
  ec99905_2639_1_76 ec99905_2639_1_252 ec99905_2639_1_244

@[reducible] noncomputable def ec99905_2639_1_379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_45 ec99905_2639_1_252 ec99905_2639_1_245

@[reducible] noncomputable def ec99905_2639_1_384 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec99905_2639_1_258 e) ec99905_2639_1_238

@[reducible] noncomputable def ec99905_2639_1_388 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_62 (ec99905_2639_1_258 e) ec99905_2639_1_256

@[reducible] noncomputable def ec99905_2639_1_390 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) ec99905_2639_1_35) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12120) ec99905_2639_1_35 (ec99905_2639_1_277 e) ec99905_2639_1_239

@[reducible] noncomputable def ec99905_2639_1_391 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_2639_1_384 e)

@[reducible] noncomputable def ec99905_2639_1_394 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_391 e)

@[reducible] noncomputable def ec99905_2639_1_395 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_2639_1_388 e)

@[reducible] noncomputable def ec99905_2639_1_396 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727636) ec99905_2639_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727636) ec99905_2639_1_2 (ec99905_2639_1_336 e m) ec99905_2639_1_184

@[reducible] noncomputable def ec99905_2639_1_397 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2639_1_388 e)

@[reducible] noncomputable def ec99905_2639_1_398 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_2639_1_391 e)

@[reducible] noncomputable def ec99905_2639_1_399 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_388 e)

@[reducible] noncomputable def ec99905_2639_1_400 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_2639_1_394 e)

@[reducible] noncomputable def ec99905_2639_1_401 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_2639_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) ec99905_2639_1_30 (ec99905_2639_1_277 e) (ec99905_2639_1_271 e)

@[reducible] noncomputable def ec99905_2639_1_402 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_2639_1_399 e)

@[reducible] noncomputable def ec99905_2639_1_404 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_2639_1_117 ec99905_2639_1_378

@[reducible] noncomputable def ec99905_2639_1_411 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m)

@[reducible] noncomputable def ec99905_2639_1_420 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e)

@[reducible] noncomputable def ec99905_2639_1_422 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2639_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_42 (ec99905_2639_1_235 e m) (ec99905_2639_1_349 e m)

@[reducible] noncomputable def ec99905_2639_1_424 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_70 (ec99905_2639_1_88 e) ec99905_2639_1_379

@[reducible] noncomputable def ec99905_2639_1_430 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 787218472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) ec99905_2639_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 787218472) ec99905_2639_1_7 (ec99905_2639_1_388 e) ec99905_2639_1_160

@[reducible] noncomputable def ec99905_2639_1_431 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) ec99905_2639_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727656) ec99905_2639_1_3 (ec99905_2639_1_391 e) ec99905_2639_1_183

@[reducible] noncomputable def ec99905_2639_1_432 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335286009876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) ec99905_2639_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335286009876) ec99905_2639_1_11 (ec99905_2639_1_391 e) ec99905_2639_1_146

@[reducible] noncomputable def ec99905_2639_1_434 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 371327016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) ec99905_2639_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 371327016) ec99905_2639_1_16 (ec99905_2639_1_394 e) ec99905_2639_1_165

@[reducible] noncomputable def ec99905_2639_1_435 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_74 (ec99905_2639_1_422 e m)

@[reducible] noncomputable def ec99905_2639_1_449 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_131) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_131 (ec99905_2639_1_53 m) (ec99905_2639_1_424 e)

@[reducible] noncomputable def ec99905_2639_1_451 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2639_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_42 (ec99905_2639_1_388 e) (ec99905_2639_1_300 e)

@[reducible] noncomputable def ec99905_2639_1_453 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_2639_1_22 (ec99905_2639_1_332 e m) (ec99905_2639_1_372 e m)

@[reducible] noncomputable def ec99905_2639_1_459 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_74 (ec99905_2639_1_451 e)

@[reducible] noncomputable def ec99905_2639_1_470 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) ec99905_2639_1_33) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727656) ec99905_2639_1_33 (ec99905_2639_1_336 e m) (ec99905_2639_1_431 e)

@[reducible] noncomputable def ec99905_2639_1_472 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) ec99905_2639_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12120) ec99905_2639_1_77 (ec99905_2639_1_399 e) (ec99905_2639_1_390 e)

@[reducible] noncomputable def ec99905_2639_1_474 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_2639_1_31 (ec99905_2639_1_258 e) (ec99905_2639_1_453 e m)

@[reducible] noncomputable def ec99905_2639_1_477 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_153) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_153 (ec99905_2639_1_277 e) (ec99905_2639_1_449 e m)

@[reducible] noncomputable def ec99905_2639_1_481 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m)

@[reducible] noncomputable def ec99905_2639_1_491 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e)

@[reducible] noncomputable def ec99905_2639_1_497 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 371327016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) ec99905_2639_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 371327016) ec99905_2639_1_29 (ec99905_2639_1_388 e) (ec99905_2639_1_434 e)

@[reducible] noncomputable def ec99905_2639_1_498 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 787218472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) ec99905_2639_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 787218472) ec99905_2639_1_44 (ec99905_2639_1_399 e) (ec99905_2639_1_430 e)

@[reducible] noncomputable def ec99905_2639_1_499 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335286009876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) ec99905_2639_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335286009876) ec99905_2639_1_41 (ec99905_2639_1_394 e) (ec99905_2639_1_432 e)

@[reducible] noncomputable def ec99905_2639_1_509 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e)

@[reducible] noncomputable def ec99905_2639_1_510 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e)

@[reducible] noncomputable def ec99905_2639_1_514 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e)

@[reducible] noncomputable def ec99905_2639_1_526 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_2639_1_75 (ec99905_2639_1_235 e m) (ec99905_2639_1_474 e m)

@[reducible] noncomputable def ec99905_2639_1_531 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_196) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_196 (ec99905_2639_1_251 e m) (ec99905_2639_1_477 e m)

@[reducible] noncomputable def ec99905_2639_1_539 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_217) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_217 ec99905_2639_1_257 (ec99905_2639_1_531 e m)

@[reducible] noncomputable def ec99905_2639_1_543 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_137) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_2639_1_137 (ec99905_2639_1_394 e) (ec99905_2639_1_526 e m)

@[reducible] noncomputable def ec99905_2639_1_544 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_228) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_228 (ec99905_2639_1_142 e) (ec99905_2639_1_539 e m)

@[reducible] noncomputable def ec99905_2639_1_548 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_236) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_236 ec99905_2639_1_232 (ec99905_2639_1_544 e m)

@[reducible] noncomputable def ec99905_2639_1_553 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_169) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_2639_1_169 (ec99905_2639_1_388 e) (ec99905_2639_1_543 e m)

@[reducible] noncomputable def ec99905_2639_1_554 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m)

@[reducible] noncomputable def ec99905_2639_1_564 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_248) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_248 (ec99905_2639_1_240 e) (ec99905_2639_1_548 e m)

@[reducible] noncomputable def ec99905_2639_1_565 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_270) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_270 (ec99905_2639_1_265 e) (ec99905_2639_1_564 e m)

@[reducible] noncomputable def ec99905_2639_1_568 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

@[reducible] noncomputable def ec99905_2639_1_678 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_235 e m

@[reducible] noncomputable def ec99905_2639_1_684 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_453 e m

@[reducible] noncomputable def ec99905_2639_1_692 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_435 e m

@[reducible] noncomputable def ec99905_2639_1_694 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_554 e m

@[reducible] noncomputable def ec99905_2639_1_695 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_411 e m

@[reducible] noncomputable def ec99905_2639_1_696 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_332 e m

@[reducible] noncomputable def ec99905_2639_1_700 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_474 e m

@[reducible] noncomputable def ec99905_2639_1_701 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_345 e m

@[reducible] noncomputable def ec99905_2639_1_703 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_255 e m

@[reducible] noncomputable def ec99905_2639_1_704 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_347 e m

@[reducible] noncomputable def ec99905_2639_1_706 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_349 e m

@[reducible] noncomputable def ec99905_2639_1_709 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_336 e m

@[reducible] noncomputable def ec99905_3645_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_9 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_3645_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_15 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_19 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_3645_1_21 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862980) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_27 :
    Int → Real :=
  @Int.cast Real Real.instIntCast

@[reducible] noncomputable def ec99905_3645_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_3645_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_1

@[reducible] noncomputable def ec99905_3645_1_32 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_3645_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_10

@[reducible] noncomputable def ec99905_3645_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_2

@[reducible] noncomputable def ec99905_3645_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_3645_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) ec99905_3645_1_13

@[reducible] noncomputable def ec99905_3645_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862980) ec99905_3645_1_25

@[reducible] noncomputable def ec99905_3645_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_24

@[reducible] noncomputable def ec99905_3645_1_40 :
    Int :=
  @OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))

@[reducible] noncomputable def ec99905_3645_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_0

@[reducible] noncomputable def ec99905_3645_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_16

@[reducible] noncomputable def ec99905_3645_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_3645_1_22

@[reducible] noncomputable def ec99905_3645_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_23

@[reducible] noncomputable def ec99905_3645_1_45 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_3645_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) ec99905_3645_1_26

@[reducible] noncomputable def ec99905_3645_1_48 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_3645_1_16

@[reducible] noncomputable def ec99905_3645_1_49 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_6 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) ec99905_3645_1_6

@[reducible] noncomputable def ec99905_3645_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_6

@[reducible] noncomputable def ec99905_3645_1_51 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_3645_1_10

@[reducible] noncomputable def ec99905_3645_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec99905_3645_1_7

@[reducible] noncomputable def ec99905_3645_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) ec99905_3645_1_14

@[reducible] noncomputable def ec99905_3645_1_55 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_3645_1_58 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec99905_3645_1_62 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_19 (ec99905_3645_1_9 e)

@[reducible] noncomputable def ec99905_3645_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) ec99905_3645_1_36

@[reducible] noncomputable def ec99905_3645_1_70 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_3645_1_33

@[reducible] noncomputable def ec99905_3645_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_50

@[reducible] noncomputable def ec99905_3645_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) ec99905_3645_1_53

@[reducible] noncomputable def ec99905_3645_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_31

@[reducible] noncomputable def ec99905_3645_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_44

@[reducible] noncomputable def ec99905_3645_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_41

@[reducible] noncomputable def ec99905_3645_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_42

@[reducible] noncomputable def ec99905_3645_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_34

@[reducible] noncomputable def ec99905_3645_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42

@[reducible] noncomputable def ec99905_3645_1_84 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) ec99905_3645_1_50

@[reducible] noncomputable def ec99905_3645_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_39

@[reducible] noncomputable def ec99905_3645_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_33

@[reducible] noncomputable def ec99905_3645_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) ec99905_3645_1_47

@[reducible] noncomputable def ec99905_3645_1_91 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_3645_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_100 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_3645_1_62 e)

@[reducible] noncomputable def ec99905_3645_1_102 :
    Real :=
  @OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (⟨by decide⟩ : Nat.AtLeastTwo (4 + 1)))

@[reducible] noncomputable def ec99905_3645_1_103 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_62 e)

@[reducible] noncomputable def ec99905_3645_1_111 :
    Real :=
  ec99905_3645_1_27 ec99905_3645_1_40

@[reducible] noncomputable def ec99905_3645_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_19 (ec99905_3645_1_32 e)

@[reducible] noncomputable def ec99905_3645_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_87

@[reducible] noncomputable def ec99905_3645_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88

@[reducible] noncomputable def ec99905_3645_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80

@[reducible] noncomputable def ec99905_3645_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_82

@[reducible] noncomputable def ec99905_3645_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_77

@[reducible] noncomputable def ec99905_3645_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_73

@[reducible] noncomputable def ec99905_3645_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_76

@[reducible] noncomputable def ec99905_3645_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71

@[reducible] noncomputable def ec99905_3645_1_170 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_112 e)

@[reducible] noncomputable def ec99905_3645_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_141

@[reducible] noncomputable def ec99905_3645_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_3645_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_149

@[reducible] noncomputable def ec99905_3645_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_135

@[reducible] noncomputable def ec99905_3645_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec99905_3645_1_15 ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_3645_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26476548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26476548) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26476548))

@[reducible] noncomputable def ec99905_3645_1_191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215545319428))

@[reducible] noncomputable def ec99905_3645_1_192 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640))

@[reducible] noncomputable def ec99905_3645_1_196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862980) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862980) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862980))

@[reducible] noncomputable def ec99905_3645_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862984) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862984))

@[reducible] noncomputable def ec99905_3645_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9407839477591871325285600))

@[reducible] noncomputable def ec99905_3645_1_207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110100504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110100504) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 110100504))

@[reducible] noncomputable def ec99905_3645_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_120

@[reducible] noncomputable def ec99905_3645_1_211 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec99905_3645_1_213 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_3645_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_174

@[reducible] noncomputable def ec99905_3645_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_181

@[reducible] noncomputable def ec99905_3645_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_208

@[reducible] noncomputable def ec99905_3645_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_177

@[reducible] noncomputable def ec99905_3645_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_233

@[reducible] noncomputable def ec99905_3645_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_224

@[reducible] noncomputable def ec99905_3645_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_219

@[reducible] noncomputable def ec99905_3645_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_230

@[reducible] noncomputable def ec99905_3645_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_236

@[reducible] noncomputable def ec99905_3645_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_239

@[reducible] noncomputable def ec99905_3645_1_255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_240

@[reducible] noncomputable def ec99905_3645_1_263 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_3645_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_255

@[reducible] noncomputable def ec99905_3645_1_270 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_3645_1_30)))

@[reducible] noncomputable def ec99905_3645_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_254

@[reducible] noncomputable def ec99905_3645_1_274 :
    Real :=
  Real.exp ec99905_3645_1_263

@[reducible] noncomputable def ec99905_3645_1_282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_3645_1_270

@[reducible] noncomputable def ec99905_3645_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_273

@[reducible] noncomputable def ec99905_3645_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_265

@[reducible] noncomputable def ec99905_3645_1_290 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_91 ec99905_3645_1_102 (ec99905_3645_1_62 e)

@[reducible] noncomputable def ec99905_3645_1_292 :
    Real :=
  @Inv.inv Real Real.instInv ec99905_3645_1_270

@[reducible] noncomputable def ec99905_3645_1_296 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_3645_1_274

@[reducible] noncomputable def ec99905_3645_1_297 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_3645_1_290 e)

@[reducible] noncomputable def ec99905_3645_1_304 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_297 e)

@[reducible] noncomputable def ec99905_3645_1_310 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_290 e)

@[reducible] noncomputable def ec99905_3645_1_317 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_213 (ec99905_3645_1_62 e) ec99905_3645_1_45

@[reducible] noncomputable def ec99905_3645_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_285

@[reducible] noncomputable def ec99905_3645_1_326 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec99905_3645_1_1 ec99905_3645_1_99 ec99905_3645_1_192

@[reducible] noncomputable def ec99905_3645_1_327 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26476548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) ec99905_3645_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26476548) ec99905_3645_1_26 (ec99905_3645_1_103 e) ec99905_3645_1_184

@[reducible] noncomputable def ec99905_3645_1_330 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_297 e)

@[reducible] noncomputable def ec99905_3645_1_344 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_317 e)

@[reducible] noncomputable def ec99905_3645_1_352 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Int :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Int.ceil Real Real.instRing Real.linearOrder Real.instFloorRing (ec99905_3645_1_297 e)

@[reducible] noncomputable def ec99905_3645_1_361 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) (nat_lit 1) (ec99905_3645_1_310 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2525680))

@[reducible] noncomputable def ec99905_3645_1_374 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Int :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Neg.neg Int Int.instNegInt (ec99905_3645_1_352 e)

@[reducible] noncomputable def ec99905_3645_1_375 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_27 (ec99905_3645_1_352 e)

@[reducible] noncomputable def ec99905_3645_1_378 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_375 e)

@[reducible] noncomputable def ec99905_3645_1_379 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_3645_1_375 e)

@[reducible] noncomputable def ec99905_3645_1_388 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_375 e)

@[reducible] noncomputable def ec99905_3645_1_393 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_27 (ec99905_3645_1_374 e)

@[reducible] noncomputable def ec99905_3645_1_399 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_3645_1_393 e)

@[reducible] noncomputable def ec99905_3645_1_405 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_21 (ec99905_3645_1_375 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_3645_1_406 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_15 (ec99905_3645_1_375 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_3645_1_417 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26476548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) ec99905_3645_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26476548) ec99905_3645_1_47 (ec99905_3645_1_62 e) (ec99905_3645_1_327 e)

@[reducible] noncomputable def ec99905_3645_1_419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_3645_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_3645_1_22 ec99905_3645_1_282 ec99905_3645_1_175

@[reducible] noncomputable def ec99905_3645_1_420 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110100504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) ec99905_3645_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110100504) ec99905_3645_1_14 (ec99905_3645_1_290 e) ec99905_3645_1_207

@[reducible] noncomputable def ec99905_3645_1_422 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) ec99905_3645_1_0 ec99905_3645_1_282 ec99905_3645_1_206

@[reducible] noncomputable def ec99905_3645_1_425 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec99905_3645_1_426 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_49 (ec99905_3645_1_297 e) ec99905_3645_1_191

@[reducible] noncomputable def ec99905_3645_1_428 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862980) ec99905_3645_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862980) ec99905_3645_1_25 (ec99905_3645_1_297 e) ec99905_3645_1_196

@[reducible] noncomputable def ec99905_3645_1_429 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec99905_3645_1_430 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_21 (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_3645_1_432 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Int :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (ec99905_3645_1_352 e) ec99905_3645_1_40

@[reducible] noncomputable def ec99905_3645_1_434 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_378 e ec99905_3645_1_111

@[reducible] noncomputable def ec99905_3645_1_440 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) ec99905_3645_1_24 ec99905_3645_1_55 (ec99905_3645_1_361 e)

@[reducible] noncomputable def ec99905_3645_1_445 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_27 (ec99905_3645_1_432 e)

@[reducible] noncomputable def ec99905_3645_1_450 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_445 e)

@[reducible] noncomputable def ec99905_3645_1_451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419

@[reducible] noncomputable def ec99905_3645_1_460 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)

@[reducible] noncomputable def ec99905_3645_1_467 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) ec99905_3645_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862984) ec99905_3645_1_13 (ec99905_3645_1_375 e) ec99905_3645_1_199

@[reducible] noncomputable def ec99905_3645_1_468 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_51 (ec99905_3645_1_375 e) ec99905_3645_1_183

@[reducible] noncomputable def ec99905_3645_1_470 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)

@[reducible] noncomputable def ec99905_3645_1_473 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_49 (ec99905_3645_1_375 e) ec99905_3645_1_191

@[reducible] noncomputable def ec99905_3645_1_479 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_51 ec99905_3645_1_111 (ec99905_3645_1_406 e)

@[reducible] noncomputable def ec99905_3645_1_482 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_48 ec99905_3645_1_111 (ec99905_3645_1_405 e)

@[reducible] noncomputable def ec99905_3645_1_483 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec99905_3645_1_2 ec99905_3645_1_55 (ec99905_3645_1_429 e)

@[reducible] noncomputable def ec99905_3645_1_484 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_445 e)

@[reducible] noncomputable def ec99905_3645_1_486 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_39) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) ec99905_3645_1_39 ec99905_3645_1_28 (ec99905_3645_1_440 e)

@[reducible] noncomputable def ec99905_3645_1_487 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110100504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) ec99905_3645_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110100504) ec99905_3645_1_53 (ec99905_3645_1_62 e) (ec99905_3645_1_420 e)

@[reducible] noncomputable def ec99905_3645_1_490 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec99905_3645_1_317 e) ec99905_3645_1_270

@[reducible] noncomputable def ec99905_3645_1_494 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_91 (ec99905_3645_1_317 e) ec99905_3645_1_292

@[reducible] noncomputable def ec99905_3645_1_496 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec99905_3645_1_31 ec99905_3645_1_282 ec99905_3645_1_326

@[reducible] noncomputable def ec99905_3645_1_497 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_3645_1_490 e)

@[reducible] noncomputable def ec99905_3645_1_502 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_494 e)

@[reducible] noncomputable def ec99905_3645_1_503 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_497 e)

@[reducible] noncomputable def ec99905_3645_1_509 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_21 (ec99905_3645_1_494 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_3645_1_515 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)

@[reducible] noncomputable def ec99905_3645_1_519 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) ec99905_3645_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862984) ec99905_3645_1_36 ec99905_3645_1_111 (ec99905_3645_1_467 e)

@[reducible] noncomputable def ec99905_3645_1_533 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) ec99905_3645_1_41 (ec99905_3645_1_330 e) ec99905_3645_1_422

@[reducible] noncomputable def ec99905_3645_1_538 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_84 (ec99905_3645_1_330 e) (ec99905_3645_1_426 e)

@[reducible] noncomputable def ec99905_3645_1_543 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)

@[reducible] noncomputable def ec99905_3645_1_552 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec99905_3645_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec99905_3645_1_7 (ec99905_3645_1_375 e) (ec99905_3645_1_425 e)

@[reducible] noncomputable def ec99905_3645_1_557 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_33) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_70 (ec99905_3645_1_297 e) (ec99905_3645_1_468 e)

@[reducible] noncomputable def ec99905_3645_1_560 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Int :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HSub.hSub Int Int Int (@instHSub Int Int.instSub) (ec99905_3645_1_432 e) (ec99905_3645_1_374 e)

@[reducible] noncomputable def ec99905_3645_1_562 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Int.toNat (ec99905_3645_1_560 e)

@[reducible] noncomputable def ec99905_3645_1_563 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_445 e) (ec99905_3645_1_399 e)

@[reducible] noncomputable def ec99905_3645_1_564 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_162 (ec99905_3645_1_538 e)

@[reducible] noncomputable def ec99905_3645_1_569 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_27 (ec99905_3645_1_560 e)

@[reducible] noncomputable def ec99905_3645_1_575 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_19 (ec99905_3645_1_562 e)

@[reducible] noncomputable def ec99905_3645_1_578 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e)

@[reducible] noncomputable def ec99905_3645_1_580 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_575 e)

@[reducible] noncomputable def ec99905_3645_1_583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_73) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec99905_3645_1_73 ec99905_3645_1_296 ec99905_3645_1_496

@[reducible] noncomputable def ec99905_3645_1_585 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_580 e)

@[reducible] noncomputable def ec99905_3645_1_588 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_128 (ec99905_3645_1_557 e)

@[reducible] noncomputable def ec99905_3645_1_589 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) ec99905_3645_1_87 (ec99905_3645_1_344 e) (ec99905_3645_1_486 e)

@[reducible] noncomputable def ec99905_3645_1_592 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_48 (ec99905_3645_1_317 e) (ec99905_3645_1_509 e)

@[reducible] noncomputable def ec99905_3645_1_593 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_84 (ec99905_3645_1_388 e) (ec99905_3645_1_473 e)

@[reducible] noncomputable def ec99905_3645_1_594 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec99905_3645_1_34 (ec99905_3645_1_375 e) (ec99905_3645_1_483 e)

@[reducible] noncomputable def ec99905_3645_1_596 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Max.max Real Real.instMax (ec99905_3645_1_569 e) ec99905_3645_1_58

@[reducible] noncomputable def ec99905_3645_1_599 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_596 e)

@[reducible] noncomputable def ec99905_3645_1_603 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_83 (ec99905_3645_1_592 e)

@[reducible] noncomputable def ec99905_3645_1_605 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_162 (ec99905_3645_1_593 e)

@[reducible] noncomputable def ec99905_3645_1_606 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_211 (ec99905_3645_1_562 e) (ec99905_3645_1_32 e)

@[reducible] noncomputable def ec99905_3645_1_610 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583

@[reducible] noncomputable def ec99905_3645_1_627 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_213 (ec99905_3645_1_575 e) (ec99905_3645_1_32 e)

@[reducible] noncomputable def ec99905_3645_1_628 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_19 (ec99905_3645_1_606 e)

@[reducible] noncomputable def ec99905_3645_1_629 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_91 (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)

@[reducible] noncomputable def ec99905_3645_1_630 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) ec99905_3645_1_77 ec99905_3645_1_274 (ec99905_3645_1_533 e)

@[reducible] noncomputable def ec99905_3645_1_631 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_33) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_70 (ec99905_3645_1_445 e) (ec99905_3645_1_479 e)

@[reducible] noncomputable def ec99905_3645_1_632 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_484 e (ec99905_3645_1_482 e)

@[reducible] noncomputable def ec99905_3645_1_635 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_628 e)

@[reducible] noncomputable def ec99905_3645_1_636 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_627 e)

@[reducible] noncomputable def ec99905_3645_1_637 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_629 e)

@[reducible] noncomputable def ec99905_3645_1_640 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_635 e)

@[reducible] noncomputable def ec99905_3645_1_643 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec99905_3645_1_82 ec99905_3645_1_111 (ec99905_3645_1_594 e)

@[reducible] noncomputable def ec99905_3645_1_651 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_128 (ec99905_3645_1_631 e)

@[reducible] noncomputable def ec99905_3645_1_654 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_134 (ec99905_3645_1_632 e)

@[reducible] noncomputable def ec99905_3645_1_667 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_213 (ec99905_3645_1_628 e) ec99905_3645_1_35

@[reducible] noncomputable def ec99905_3645_1_669 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_19 (ec99905_3645_1_211 (ec99905_3645_1_606 e) ec99905_3645_1_35)

@[reducible] noncomputable def ec99905_3645_1_670 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_120) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) ec99905_3645_1_120 ec99905_3645_1_282 (ec99905_3645_1_589 e)

@[reducible] noncomputable def ec99905_3645_1_671 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_669 e)

@[reducible] noncomputable def ec99905_3645_1_672 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_667 e)

@[reducible] noncomputable def ec99905_3645_1_673 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) (nat_lit 1) (ec99905_3645_1_672 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84))

@[reducible] noncomputable def ec99905_3645_1_674 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_21 (ec99905_3645_1_672 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_3645_1_675 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_48 (ec99905_3645_1_569 e) (ec99905_3645_1_430 e)

@[reducible] noncomputable def ec99905_3645_1_679 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_141) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) ec99905_3645_1_141 (ec99905_3645_1_290 e) (ec99905_3645_1_630 e)

@[reducible] noncomputable def ec99905_3645_1_683 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_208) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) ec99905_3645_1_208 (ec99905_3645_1_103 e) (ec99905_3645_1_670 e)

@[reducible] noncomputable def ec99905_3645_1_687 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_174) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) ec99905_3645_1_174 (ec99905_3645_1_62 e) (ec99905_3645_1_679 e)

@[reducible] noncomputable def ec99905_3645_1_693 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_484 e (ec99905_3645_1_675 e)

@[reducible] noncomputable def ec99905_3645_1_696 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_230) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) ec99905_3645_1_230 ec99905_3645_1_296 (ec99905_3645_1_683 e)

@[reducible] noncomputable def ec99905_3645_1_700 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_134 (ec99905_3645_1_693 e)

@[reducible] noncomputable def ec99905_3645_1_709 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_135) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec99905_3645_1_135 (ec99905_3645_1_596 e) (ec99905_3645_1_643 e)

@[reducible] noncomputable def ec99905_3645_1_714 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec99905_3645_1_23 (ec99905_3645_1_635 e) (ec99905_3645_1_673 e)

@[reducible] noncomputable def ec99905_3645_1_715 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_48 (ec99905_3645_1_635 e) (ec99905_3645_1_674 e)

@[reducible] noncomputable def ec99905_3645_1_718 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_83 (ec99905_3645_1_715 e)

@[reducible] noncomputable def ec99905_3645_1_725 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_219) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) ec99905_3645_1_219 (ec99905_3645_1_580 e) (ec99905_3645_1_687 e)

@[reducible] noncomputable def ec99905_3645_1_733 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_240) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) ec99905_3645_1_240 (ec99905_3645_1_637 e) (ec99905_3645_1_696 e)

@[reducible] noncomputable def ec99905_3645_1_734 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_181) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec99905_3645_1_181 (ec99905_3645_1_569 e) (ec99905_3645_1_709 e)

@[reducible] noncomputable def ec99905_3645_1_738 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_255) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) ec99905_3645_1_255 ec99905_3645_1_263 (ec99905_3645_1_733 e)

@[reducible] noncomputable def ec99905_3645_1_740 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec99905_3645_1_44 (ec99905_3645_1_636 e) (ec99905_3645_1_714 e)

@[reducible] noncomputable def ec99905_3645_1_743 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_224) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec99905_3645_1_224 (ec99905_3645_1_445 e) (ec99905_3645_1_734 e)

@[reducible] noncomputable def ec99905_3645_1_744 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_239) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) ec99905_3645_1_239 (ec99905_3645_1_599 e) (ec99905_3645_1_725 e)

@[reducible] noncomputable def ec99905_3645_1_746 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_265) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) ec99905_3645_1_265 (ec99905_3645_1_170 e) (ec99905_3645_1_738 e)

@[reducible] noncomputable def ec99905_3645_1_748 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)

@[reducible] noncomputable def ec99905_3645_1_761 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) ec99905_3645_1_254 (ec99905_3645_1_450 e) (ec99905_3645_1_744 e)

@[reducible] noncomputable def ec99905_3645_1_763 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_76) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec99905_3645_1_76 (ec99905_3645_1_671 e) (ec99905_3645_1_740 e)

@[reducible] noncomputable def ec99905_3645_1_766 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) ec99905_3645_1_285 (ec99905_3645_1_585 e) (ec99905_3645_1_746 e)

@[reducible] noncomputable def ec99905_3645_1_767 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_273) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) ec99905_3645_1_273 (ec99905_3645_1_388 e) (ec99905_3645_1_761 e)

@[reducible] noncomputable def ec99905_3645_1_772 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)

@[reducible] noncomputable def ec99905_3645_1_774 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)

@[reducible] noncomputable def ec99905_3645_1_799 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_149) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec99905_3645_1_149 (ec99905_3645_1_629 e) (ec99905_3645_1_763 e)

@[reducible] noncomputable def ec99905_3645_1_802 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_177) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec99905_3645_1_177 (ec99905_3645_1_503 e) (ec99905_3645_1_799 e)

@[reducible] noncomputable def ec99905_3645_1_805 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_233) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec99905_3645_1_233 (ec99905_3645_1_494 e) (ec99905_3645_1_802 e)

@[reducible] noncomputable def ec99905_3645_1_806 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_236) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec99905_3645_1_236 (ec99905_3645_1_317 e) (ec99905_3645_1_805 e)

@[reducible] noncomputable def ec99905_3645_1_809 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)

@[reducible] noncomputable def ec99905_5177_1_1 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_5177_1_4 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_5177_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_10 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_5177_1_13 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_5177_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_7

@[reducible] noncomputable def ec99905_5177_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_17

@[reducible] noncomputable def ec99905_5177_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec99905_5177_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_5177_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_5177_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_5177_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5177_1_18

@[reducible] noncomputable def ec99905_5177_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_19

@[reducible] noncomputable def ec99905_5177_1_35 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_5177_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_5177_1_16

@[reducible] noncomputable def ec99905_5177_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_6

@[reducible] noncomputable def ec99905_5177_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_5177_1_14

@[reducible] noncomputable def ec99905_5177_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_5177_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_5177_1_5

@[reducible] noncomputable def ec99905_5177_1_42 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_4 e)

@[reducible] noncomputable def ec99905_5177_1_43 :
    (e : OAI.NumberTheory.Transcendence.Mobile.Layout) → Fintype (ZMod (OAI.NumberTheory.Transcendence.Mobile.Config.n (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @ZMod.fintype (OAI.NumberTheory.Transcendence.Mobile.Config.n (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN e)

@[reducible] noncomputable def ec99905_5177_1_45 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_5177_1_46 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_13 (ec99905_5177_1_10 e)

@[reducible] noncomputable def ec99905_5177_1_48 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_13 (ec99905_5177_1_1 e)

@[reducible] noncomputable def ec99905_5177_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5177_1_33

@[reducible] noncomputable def ec99905_5177_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_5177_1_39

@[reducible] noncomputable def ec99905_5177_1_53 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_5177_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_27

@[reducible] noncomputable def ec99905_5177_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_37

@[reducible] noncomputable def ec99905_5177_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_34

@[reducible] noncomputable def ec99905_5177_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_28

@[reducible] noncomputable def ec99905_5177_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_5177_1_41

@[reducible] noncomputable def ec99905_5177_1_61 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_46 e)

@[reducible] noncomputable def ec99905_5177_1_63 :
    Real :=
  ec99905_5177_1_13 ec99905_5177_1_29

@[reducible] noncomputable def ec99905_5177_1_68 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_48 e)

@[reducible] noncomputable def ec99905_5177_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_13 (ec99905_5177_1_35 e)

@[reducible] noncomputable def ec99905_5177_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_57

@[reducible] noncomputable def ec99905_5177_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5177_1_50

@[reducible] noncomputable def ec99905_5177_1_81 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_68 e)

@[reducible] noncomputable def ec99905_5177_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_54

@[reducible] noncomputable def ec99905_5177_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_55

@[reducible] noncomputable def ec99905_5177_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_58

@[reducible] noncomputable def ec99905_5177_1_94 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325200) (nat_lit 1) (ec99905_5177_1_42 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910325200))

@[reducible] noncomputable def ec99905_5177_1_95 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_5177_1_61 e)

@[reducible] noncomputable def ec99905_5177_1_97 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_70 e)

@[reducible] noncomputable def ec99905_5177_1_98 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_5177_1_68 e)

@[reducible] noncomputable def ec99905_5177_1_101 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_68 e)

@[reducible] noncomputable def ec99905_5177_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_88

@[reducible] noncomputable def ec99905_5177_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_83

@[reducible] noncomputable def ec99905_5177_1_106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_5177_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_82

@[reducible] noncomputable def ec99905_5177_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671332696153762269323583680))

@[reducible] noncomputable def ec99905_5177_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_5177_1_114 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_5177_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_78

@[reducible] noncomputable def ec99905_5177_1_117 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_5177_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_102

@[reducible] noncomputable def ec99905_5177_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_104

@[reducible] noncomputable def ec99905_5177_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_115

@[reducible] noncomputable def ec99905_5177_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_107

@[reducible] noncomputable def ec99905_5177_1_132 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_53 (ec99905_5177_1_68 e)

@[reducible] noncomputable def ec99905_5177_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_128

@[reducible] noncomputable def ec99905_5177_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_124

@[reducible] noncomputable def ec99905_5177_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_118

@[reducible] noncomputable def ec99905_5177_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_122

@[reducible] noncomputable def ec99905_5177_1_140 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_53 (ec99905_5177_1_48 e) (ec99905_5177_1_4 e)

@[reducible] noncomputable def ec99905_5177_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_134

@[reducible] noncomputable def ec99905_5177_1_146 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_5177_1_140 e)

@[reducible] noncomputable def ec99905_5177_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_138

@[reducible] noncomputable def ec99905_5177_1_149 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_5177_1_29 (ec99905_5177_1_35 e)

@[reducible] noncomputable def ec99905_5177_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_139

@[reducible] noncomputable def ec99905_5177_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_135

@[reducible] noncomputable def ec99905_5177_1_156 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_5177_1_140 e)

@[reducible] noncomputable def ec99905_5177_1_158 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_140 e)

@[reducible] noncomputable def ec99905_5177_1_160 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_117 (ec99905_5177_1_48 e)

@[reducible] noncomputable def ec99905_5177_1_161 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_117 (ec99905_5177_1_46 e)

@[reducible] noncomputable def ec99905_5177_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_147

@[reducible] noncomputable def ec99905_5177_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_153

@[reducible] noncomputable def ec99905_5177_1_164 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_5177_1_165 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_146 e)

@[reducible] noncomputable def ec99905_5177_1_166 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_5177_1_32)))

@[reducible] noncomputable def ec99905_5177_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_152

@[reducible] noncomputable def ec99905_5177_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_145

@[reducible] noncomputable def ec99905_5177_1_172 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_13 (ec99905_5177_1_149 e)

@[reducible] noncomputable def ec99905_5177_1_173 :
    Real :=
  Real.exp ec99905_5177_1_164

@[reducible] noncomputable def ec99905_5177_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_162

@[reducible] noncomputable def ec99905_5177_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_168

@[reducible] noncomputable def ec99905_5177_1_180 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325200) ec99905_5177_1_19 ec99905_5177_1_45 (ec99905_5177_1_94 e)

@[reducible] noncomputable def ec99905_5177_1_182 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5177_1_166

@[reducible] noncomputable def ec99905_5177_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_167

@[reducible] noncomputable def ec99905_5177_1_184 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_132 e ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_185 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) ec99905_5177_1_6 (ec99905_5177_1_42 e) ec99905_5177_1_109

@[reducible] noncomputable def ec99905_5177_1_186 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_101 e) (ec99905_5177_1_97 e)

@[reducible] noncomputable def ec99905_5177_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5177_1_173

@[reducible] noncomputable def ec99905_5177_1_189 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_132 e (ec99905_5177_1_70 e)

@[reducible] noncomputable def ec99905_5177_1_191 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_5177_1_182

@[reducible] noncomputable def ec99905_5177_1_192 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_161 e ec99905_5177_1_30

@[reducible] noncomputable def ec99905_5177_1_194 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_53 ec99905_5177_1_63 (ec99905_5177_1_70 e)

@[reducible] noncomputable def ec99905_5177_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec99905_5177_1_182

@[reducible] noncomputable def ec99905_5177_1_197 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_161 e ec99905_5177_1_31

@[reducible] noncomputable def ec99905_5177_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_183

@[reducible] noncomputable def ec99905_5177_1_199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_160 e ec99905_5177_1_40

@[reducible] noncomputable def ec99905_5177_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_176

@[reducible] noncomputable def ec99905_5177_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_178

@[reducible] noncomputable def ec99905_5177_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) (nat_lit 1) ec99905_5177_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20540676))

@[reducible] noncomputable def ec99905_5177_1_208 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_5177_1_197 e)

@[reducible] noncomputable def ec99905_5177_1_209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5177_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_5177_1_18 ec99905_5177_1_73 ec99905_5177_1_114

@[reducible] noncomputable def ec99905_5177_1_214 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_189 e)

@[reducible] noncomputable def ec99905_5177_1_216 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_197 e)

@[reducible] noncomputable def ec99905_5177_1_217 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_192 e)

@[reducible] noncomputable def ec99905_5177_1_221 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_5177_1_189 e)

@[reducible] noncomputable def ec99905_5177_1_222 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_199 e)

@[reducible] noncomputable def ec99905_5177_1_224 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec99905_5177_1_189 e)

@[reducible] noncomputable def ec99905_5177_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_203

@[reducible] noncomputable def ec99905_5177_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_198

@[reducible] noncomputable def ec99905_5177_1_230 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_208 e)

@[reducible] noncomputable def ec99905_5177_1_231 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_214 e)

@[reducible] noncomputable def ec99905_5177_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_227

@[reducible] noncomputable def ec99905_5177_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_229

@[reducible] noncomputable def ec99905_5177_1_237 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_53 (ec99905_5177_1_172 e)

@[reducible] noncomputable def ec99905_5177_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_235

@[reducible] noncomputable def ec99905_5177_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_236

@[reducible] noncomputable def ec99905_5177_1_259 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec99905_5177_1_230 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_5177_1_264 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_222 e) (ec99905_5177_1_42 e)

@[reducible] noncomputable def ec99905_5177_1_271 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_53 (ec99905_5177_1_199 e) (ec99905_5177_1_4 e)

@[reducible] noncomputable def ec99905_5177_1_285 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_237 e ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_290 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_5177_1_271 e)

@[reducible] noncomputable def ec99905_5177_1_291 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Prop :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_5177_1_271 e)

@[reducible] noncomputable def ec99905_5177_1_296 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_237 e (ec99905_5177_1_68 e)

@[reducible] noncomputable def ec99905_5177_1_297 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_160 e (ec99905_5177_1_149 e)

@[reducible] noncomputable def ec99905_5177_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) ec99905_5177_1_17 ec99905_5177_1_45 ec99905_5177_1_205

@[reducible] noncomputable def ec99905_5177_1_308 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_271 e)

@[reducible] noncomputable def ec99905_5177_1_311 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) ec99905_5177_1_37 ec99905_5177_1_73 (ec99905_5177_1_185 e)

@[reducible] noncomputable def ec99905_5177_1_312 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_290 e)

@[reducible] noncomputable def ec99905_5177_1_313 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_297 e)

@[reducible] noncomputable def ec99905_5177_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_5177_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_5177_1_16 ec99905_5177_1_182 ec99905_5177_1_106

@[reducible] noncomputable def ec99905_5177_1_323 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_132 e (ec99905_5177_1_194 e)

@[reducible] noncomputable def ec99905_5177_1_341 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_5177_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_5177_1_5 (ec99905_5177_1_216 e) ec99905_5177_1_110

@[reducible] noncomputable def ec99905_5177_1_342 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_158 e) ec99905_5177_1_191

@[reducible] noncomputable def ec99905_5177_1_353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_5177_1_36 ec99905_5177_1_319

@[reducible] noncomputable def ec99905_5177_1_370 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_132 e (ec99905_5177_1_285 e)

@[reducible] noncomputable def ec99905_5177_1_372 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_53 ec99905_5177_1_166 (ec99905_5177_1_192 e)

@[reducible] noncomputable def ec99905_5177_1_376 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_231 e ec99905_5177_1_196

@[reducible] noncomputable def ec99905_5177_1_378 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_5177_1_372 e)

@[reducible] noncomputable def ec99905_5177_1_379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) ec99905_5177_1_28 ec99905_5177_1_73 ec99905_5177_1_304

@[reducible] noncomputable def ec99905_5177_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5177_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_5177_1_33 ec99905_5177_1_182 ec99905_5177_1_209

@[reducible] noncomputable def ec99905_5177_1_387 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_378 e)

@[reducible] noncomputable def ec99905_5177_1_394 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325200) ec99905_5177_1_34 (ec99905_5177_1_230 e) (ec99905_5177_1_180 e)

@[reducible] noncomputable def ec99905_5177_1_403 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_5177_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_5177_1_41 (ec99905_5177_1_61 e) (ec99905_5177_1_341 e)

@[reducible] noncomputable def ec99905_5177_1_406 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) (nat_lit 1) (ec99905_5177_1_387 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 416))

@[reducible] noncomputable def ec99905_5177_1_414 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_5177_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_5177_1_14 (ec99905_5177_1_197 e) (ec99905_5177_1_259 e)

@[reducible] noncomputable def ec99905_5177_1_416 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Idle e) (@instFintypeProd (OAI.NumberTheory.Transcendence.Mobile.Layout.B e → OAI.NumberTheory.Transcendence.Mobile.Layout.Z e) (Prod (OAI.NumberTheory.Transcendence.Mobile.Layout.Clock e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e)) (@Pi.instFintype (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (fun (a : OAI.NumberTheory.Transcendence.Mobile.Layout.B e) ↦ OAI.NumberTheory.Transcendence.Mobile.Layout.Z e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) fun (a : OAI.NumberTheory.Transcendence.Mobile.Layout.B e) ↦ ec99905_5177_1_43 e) (@instFintypeProd (OAI.NumberTheory.Transcendence.Mobile.Layout.Clock e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (@Matrix.instFintypeOfDecidableEq (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.Z e) (ec99905_5177_1_43 e)) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e)))

@[reducible] noncomputable def ec99905_5177_1_421 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_13 (ec99905_5177_1_416 e)

@[reducible] noncomputable def ec99905_5177_1_427 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e)

@[reducible] noncomputable def ec99905_5177_1_430 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_421 e)

@[reducible] noncomputable def ec99905_5177_1_445 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_5177_1_39) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_5177_1_39 (ec99905_5177_1_68 e) (ec99905_5177_1_414 e)

@[reducible] noncomputable def ec99905_5177_1_458 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) ec99905_5177_1_55 (ec99905_5177_1_308 e) (ec99905_5177_1_311 e)

@[reducible] noncomputable def ec99905_5177_1_459 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) ec99905_5177_1_58 ec99905_5177_1_182 ec99905_5177_1_379

@[reducible] noncomputable def ec99905_5177_1_470 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e)

@[reducible] noncomputable def ec99905_5177_1_475 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5177_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_5177_1_50 (ec99905_5177_1_216 e) ec99905_5177_1_385

@[reducible] noncomputable def ec99905_5177_1_496 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e)

@[reducible] noncomputable def ec99905_5177_1_498 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_57) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325200) ec99905_5177_1_57 (ec99905_5177_1_308 e) (ec99905_5177_1_394 e)

@[reducible] noncomputable def ec99905_5177_1_522 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) ec99905_5177_1_83 ec99905_5177_1_182 (ec99905_5177_1_458 e)

@[reducible] noncomputable def ec99905_5177_1_528 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_88) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) ec99905_5177_1_88 (ec99905_5177_1_214 e) ec99905_5177_1_459

@[reducible] noncomputable def ec99905_5177_1_529 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_53 (ec99905_5177_1_378 e) (ec99905_5177_1_421 e)

@[reducible] noncomputable def ec99905_5177_1_531 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_529 e)

@[reducible] noncomputable def ec99905_5177_1_535 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) ec99905_5177_1_7 (ec99905_5177_1_430 e) (ec99905_5177_1_406 e)

@[reducible] noncomputable def ec99905_5177_1_536 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325200) ec99905_5177_1_78 (ec99905_5177_1_197 e) (ec99905_5177_1_498 e)

@[reducible] noncomputable def ec99905_5177_1_542 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_102) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) ec99905_5177_1_102 (ec99905_5177_1_97 e) (ec99905_5177_1_528 e)

@[reducible] noncomputable def ec99905_5177_1_547 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_104) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) ec99905_5177_1_104 (ec99905_5177_1_222 e) (ec99905_5177_1_522 e)

@[reducible] noncomputable def ec99905_5177_1_550 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_53 (ec99905_5177_1_529 e) (ec99905_5177_1_297 e)

@[reducible] noncomputable def ec99905_5177_1_552 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_118) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) ec99905_5177_1_118 (ec99905_5177_1_101 e) (ec99905_5177_1_542 e)

@[reducible] noncomputable def ec99905_5177_1_553 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_550 e)

@[reducible] noncomputable def ec99905_5177_1_556 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) ec99905_5177_1_27 (ec99905_5177_1_296 e) (ec99905_5177_1_535 e)

@[reducible] noncomputable def ec99905_5177_1_558 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_115) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325200) ec99905_5177_1_115 (ec99905_5177_1_222 e) (ec99905_5177_1_536 e)

@[reducible] noncomputable def ec99905_5177_1_560 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_122) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) ec99905_5177_1_122 (ec99905_5177_1_101 e) (ec99905_5177_1_547 e)

@[reducible] noncomputable def ec99905_5177_1_568 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_124) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325200) ec99905_5177_1_124 ec99905_5177_1_182 (ec99905_5177_1_558 e)

@[reducible] noncomputable def ec99905_5177_1_569 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) ec99905_5177_1_138 (ec99905_5177_1_216 e) (ec99905_5177_1_552 e)

@[reducible] noncomputable def ec99905_5177_1_571 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_139) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) ec99905_5177_1_139 (ec99905_5177_1_230 e) (ec99905_5177_1_560 e)

@[reducible] noncomputable def ec99905_5177_1_576 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) ec99905_5177_1_54 (ec99905_5177_1_372 e) (ec99905_5177_1_556 e)

@[reducible] noncomputable def ec99905_5177_1_577 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_147) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) ec99905_5177_1_147 (ec99905_5177_1_61 e) (ec99905_5177_1_569 e)

@[reducible] noncomputable def ec99905_5177_1_581 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_135) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325200) ec99905_5177_1_135 (ec99905_5177_1_158 e) (ec99905_5177_1_568 e)

@[reducible] noncomputable def ec99905_5177_1_582 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_152) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) ec99905_5177_1_152 (ec99905_5177_1_197 e) (ec99905_5177_1_571 e)

@[reducible] noncomputable def ec99905_5177_1_583 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) ec99905_5177_1_82 (ec99905_5177_1_192 e) (ec99905_5177_1_576 e)

@[reducible] noncomputable def ec99905_5177_1_584 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_153) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325200) ec99905_5177_1_153 (ec99905_5177_1_68 e) (ec99905_5177_1_581 e)

@[reducible] noncomputable def ec99905_5177_1_587 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_162) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) ec99905_5177_1_162 (ec99905_5177_1_217 e) (ec99905_5177_1_577 e)

@[reducible] noncomputable def ec99905_5177_1_592 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e)

@[reducible] noncomputable def ec99905_5177_1_605 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_167) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) ec99905_5177_1_167 (ec99905_5177_1_214 e) (ec99905_5177_1_582 e)

@[reducible] noncomputable def ec99905_5177_1_607 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_107) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) ec99905_5177_1_107 (ec99905_5177_1_323 e) (ec99905_5177_1_583 e)

@[reducible] noncomputable def ec99905_5177_1_609 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_176) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) ec99905_5177_1_176 ec99905_5177_1_188 (ec99905_5177_1_587 e)

@[reducible] noncomputable def ec99905_5177_1_611 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_183) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) ec99905_5177_1_183 (ec99905_5177_1_97 e) (ec99905_5177_1_605 e)

@[reducible] noncomputable def ec99905_5177_1_616 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e)

@[reducible] noncomputable def ec99905_5177_1_625 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_128) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) ec99905_5177_1_128 (ec99905_5177_1_189 e) (ec99905_5177_1_607 e)

@[reducible] noncomputable def ec99905_5177_1_630 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_134) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) ec99905_5177_1_134 (ec99905_5177_1_165 e) (ec99905_5177_1_625 e)

@[reducible] noncomputable def ec99905_5177_1_631 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_198) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) ec99905_5177_1_198 (ec99905_5177_1_216 e) (ec99905_5177_1_611 e)

@[reducible] noncomputable def ec99905_5177_1_634 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_145) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) ec99905_5177_1_145 (ec99905_5177_1_140 e) (ec99905_5177_1_630 e)

@[reducible] noncomputable def ec99905_5177_1_635 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_229) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) ec99905_5177_1_229 (ec99905_5177_1_61 e) (ec99905_5177_1_631 e)

@[reducible] noncomputable def ec99905_5177_1_637 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_236) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) ec99905_5177_1_236 (ec99905_5177_1_68 e) (ec99905_5177_1_635 e)

@[reducible] noncomputable def ec99905_5177_1_639 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_168) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) ec99905_5177_1_168 (ec99905_5177_1_312 e) (ec99905_5177_1_634 e)

@[reducible] noncomputable def ec99905_5177_1_644 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)

@[reducible] noncomputable def ec99905_5177_1_656 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_178) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) ec99905_5177_1_178 (ec99905_5177_1_271 e) (ec99905_5177_1_639 e)

@[reducible] noncomputable def ec99905_5177_1_662 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_203) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) ec99905_5177_1_203 (ec99905_5177_1_553 e) (ec99905_5177_1_656 e)

@[reducible] noncomputable def ec99905_5177_1_667 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_227) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) ec99905_5177_1_227 (ec99905_5177_1_531 e) (ec99905_5177_1_662 e)

@[reducible] noncomputable def ec99905_5177_1_668 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_235) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) ec99905_5177_1_235 (ec99905_5177_1_313 e) (ec99905_5177_1_667 e)

@[reducible] noncomputable def ec99905_5177_1_673 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)

@[reducible] noncomputable def ec99905_5981_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_3 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_5981_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_5981_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_5981_1_5

@[reducible] noncomputable def ec99905_5981_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_2

@[reducible] noncomputable def ec99905_5981_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_5981_1_4

@[reducible] noncomputable def ec99905_5981_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5981_1_9

@[reducible] noncomputable def ec99905_5981_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_5981_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_5981_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_5981_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_5981_1_1

@[reducible] noncomputable def ec99905_5981_1_21 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_3 e)

@[reducible] noncomputable def ec99905_5981_1_24 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_8 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_5981_1_25 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_5981_1_26 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_8 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_5981_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5981_1_16

@[reducible] noncomputable def ec99905_5981_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_5981_1_20

@[reducible] noncomputable def ec99905_5981_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_14

@[reducible] noncomputable def ec99905_5981_1_32 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_5981_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_5981_1_13

@[reducible] noncomputable def ec99905_5981_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5981_1_25

@[reducible] noncomputable def ec99905_5981_1_39 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_26 e)

@[reducible] noncomputable def ec99905_5981_1_43 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_24 e)

@[reducible] noncomputable def ec99905_5981_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_30

@[reducible] noncomputable def ec99905_5981_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5981_1_28

@[reducible] noncomputable def ec99905_5981_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_5981_1_29

@[reducible] noncomputable def ec99905_5981_1_58 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_5981_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_47

@[reducible] noncomputable def ec99905_5981_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_5981_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651836) (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 590295810358705651836))

@[reducible] noncomputable def ec99905_5981_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_5981_1_69 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_5981_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_59

@[reducible] noncomputable def ec99905_5981_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_78

@[reducible] noncomputable def ec99905_5981_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_83

@[reducible] noncomputable def ec99905_5981_1_96 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_69 (ec99905_5981_1_24 e)

@[reducible] noncomputable def ec99905_5981_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_90

@[reducible] noncomputable def ec99905_5981_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_5981_1_110 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_96 e ec99905_5981_1_17

@[reducible] noncomputable def ec99905_5981_1_114 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_96 e ec99905_5981_1_18

@[reducible] noncomputable def ec99905_5981_1_118 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_69 (ec99905_5981_1_26 e) ec99905_5981_1_19

@[reducible] noncomputable def ec99905_5981_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5981_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_5981_1_9 ec99905_5981_1_35 ec99905_5981_1_58

@[reducible] noncomputable def ec99905_5981_1_121 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_5981_1_118 e)

@[reducible] noncomputable def ec99905_5981_1_123 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_110 e)

@[reducible] noncomputable def ec99905_5981_1_124 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_118 e)

@[reducible] noncomputable def ec99905_5981_1_125 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_114 e)

@[reducible] noncomputable def ec99905_5981_1_130 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_121 e)

@[reducible] noncomputable def ec99905_5981_1_150 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_32 (ec99905_5981_1_110 e) (ec99905_5981_1_3 e)

@[reducible] noncomputable def ec99905_5981_1_151 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_32 (ec99905_5981_1_114 e) (ec99905_5981_1_3 e)

@[reducible] noncomputable def ec99905_5981_1_152 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_5981_1_150 e)

@[reducible] noncomputable def ec99905_5981_1_154 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_5981_1_151 e)

@[reducible] noncomputable def ec99905_5981_1_157 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_150 e)

@[reducible] noncomputable def ec99905_5981_1_160 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_151 e)

@[reducible] noncomputable def ec99905_5981_1_161 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_152 e)

@[reducible] noncomputable def ec99905_5981_1_163 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_154 e)

@[reducible] noncomputable def ec99905_5981_1_164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_5981_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_5981_1_4 ec99905_5981_1_108 ec99905_5981_1_67

@[reducible] noncomputable def ec99905_5981_1_167 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec99905_5981_1_150 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_5981_1_168 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_5981_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_5981_1_5 (ec99905_5981_1_124 e) ec99905_5981_1_63

@[reducible] noncomputable def ec99905_5981_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_5981_1_15 ec99905_5981_1_164

@[reducible] noncomputable def ec99905_5981_1_176 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651836) ec99905_5981_1_2 (ec99905_5981_1_157 e) ec99905_5981_1_66

@[reducible] noncomputable def ec99905_5981_1_180 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5981_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_5981_1_16 (ec99905_5981_1_124 e) ec99905_5981_1_120

@[reducible] noncomputable def ec99905_5981_1_181 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_5981_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_5981_1_13 (ec99905_5981_1_39 e) (ec99905_5981_1_168 e)

@[reducible] noncomputable def ec99905_5981_1_192 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e)

@[reducible] noncomputable def ec99905_5981_1_200 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_5981_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_5981_1_1 (ec99905_5981_1_163 e) (ec99905_5981_1_167 e)

@[reducible] noncomputable def ec99905_5981_1_202 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651836) ec99905_5981_1_14 (ec99905_5981_1_123 e) (ec99905_5981_1_176 e)

@[reducible] noncomputable def ec99905_5981_1_203 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5981_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_5981_1_28 ec99905_5981_1_108 (ec99905_5981_1_180 e)

@[reducible] noncomputable def ec99905_5981_1_205 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651836) ec99905_5981_1_30 (ec99905_5981_1_21 e) (ec99905_5981_1_202 e)

@[reducible] noncomputable def ec99905_5981_1_209 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e)

@[reducible] noncomputable def ec99905_5981_1_217 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_5981_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_5981_1_20 (ec99905_5981_1_151 e) (ec99905_5981_1_200 e)

@[reducible] noncomputable def ec99905_5981_1_222 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651836) ec99905_5981_1_47 (ec99905_5981_1_160 e) (ec99905_5981_1_205 e)

@[reducible] noncomputable def ec99905_5981_1_224 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_5981_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_5981_1_29 (ec99905_5981_1_161 e) (ec99905_5981_1_217 e)

@[reducible] noncomputable def ec99905_5981_1_228 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e)

@[reducible] noncomputable def ec99905_5981_1_231 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651836) ec99905_5981_1_59 (ec99905_5981_1_125 e) (ec99905_5981_1_222 e)

@[reducible] noncomputable def ec99905_5981_1_233 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651836) ec99905_5981_1_78 (ec99905_5981_1_43 e) (ec99905_5981_1_231 e)

@[reducible] noncomputable def ec99905_5981_1_236 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651836) ec99905_5981_1_83 (ec99905_5981_1_130 e) (ec99905_5981_1_233 e)

@[reducible] noncomputable def ec99905_5981_1_239 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) ec99905_5981_1_90) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651836) ec99905_5981_1_90 (ec99905_5981_1_118 e) (ec99905_5981_1_236 e)

@[reducible] noncomputable def ec99905_5981_1_243 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e)

@[reducible] noncomputable def ec99905_6225_1_3 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_6225_1_6 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_6225_1_15 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_6225_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_Batcher
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g. section Network is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

section

namespace OAI.NumberTheory.Transcendence.Batcher

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

section Network

/-- A contiguous block of records in the network. -/
abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α

theorem double_width (b : ℕ) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- Read the first half of a block. -/
def lo {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i, by rw [double_width]; omega⟩

/-- Read the second half of a block. -/
def hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i + 2 ^ b, by rw [double_width]; omega⟩

/-- Write the two halves of a block. -/
def join {b : ℕ} {α : Type*} (x y : Wires b α) (i : Fin (2 ^ (b + 1))) : α :=
  if h : (i : ℕ) < 2 ^ b then x ⟨i, h⟩
  else y ⟨i - 2 ^ b, by have := double_width b; have := i.isLt; omega⟩

@[simp] theorem lo_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    lo (join x y) = x := by funext i; simp [lo, join, i.isLt]

@[simp] theorem hi_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    hi (join x y) = y := by funext i; simp [hi, join]

@[simp] theorem join_lo_hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) :
    join (lo x) (hi x) = x := by
  funext i
  simp only [join, lo, hi]
  split <;> congr 1
  apply Fin.ext
  change i.val - 2 ^ b + 2 ^ b = i.val
  omega

variable {α : Type*} [LinearOrder α]

/-- Value written at the smaller index of a comparator. -/
def lower (up : Bool) (x y : α) : α := if up then min x y else max x y

/-- Value written at the larger index of a comparator. -/
def upper (up : Bool) (x y : α) : α := if up then max x y else min x y

/-- One merge phase. The two recursive calls are parallel disjoint blocks. -/
def merge : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x =>
    join (merge b up (fun i ↦ lower up (lo x i) (hi x i)))
      (merge b up (fun i ↦ upper up (lo x i) (hi x i)))

/-- Sort a block, with ascending order requested by `true`. -/
def sort : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x => merge (b + 1) up (join (sort b true (lo x)) (sort b false (hi x)))

end Network

/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

section Pulse

/-- A periodic sequence whose first `ones` positions after shifting are true. -/
def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)

end Pulse

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

section Correct

/-- The Boolean block with `k` ones in the specified order. -/
def orderedBits (b : ℕ) (up : Bool) (k : ℕ) : Wires b Bool :=
  fun i ↦ if up then decide (2 ^ b - k ≤ i.val) else decide (i.val < k)

end Correct

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

section Routing

/-- The comparator partner of an array index in a layer with stride `2^j`. -/
def partner (j x : ℕ) : ℕ := x ^^^ 2 ^ j

@[simp] theorem partner_partner (j x : ℕ) : partner j (partner j x) = x :=
  Nat.xor_xor_cancel_right x (2 ^ j)

/-- A comparator partner is a valid position in the same power-of-two array. -/
theorem partner_lt {b j x : ℕ} (hx : x < 2 ^ b) (hj : j < b) : partner j x < 2 ^ b :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)

end Routing

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

section Layers

variable {α : Type*}

/-- Read an aligned block of `2^k` records from the global array. -/
def block (k site : ℕ) (x : ℕ → α) : Wires k α := fun i ↦ x (site * 2 ^ k + i)

variable [LinearOrder α]

/-- A layer with stride `2^j`. The direction function is shared by the
positions of each block being merged. -/
def comparatorLayer (j : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (i : ℕ) : α :=
  let p := partner j i
  if i < p then lower (direction i) (x i) (x p) else upper (direction i) (x p) (x i)

/-- Strides in a phase are applied from `2^(k-1)` down to one. -/
def runStrides : ℕ → (ℕ → Bool) → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | k + 1, direction, x => runStrides k direction (comparatorLayer k direction x)

/-- Even-numbered blocks in phase `a` are ascending. -/
def phaseDirection (a i : ℕ) : Bool := decide ((i / 2 ^ a) % 2 = 0)

@[simp] theorem phaseDirection_block (a site : ℕ) {i : ℕ} (hi : i < 2 ^ a) :
    phaseDirection a (site * 2 ^ a + i) = decide (site % 2 = 0) := by
  simp [phaseDirection, Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hi]

/-- Execute phases one through `a`, choosing the comparator directions
from the global block numbers. -/
def runPhases : ℕ → (ℕ → α) → (ℕ → α)
  | 0, x => x
  | a + 1, x => runStrides (a + 1) (phaseDirection (a + 1)) (runPhases a x)

end Layers

/-! ## Explicit-layer API -/

variable {α : Type*} [LinearOrder α]

structure Layer (b : ℕ) where
  j : Fin b
  a : ℕ

variable {b : ℕ}

def xorBit (j : Fin b) (i : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨partner j i, partner_lt i.isLt j.isLt⟩

def Layer.minSel (l : Layer b) (i : ℕ) : Bool :=
  (i.testBit l.j == i.testBit l.a)

def advance (x : Wires b α) (l : Layer b) : Wires b α :=
  fun i =>
    let a := x i
    let b := x (xorBit l.j i)
    if l.minSel i then min a b else max a b

def firstBlock (b : ℕ) {σ : Type*} (x : ℕ → σ) : Wires b σ := fun i => x i

def strides (b a : ℕ) : (k : ℕ) → k ≤ b → List (Layer b)
  | 0, _ => []
  | k+1, h => ⟨⟨k,h⟩,a⟩ :: strides b a k (by omega)

@[simp] theorem length_strides (a k : ℕ) (h : k ≤ b) :
    (strides b a k h).length = k := by
  induction k <;> simp [strides, *]

def phases (b : ℕ) : (a : ℕ) → a ≤ b → List (Layer b)
  | 0, _ => []
  | a+1, h => phases b a (by omega) ++ strides b (a+1) (a+1) h

theorem length_phases (a : ℕ) (h : a ≤ b) :
    (phases b a h).length ≤ a ^ 2 := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases,List.length_append,length_strides]
    apply (Nat.add_le_add_right (ih (by omega)) _).trans
    rw [pow_two,pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

def layers (b : ℕ) : List (Layer b) := phases b b le_rfl

theorem length_layers (b : ℕ) : (layers b).length ≤ b ^ 2 := length_phases _ _

def logbook (x : Wires b α) (i : Fin ((layers b).length + 1)) : Wires b α :=
  ((layers b).take i).foldl advance x

@[simp] theorem logbook_first (x : Wires b α) : logbook x 0 = x := by simp [logbook]

theorem logbook_succ (x : Wires b α) (i : Fin (layers b).length) :
    logbook x i.succ = advance (logbook x i.castSucc) ((layers b).get i) := by
  simp only [logbook, Fin.val_succ, Fin.val_castSucc,
    List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
  rfl

end OAI.NumberTheory.Transcendence.Batcher
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_MvPolynomial_Hasse
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hasse derivatives of multivariate polynomials

General-purpose API for Taylor expansion in several variables over an
arbitrary commutative semiring. Includes the multi-index binomial coefficients
`Finsupp.choose`.

* `MvPolynomial.hasseSeries`: universal expansion `p ↦ p(X + Y)`.
* `MvPolynomial.hasse k`: the `Y^k` coefficient, as a linear map. Explicit
  formulas `hasse_monomial`, `coeff_hasse`, `hasse_mul`, `hasse_hasse`.
* `MvPolynomial.eval₂Hom_add_vars`: Taylor expansion at arbitrary values in
  a commutative semiring.
* `MvPolynomial.translate`: translation of variables by a constant vector;
  coefficients via Hasse derivatives.
-/

section
noncomputable section

variable {σ : Type*}

namespace Finsupp

/-- Induct on multi-indices one coordinate increment at a time. -/
@[elab_as_elim] theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm

/-- The product of the coordinatewise binomial coefficients.
In particular, zero unless `k ≤ n`. -/
def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose

variable (n k : σ →₀ ℕ)

theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _

@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]

variable {n k}

theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi

@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)

variable (n k)

theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]

end Finsupp

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)

/-- `hasseSeries p` is `p(X + Y)` as a polynomial in `Y` with coefficients
polynomials in `X`. -/
def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i

@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..

@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..

/-- The multivariate Hasse derivative indexed by `k`. -/
def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap

@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl

@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff

theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]

theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]

theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]

theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]

section Translate

/-- Translate the variables by a constant vector. -/
def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i

variable (a b : σ → R)

@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..

@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..

@[simp] theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp

theorem eval₂Hom_translate (f : R →+* S) (b : σ → S) :
    eval₂Hom f b (translate a p) = eval₂Hom f (f ∘ a + b) p := by
  rw [translate, eval₂Hom_bind₁]
  simp
  rfl

theorem eval_translate : eval b (translate a p) = eval (a + b) p :=
  eval₂Hom_translate p a (RingHom.id R) b

theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]

theorem coeff_translate_monomial (c : R) :
    coeff k (translate a (monomial n c)) =
      (n.choose k * c) * (n - k).prod fun i j => a i ^ j := by
  rw [coeff_translate, hasse_monomial, eval_monomial]

end Translate

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Diagonal_GrammarSocket
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soup calculus for the tensor-network diagonal

We work with multisets ("soups") of local records with sockets. A soup
balances if the multiset of sockets is invariant under swap; this is
an additive constraint. A soup can be replayed by arranging its records
on a port graph respecting matches. In our applications, local certificates
imply injective sockets in every such arrangement.

This file gives:

* a presentation calculus via `Multiset.tab`, for working with multisets
  as families up to unique or nonunique reindexing;
* the equivalence of balancing and realizability;
* local environments as sockets.
-/

section

noncomputable section

namespace Multiset

variable {I J X Y : Type*}

/-- Tabulate a family as a multiset. Uses `Finite` rather than `Fintype`. -/
def tab [Finite I] (f : I → X) : Multiset X :=
  let _ := Fintype.ofFinite I
  Finset.univ.val.map f

theorem tab_def [Fintype I] (f : I → X) : tab f = Finset.univ.val.map f := by
  rw [tab]
  congr!

theorem tab_eq_sum [Fintype I] (f : I → X) : tab f = ∑ i, ({f i} : Multiset X) := by
  rw [tab_def, Finset.sum_eq_multiset_sum]
  symm
  convert sum_map_singleton (Finset.univ.val.map f) using 1
  all_goals try with_reducible_and_instances rfl
  rw [map_map]; rfl

@[to_additive]
theorem prod_tab [Fintype I] [CommMonoid X] (f : I → X) : (tab f).prod = ∏ i, f i := by
  rw [tab_def]; rfl

variable [Finite I] [Finite J]

@[simp]
theorem map_tab (f : I → X) (g : X → Y) : (tab f).map g = tab (fun i => g (f i)) :=
  map_map ..

@[simp]
theorem mem_tab {f : I → X} {x : X} : x ∈ tab f ↔ ∃ i, f i = x := by
  simp [tab]

@[simp]
theorem card_tab (f : I → X) : card (tab f) = Nat.card I := by
  let := Fintype.ofFinite I
  simp [tab_def, Nat.card_eq_fintype_card]

theorem nodup_tab {f : I → X} : Nodup (tab f) ↔ Function.Injective f := by
  let := Fintype.ofFinite I
  simp [tab_def, nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]

theorem count_tab [DecidableEq X] (f : I → X) (x : X) :
    count x (tab f) = Nat.card {i // f i = x} := by
  let := Fintype.ofFinite I
  simp [tab_def, count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm (a := x)]
  rfl

theorem tab_reindex (e : I ≃ J) (g : J → X) : tab (fun i => g (e i)) = tab g := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, tab_eq_sum]
  exact e.sum_comp (fun j => {g j})

theorem tab_eq_iff {f : I → X} {g : J → X} :
    tab f = tab g ↔ ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    classical
    have hall (x : X) : Nat.card {i // f i = x} = Nat.card {j // g j = x} := by
      rw [← count_tab, ← count_tab, h]
    let E (x : X) := Classical.choice (Finite.card_eq.mp (hall x))
    exact ⟨Equiv.ofFiberEquiv E, fun i => (Equiv.ofFiberEquiv_map E i).symm⟩
  · rintro ⟨e, h⟩
    rw [funext h, tab_reindex]

universe u

theorem exists_tab {Z : Type u} (m : Multiset Z) :
    ∃ (I : Type u) (_ : Fintype I) (f : I → Z), tab f = m := by
  classical
  refine ⟨m, inferInstance, (fun a => ↑a), ?_⟩
  rw [tab_def]
  exact m.map_univ_coe

/-- Re-align a lifted multiset to a chosen presentation. -/
theorem exists_tab_of_map_eq {p : Y → X} {m : Multiset Y} {f : I → X}
    (h : m.map p = tab f) :
    ∃ g : I → Y, tab g = m ∧ ∀ i, p (g i) = f i := by
  obtain ⟨J, _, g, rfl⟩ := exists_tab m
  rw [map_tab] at h
  obtain ⟨e,he⟩ := tab_eq_iff.mp h.symm
  exact ⟨(g <| e ·), tab_reindex .., fun i => (he i).symm⟩

theorem tab_ext {f : I → X} (hf : Function.Injective f) {p : Y → X}
    {g k : I → Y} (hg : ∀ i, p (g i) = f i) (hk : ∀ i, p (k i) = f i)
    (h : tab g = tab k) : g = k := by
  obtain ⟨e,he⟩ := tab_eq_iff.mp h
  funext i
  have : e i = i := hf <| by rw [← hk, ← he, hg]
  rw [he, this]

theorem tab_sigma {K : I → Type*} [∀ i, Finite (K i)] (f : Sigma K → X) :
    tab f = (tab fun i => tab fun j => f ⟨i,j⟩).sum := by
  let := Fintype.ofFinite I
  let (i : I) := Fintype.ofFinite (K i)
  rw [tab_eq_sum, sum_tab, Fintype.sum_sigma]
  simp_rw [tab_eq_sum]

theorem tab_prod (f : I × J → X) :
    tab f = (tab fun i => tab fun j => f (i,j)).sum := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, sum_tab, Fintype.sum_prod_type]
  simp_rw [tab_eq_sum]

theorem filter_tab (p : X → Prop) [DecidablePred p] (f : I → X) :
    (tab f).filter p = tab (fun i : {i // p (f i)} => f i) := by
  let := Fintype.ofFinite I
  rw [tab_def, tab_def, filter_map]
  exact (Finset.univ_val_map_subtype_restrict f (p ∘ f)).symm

/-- A balanced tabulation can be paired involutively. -/
theorem tab_involutive {s : X → X} (hs : Function.Involutive s) {f : I → X}
    (h : tab f = tab (s ∘ f)) :
    ∃ g : I → I, Function.Involutive g ∧ ∀ i, f (g i) = s (f i) := by
  classical
  have hc (x : X) : Nat.card {i // f i = x} = Nat.card {i // f i = s x} := by
    rw [← count_tab f (s x), h, count_tab]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => hs.injective.eq_iff.symm))
  -- rank copies of each key
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun x => Finite.equivFin {i // f i = x})
  have fst (i : I) : (e i).1 = f i := rfl
  let flip (p : (x : X) × Fin (Nat.card {i // f i = x})) :
      (x : X) × Fin (Nat.card {i // f i = x}) := ⟨s p.1, Fin.cast (hc _) p.2⟩
  have flip2 : Function.Involutive flip := by
    intro p
    apply Sigma.ext (hs p.1)
    exact (Fin.heq_ext_iff (congrArg (fun x => Nat.card {i // f i = x}) (hs p.1))).mpr rfl
  refine ⟨(e.symm <| flip <| e ·), ?_, fun i => ?_⟩
  · simp [Function.Involutive, flip2 _]
  · rw [← fst, Equiv.apply_symm_apply]
    rfl

end Multiset
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Diagonal_Soup
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction with a uniform tensor at each processor of
  a hypercube, thick cable on each edge, with a weighted sum over "pins".
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called "charges". (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same external `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

section
noncomputable section

namespace Multiset

/-! Convenience lemmas: at most `(Nat.card α+1)^n` multisets of
cardinality ≤ n. -/

variable {α : Type*}

def encoderOfCardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ (Fin n → Option α) where
  toFun m i := m.val.toList[i.val]?
  inj' := by
    rintro ⟨m,hm⟩ ⟨m',hm'⟩ he
    apply Subtype.ext
    change m = m'
    suffices hl : m.toList = m'.toList by
      rw [← m.coe_toList, ← m'.coe_toList, hl]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · have := h m hm
      have := h m' hm'
      rw [List.getElem?_eq_none (by rw [length_toList]; omega),
          List.getElem?_eq_none (by rw [length_toList]; omega)]

end Multiset
end
end
end


