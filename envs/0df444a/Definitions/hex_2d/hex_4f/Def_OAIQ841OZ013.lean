-- Prove2me | Definitions.hex_2d.hex_4f.Def_OAIQ841OZ013
-- name    : OAIQ841OZ013
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T11:44:41.519051+00:00
-- url     : https://prove2.me/theorems/2d4fc9db-b6bd-5d6f-bf68-5a0cbb4910bb
-- title:
--   Definitions bundle OAIQ841OZ013 of the split of OpenAI, Algebraic independence of odd zeta values
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1661 declarations of OpenAI's Lean: 1644 definitions, 5 inductive types or structures and 12 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierProof.Clip`, `OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierProof.Mark`, `OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierProof.Square`, `OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierProof.Tiny`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Trim.groupWeights`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Trim.raw`, `OAI.NumberTheory.Transcendence.IsBC.extend`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10000`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10001`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10002`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10003`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10004`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10005`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10006`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10007`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10008`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10009`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1001`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10010`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10011`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10012`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10013`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10014`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10015`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10016`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10017`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10018`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10019`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10020`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10021`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10022`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10023`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10024`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10025`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10026`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10027`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10028`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10029`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10030`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10031` and 1609 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Curves_Localization_Carrier`, `Transcendence_Curves_Localization_Packet`, `Transcendence_Geo_QC_BaseChangeExact`, `Transcendence_MixedTate_Actor_Reflection`, `Transcendence_MixedTate_LoopD_Scales`, `Transcendence_Mobile_Scales`, `Transcendence_Mobile_Spec`, `Transcendence_Tensor_Diagonal_HostVerify`, `Transcendence_Tensor_Diagonal_PhaseBOutput`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_PhaseBSlabs`, `Transcendence_Tensor_Diagonal_SeparatorConstruction`, `Transcendence_Tensor_Diagonal_SeparatorFast`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SeparatorTree`.
--
--   **Imports.** It imports the bundles `OAIQ841OZ008`, `OAIQ841OZ009` and `OAIQ841OZ010` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ841OZ017`, `OAIQ841OZ018` and `OAIQ841OZ019`; the statements `OAI_NumberTheory_Transcendence_LoopD_WorldLaw_assemblyStep`, `OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Machine_Small_opBound`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.Small.opBound_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_cap_pos`, `OAI.NumberTheory.Transcendence.Mobile.Layout.cap_pos_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_chips_fit`, `OAI.NumberTheory.Transcendence.Mobile.Layout.chips_fit_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_dye_le`, `OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ideal_bound`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ideal_bound_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_nudge_bound`, `OAI.NumberTheory.Transcendence.Mobile.Layout.nudge_bound_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_shift_le`, `OAI.NumberTheory.Transcendence.Mobile.Layout.shift_le_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_toll_le`, `OAI_NumberTheory_Transcendence_Mobile_Layout_toll_to_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.toll_to_quota_s841`, `OAI_NumberTheory_Transcendence_Mobile_MobilePrinciple_assembled`, `OAI_NumberTheory_Transcendence_Mobile_MobilePrinciple_assemblyStep`, `OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_charge_emits`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.charge_emits_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_mix_fast`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.mix_fast_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_value_eq`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_value_near`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.value_near_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_emissions_guessed`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.emissions_guessed_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_test_sorted`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_sorted_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_wt_easy` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.wt_easy_s841`; the proofs of `OAI_NumberTheory_Transcendence_Curves_Continuation_ContinuationClaim_assembled`, `OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled_s841`, `OAI_NumberTheory_Transcendence_Curves_ProGalois_assembled`, `OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled_s841`, `OAI_NumberTheory_Transcendence_LoopD_DQual_assembled`, `OAI.NumberTheory.Transcendence.LoopD.DQual.assembled_s841`, `OAI_NumberTheory_Transcendence_LoopD_WorldLaw_assemblyStep`, `OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_MixedTate_Hoffman_ActorAssembly_assemblyStep`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Machine_Small_opBound`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.Small.opBound_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_cap_pos`, `OAI.NumberTheory.Transcendence.Mobile.Layout.cap_pos_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_chips_fit`, `OAI.NumberTheory.Transcendence.Mobile.Layout.chips_fit_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_degree_lt_edge`, `OAI_NumberTheory_Transcendence_Mobile_Layout_s_le_ell`, `OAI_NumberTheory_Transcendence_Mobile_MobilePrinciple_assembled`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_CompressionImpliesPhaseA_assembled`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_CompressionImpliesPhaseB_assembled`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_verifier_fast`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.verifier_fast_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_NoCrossing_assembled`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_PatchImpliesCompression_assembled`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_charge_emits`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.charge_emits_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_mix_fast`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.mix_fast_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_obtain_stage`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.obtain_stage_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_value_eq`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_value_near`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.value_near_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_emissions_guessed`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.emissions_guessed_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_test_sorted`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_sorted_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_wt_easy` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.wt_easy_s841`.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Hom.Set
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
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructible
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Pi
import Definitions.hex_88.hex_30.Def_OAIQ841OZ008
import Definitions.hex_cc.hex_24.Def_OAIQ841OZ009
import Definitions.hex_01.hex_87.Def_OAIQ841OZ010

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Carrier
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A polynomial-size alphabet of loops

Proves `CarrierClaim`. Each point is assigned a marker on a finite
mesh, in a controlled fashion: points in the core have nearby markers;
tiny edges (even outside the core) become edges between markers, with
a commuting transport square. Each general edge is a product of
32 tiny ones.

To construct the markers we project radially onto a circle when very
far out or very close to a puncture. This leaves every point deep in
the core, from which we discretize. Tiny edges near ends hence have
nearby projections and are sent to edges.

## Preliminaries on grids and refinement

Metric estimates for `GridPoint`; `Short.refine`, refining polygons
on specified mesh.
-/

noncomputable section

open Set Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ}
variable {x y z : U A} {p : πpath x y}
variable {n m : ℕ} {R : ℝ}

namespace CarrierProof

/-! ## Radial projection -/

open AffineMap

variable {s : ℝ} {a u v : ℂ}

/-! ## Clipping -/

-- Clipping radii: slightly larger than 1/R and slightly smaller than R
local notation "small(" t ")" => (1 / t * 21 / 20)
local notation "big(" t ")" => (t * 19 / 20)

structure Clip (R : ℝ) (x : U A) (u : ℂ) : Prop where
  norm : ‖u‖ ≤ big(R)
  dist_ge (a : ℂ) : a ∈ A → small(R) ≤ dist u a
  hole (a : ℂ) : a ∈ A → dist (x : ℂ) a ≤ small(R) →
    u = rad small(R) a x
  far : big(R) ≤ ‖(x : ℂ)‖ → u = rad big(R) 0 x
  close : InCore R x → ∀ a ∈ A, dist (x : ℂ) u ≤ dist (x : ℂ) a / 10

/-! ## Grid markers -/

structure Mark (R : ℝ) (x : U A) where
  pt : U A
  grid : GridPoint ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊ pt
  c : ℂ
  clip : Clip R x c
  snap : dist c (pt : ℂ) ≤ 1 / R / 100
  core : InCore R pt

/-- A scale-free tiny edge. -/
structure Tiny (x y : U A) : Prop where
  left {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (x : ℂ) a / 32
  right {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (y : ℂ) a / 32

structure Square (M : Mark R x) (N : Mark R y) : Prop where
  edge : Edge R M.pt N.pt
  hull : ∃ s : Set ℂ, Convex ℝ s ∧ s ⊆ U A ∧
    (x : ℂ) ∈ s ∧ (y : ℂ) ∈ s ∧ (M.pt : ℂ) ∈ s ∧ (N.pt : ℂ) ∈ s

/-! ## Bounded paths to the markers -/

/-! ## Alphabet -/

end CarrierProof

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Packet
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative localization

Complete the kernel construction.

* Path length estimate on the trimmed region, linear in disc depth.
* Test growth bound, analyticity of pushforward, polynomialization.
* Depth cutoff for the packet. Group the finite weights into the
  required path weights.
-/

noncomputable section

open Set Metric Filter
open Real (exp)

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

namespace Trim

open Disc Poincare

variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}

/-! ## Two motion lemmas -/

/-! ## Group the weights -/

variable {x y : U A} (m : Model (domain A R T) R h x)

def groupWeights (s : Finset (Fiber m.f y)) : πpath x y →₀ ℂ :=
  ∑ i ∈ s, Finsupp.single (m.path i) (m.weight i.z)

def raw (y : U A) := groupWeights m (m.cut y (40*T))

end Trim

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_QC_BaseChangeExact
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact sequences and scalar extension

Five lemma, cokernels and friends in terms of `IsBC`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IsBC

open Function TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S]
variable {M₁ M₂ M₃ M₄ M₅ : Type*} {N₁ N₂ N₃ N₄ N₅ : Type*}
variable [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₅]
variable [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [AddCommGroup N₄] [AddCommGroup N₅]
variable [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄] [Module R M₅]
variable [Module S N₁] [Module S N₂] [Module S N₃] [Module S N₄] [Module S N₅]

section Algebra
variable [Algebra R S]

def extend (f : M₁ →ₛₗ[algebraMap R S] N₁) : S ⊗[R] M₁ →ₗ[S] N₁ :=
  (tensor R S M₁).lift f

end Algebra

end OAI.NumberTheory.Transcendence.IsBC
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Actor_Reflection
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complex conjugation and extending specialization to the full group

Path frames admit a direct reflection compatibility: complex conjugation
in the profinite Galois action is integral and realizes actual conjugation
on the periods. This lets us use transfer over a dense quadratic extension
to get specializations for all Galois elements over ℚ.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open scoped ComplexConjugate

namespace MixedTate.Hoffman.Arithmetic

open Curves Drive Matrix

open Arith.Local

variable {K : IntermediateField ℚ ℂ}
variable {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']

def cyclo : Gamma →* ℤ_[2] :=
  (Units.coeHom _).comp ((cycQ 2).comp (GK Q).subtype)

end MixedTate.Hoffman.Arithmetic

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-! ### The collapse game -/

variable [Fintype J] [DecidableEq J]

/-- The mobile sensor obstruction. -/
def MobilePrinciple : Prop :=
  ∃ S : ℕ,
    ∀ (B : Type) [Fintype B] [DecidableEq B] (c : Config), S ≤ c.s → c.Valid B →
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
      (Fintype.card J : ℝ) ≤ exp c.ℓ →
    ∀ (w : World B c J) (z : Samples B c), w.Good → z.Good (w.P false) →
    ∀ d : ℕ, (d : ℝ) ≤ c.maxDepth → ¬ Collapse w z d

/-! ### Amplified good behavior (for quantitation)

A variant less demanding on good precision versus grid separation.
The labels themselves must be very small, and the moves must permit a
second, finer localization (with larger frames) at the good parameters.
-/

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

namespace Engine

@[reducible] noncomputable def ec53842_1252_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2374304925357441124) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347696) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850108) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099293700140) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7229376401295482465134849740800) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_302 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166946304120) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_204

@[reducible] noncomputable def ec53842_1252_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2374304925357441124) ec53842_1252_1_3

@[reducible] noncomputable def ec53842_1252_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_55

@[reducible] noncomputable def ec53842_1252_1_357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_76

@[reducible] noncomputable def ec53842_1252_1_360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099293700140) ec53842_1252_1_110

@[reducible] noncomputable def ec53842_1252_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_203

@[reducible] noncomputable def ec53842_1252_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_105

@[reducible] noncomputable def ec53842_1252_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_169

@[reducible] noncomputable def ec53842_1252_1_377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53842_1252_1_91

@[reducible] noncomputable def ec53842_1252_1_380 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_205

@[reducible] noncomputable def ec53842_1252_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_187

@[reducible] noncomputable def ec53842_1252_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec53842_1252_1_223

@[reducible] noncomputable def ec53842_1252_1_393 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_134

@[reducible] noncomputable def ec53842_1252_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_1252_1_243

@[reducible] noncomputable def ec53842_1252_1_398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_274

@[reducible] noncomputable def ec53842_1252_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec53842_1252_1_211

@[reducible] noncomputable def ec53842_1252_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) ec53842_1252_1_302

@[reducible] noncomputable def ec53842_1252_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_130

@[reducible] noncomputable def ec53842_1252_1_410 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_245

@[reducible] noncomputable def ec53842_1252_1_413 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_170

@[reducible] noncomputable def ec53842_1252_1_414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_172

@[reducible] noncomputable def ec53842_1252_1_418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_277

@[reducible] noncomputable def ec53842_1252_1_420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_1252_1_224

@[reducible] noncomputable def ec53842_1252_1_424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_58

@[reducible] noncomputable def ec53842_1252_1_442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_299

@[reducible] noncomputable def ec53842_1252_1_444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_1252_1_59

@[reducible] noncomputable def ec53842_1252_1_446 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_306

@[reducible] noncomputable def ec53842_1252_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_168

@[reducible] noncomputable def ec53842_1252_1_465 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_200

@[reducible] noncomputable def ec53842_1252_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_266

@[reducible] noncomputable def ec53842_1252_1_476 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec53842_1252_1_264

@[reducible] noncomputable def ec53842_1252_1_477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_319

@[reducible] noncomputable def ec53842_1252_1_480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_9

@[reducible] noncomputable def ec53842_1252_1_494 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_84

@[reducible] noncomputable def ec53842_1252_1_505 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec53842_1252_1_284

@[reducible] noncomputable def ec53842_1252_1_506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_115

@[reducible] noncomputable def ec53842_1252_1_508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_35

@[reducible] noncomputable def ec53842_1252_1_512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec53842_1252_1_237

@[reducible] noncomputable def ec53842_1252_1_516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_31

@[reducible] noncomputable def ec53842_1252_1_525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_226

@[reducible] noncomputable def ec53842_1252_1_526 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_56

@[reducible] noncomputable def ec53842_1252_1_535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_268

@[reducible] noncomputable def ec53842_1252_1_540 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_255

@[reducible] noncomputable def ec53842_1252_1_544 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_288

@[reducible] noncomputable def ec53842_1252_1_631 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_494

@[reducible] noncomputable def ec53842_1252_1_633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_413

@[reducible] noncomputable def ec53842_1252_1_635 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec53842_1252_1_392

@[reducible] noncomputable def ec53842_1252_1_638 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_506

@[reducible] noncomputable def ec53842_1252_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_465

@[reducible] noncomputable def ec53842_1252_1_644 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_398

@[reducible] noncomputable def ec53842_1252_1_655 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_508

@[reducible] noncomputable def ec53842_1252_1_662 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_357

@[reducible] noncomputable def ec53842_1252_1_674 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_347

@[reducible] noncomputable def ec53842_1252_1_679 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_516

@[reducible] noncomputable def ec53842_1252_1_690 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_535

@[reducible] noncomputable def ec53842_1252_1_701 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_414

@[reducible] noncomputable def ec53842_1252_1_702 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_544

@[reducible] noncomputable def ec53842_1252_1_712 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_393

@[reducible] noncomputable def ec53842_1252_1_714 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_418

@[reducible] noncomputable def ec53842_1252_1_724 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_351

@[reducible] noncomputable def ec53842_1252_1_725 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_540

@[reducible] noncomputable def ec53842_1252_1_727 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_367

@[reducible] noncomputable def ec53842_1252_1_732 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_446

@[reducible] noncomputable def ec53842_1252_1_753 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_1252_1_444

@[reducible] noncomputable def ec53842_1252_1_767 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099293700140) ec53842_1252_1_360

@[reducible] noncomputable def ec53842_1252_1_772 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_410

@[reducible] noncomputable def ec53842_1252_1_779 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_362

@[reducible] noncomputable def ec53842_1252_1_788 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_442

@[reducible] noncomputable def ec53842_1252_1_805 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec53842_1252_1_512

@[reducible] noncomputable def ec53842_1252_1_809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_525

@[reducible] noncomputable def ec53842_1252_1_813 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_374

@[reducible] noncomputable def ec53842_1252_1_819 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_1252_1_396

@[reducible] noncomputable def ec53842_1252_1_827 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_424

@[reducible] noncomputable def ec53842_1252_1_828 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_480

@[reducible] noncomputable def ec53842_1252_1_829 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_409

@[reducible] noncomputable def ec53842_1252_1_833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_385

@[reducible] noncomputable def ec53842_1252_1_834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_416

@[reducible] noncomputable def ec53842_1252_1_835 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_459

@[reducible] noncomputable def ec53842_1252_1_847 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_469

@[reducible] noncomputable def ec53842_1252_1_926 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_753

@[reducible] noncomputable def ec53842_1252_1_1001 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_767

@[reducible] noncomputable def ec53842_1252_1_1004 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_655

@[reducible] noncomputable def ec53842_1252_1_1005 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_727

@[reducible] noncomputable def ec53842_1252_1_1007 :
    Nat :=
  ec53842_1252_1_926 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1008 :
    Nat :=
  ec53842_1252_1_1000 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1015 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_809

@[reducible] noncomputable def ec53842_1252_1_1019 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_690

@[reducible] noncomputable def ec53842_1252_1_1039 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_833

@[reducible] noncomputable def ec53842_1252_1_1045 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_638

@[reducible] noncomputable def ec53842_1252_1_1046 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_701

@[reducible] noncomputable def ec53842_1252_1_1047 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_829

@[reducible] noncomputable def ec53842_1252_1_1055 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_681

@[reducible] noncomputable def ec53842_1252_1_1059 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_679

@[reducible] noncomputable def ec53842_1252_1_1062 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_847

@[reducible] noncomputable def ec53842_1252_1_1068 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_725

@[reducible] noncomputable def ec53842_1252_1_1073 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_662

@[reducible] noncomputable def ec53842_1252_1_1075 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_643

@[reducible] noncomputable def ec53842_1252_1_1085 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768

@[reducible] noncomputable def ec53842_1252_1_1087 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_745

@[reducible] noncomputable def ec53842_1252_1_1095 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_779

@[reducible] noncomputable def ec53842_1252_1_1121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_732

@[reducible] noncomputable def ec53842_1252_1_1126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_702

@[reducible] noncomputable def ec53842_1252_1_1156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_644

@[reducible] noncomputable def ec53842_1252_1_1160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_824

@[reducible] noncomputable def ec53842_1252_1_1167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_788

@[reducible] noncomputable def ec53842_1252_1_1181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_647

@[reducible] noncomputable def ec53842_1252_1_1210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_712

@[reducible] noncomputable def ec53842_1252_1_1221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_769

@[reducible] noncomputable def ec53842_1252_1_1227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_674

@[reducible] noncomputable def ec53842_1252_1_1233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_724

@[reducible] noncomputable def ec53842_1252_1_1237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_714

@[reducible] noncomputable def ec53842_1252_1_1254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_633

@[reducible] noncomputable def ec53842_1252_1_1255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_835

@[reducible] noncomputable def ec53842_1252_1_1264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_827

@[reducible] noncomputable def ec53842_1252_1_1271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_631

@[reducible] noncomputable def ec53842_1252_1_1278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_828

@[reducible] noncomputable def ec53842_1252_1_1295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_813

@[reducible] noncomputable def ec53842_1252_1_1296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_834

@[reducible] noncomputable def ec53842_1252_1_1300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_772

@[reducible] noncomputable def ec53842_1252_1_1364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_1271

@[reducible] noncomputable def ec53842_1252_1_1375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1077

@[reducible] noncomputable def ec53842_1252_1_1376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1073

@[reducible] noncomputable def ec53842_1252_1_1377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1160

@[reducible] noncomputable def ec53842_1252_1_1383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_1075

@[reducible] noncomputable def ec53842_1252_1_1387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_1004

@[reducible] noncomputable def ec53842_1252_1_1406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1125

@[reducible] noncomputable def ec53842_1252_1_1417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1213

@[reducible] noncomputable def ec53842_1252_1_1425 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1015

@[reducible] noncomputable def ec53842_1252_1_1428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_1254

@[reducible] noncomputable def ec53842_1252_1_1435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_1237

@[reducible] noncomputable def ec53842_1252_1_1443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_1264

@[reducible] noncomputable def ec53842_1252_1_1455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_1005

@[reducible] noncomputable def ec53842_1252_1_1457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_1278

@[reducible] noncomputable def ec53842_1252_1_1464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_1233

@[reducible] noncomputable def ec53842_1252_1_1466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_1255

@[reducible] noncomputable def ec53842_1252_1_1467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_1055

@[reducible] noncomputable def ec53842_1252_1_1469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_1295

@[reducible] noncomputable def ec53842_1252_1_1515 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1095

@[reducible] noncomputable def ec53842_1252_1_1535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_1062

@[reducible] noncomputable def ec53842_1252_1_1541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_1039

@[reducible] noncomputable def ec53842_1252_1_1544 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_1300

@[reducible] noncomputable def ec53842_1252_1_1583 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1085

@[reducible] noncomputable def ec53842_1252_1_1600 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_1167

@[reducible] noncomputable def ec53842_1252_1_1603 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_1068

@[reducible] noncomputable def ec53842_1252_1_1606 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1091

@[reducible] noncomputable def ec53842_1252_1_1607 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_1047

@[reducible] noncomputable def ec53842_1252_1_1619 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123

@[reducible] noncomputable def ec53842_1252_1_1623 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 531927360630436836409344000052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 531927360630436836409344000052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 531927360630436836409344000052) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 531927360630436836409344000052))

@[reducible] noncomputable def ec53842_1252_1_1624 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1087

@[reducible] noncomputable def ec53842_1252_1_1625 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4980740))

@[reducible] noncomputable def ec53842_1252_1_1627 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850048) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456325028528675049646850048))

@[reducible] noncomputable def ec53842_1252_1_1628 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120892581961462917480172400))

@[reducible] noncomputable def ec53842_1252_1_1631 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_1110

@[reducible] noncomputable def ec53842_1252_1_1632 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2176066475306332514589087402400))

@[reducible] noncomputable def ec53842_1252_1_1633 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  ec53842_1252_1_97 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec53842_1252_1_1640 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295175232765542011110737314156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295175232765542011110737314156) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 380295175232765542011110737314156))

@[reducible] noncomputable def ec53842_1252_1_1641 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_1160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1160) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) ec53842_1252_1_1160

@[reducible] noncomputable def ec53842_1252_1_1645 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1227

@[reducible] noncomputable def ec53842_1252_1_1646 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2140871539058939821703489597506278540679053312))

@[reducible] noncomputable def ec53842_1252_1_1647 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086880) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086880))

@[reducible] noncomputable def ec53842_1252_1_1649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_1046

@[reducible] noncomputable def ec53842_1252_1_1651 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec53842_1252_1_1657 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2319450368) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2319450368))

@[reducible] noncomputable def ec53842_1252_1_1658 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec53842_1252_1_1661 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099293700140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099293700140) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099293700140) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350099293700140))

@[reducible] noncomputable def ec53842_1252_1_1663 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (C : Nat) ↦ ec53842_1252_1_684 (ec53842_1252_1_338 C)

@[reducible] noncomputable def ec53842_1252_1_1667 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850008) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456325028528675049646850008))

@[reducible] noncomputable def ec53842_1252_1_1668 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166946304120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166946304120) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166946304120) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166946304120))

@[reducible] noncomputable def ec53842_1252_1_1670 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec53842_1252_1_1674 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 332306998941393264965510945419558916))

@[reducible] noncomputable def ec53842_1252_1_1677 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) (nat_lit 1)) :=
  ec53842_1252_1_212 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925819614629174771719000800))

@[reducible] noncomputable def ec53842_1252_1_1681 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3310089766545638466850400064921246918579400))

@[reducible] noncomputable def ec53842_1252_1_1682 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_1126

@[reducible] noncomputable def ec53842_1252_1_1684 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_1181 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181

@[reducible] noncomputable def ec53842_1252_1_1686 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_1252_1_225 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_1690 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10883591223599295816002223550863929053282304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10883591223599295816002223550863929053282304) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10883591223599295816002223550863929053282304))

@[reducible] noncomputable def ec53842_1252_1_1692 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 190658605344196358897279427811492541235300))

@[reducible] noncomputable def ec53842_1252_1_1693 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5444517870734991237192767348376622333972))

@[reducible] noncomputable def ec53842_1252_1_1695 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5802843934150220033556480052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5802843934150220033556480052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5802843934150220033556480052) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5802843934150220033556480052))

@[reducible] noncomputable def ec53842_1252_1_1696 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14261045074051188475027602801060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14261045074051188475027602801060) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14261045074051188475027602801060) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14261045074051188475027602801060))

@[reducible] noncomputable def ec53842_1252_1_1697 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec53842_1252_1_1699 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7229376401295482465134849740800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7229376401295482465134849740800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7229376401295482465134849740800) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7229376401295482465134849740800))

@[reducible] noncomputable def ec53842_1252_1_1705 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896048) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086896048))

@[reducible] noncomputable def ec53842_1252_1_1709 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1296 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1296) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1296

@[reducible] noncomputable def ec53842_1252_1_1712 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817973080068) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70837317968069817973080068))

@[reducible] noncomputable def ec53842_1252_1_1713 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967104) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967104) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24474148811192214834459761967104))

@[reducible] noncomputable def ec53842_1252_1_1714 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_177) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_177 ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_1721 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_1121

@[reducible] noncomputable def ec53842_1252_1_1722 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_1045

@[reducible] noncomputable def ec53842_1252_1_1723 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_1210

@[reducible] noncomputable def ec53842_1252_1_1724 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53842_1252_1_120) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_531 (ec53842_1252_1_558 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_1725 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166946304012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166946304012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166946304012) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166946304012))

@[reducible] noncomputable def ec53842_1252_1_1726 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13611192907819111256651340604668876161527200))

@[reducible] noncomputable def ec53842_1252_1_1730 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1087 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1087) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1087

@[reducible] noncomputable def ec53842_1252_1_1734 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1296

@[reducible] noncomputable def ec53842_1252_1_1735 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529434379904500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529434379904500) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 872305872233851041640412622529434379904500))

@[reducible] noncomputable def ec53842_1252_1_1739 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850028) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850028) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456325028528675049646850028))

@[reducible] noncomputable def ec53842_1252_1_1744 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036))

@[reducible] noncomputable def ec53842_1252_1_1746 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1156

@[reducible] noncomputable def ec53842_1252_1_1748 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169249614746048084468043740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169249614746048084468043740) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 169249614746048084468043740))

@[reducible] noncomputable def ec53842_1252_1_1749 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 126752383275035493939602143762186440))

@[reducible] noncomputable def ec53842_1252_1_1750 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14197686721937199277890067391448208508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14197686721937199277890067391448208508) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14197686721937199277890067391448208508))

@[reducible] noncomputable def ec53842_1252_1_1751 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1085 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1085) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1085

@[reducible] noncomputable def ec53842_1252_1_1753 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_225 (ec53842_1252_1_558 ι ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_1754 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967116) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967116) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24474148811192214834459761967116))

@[reducible] noncomputable def ec53842_1252_1_1757 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_1059

@[reducible] noncomputable def ec53842_1252_1_1759 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26296400))

@[reducible] noncomputable def ec53842_1252_1_1762 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_1221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221

@[reducible] noncomputable def ec53842_1252_1_1768 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_1055 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_1055) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_1055

@[reducible] noncomputable def ec53842_1252_1_1769 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 87150978765690771357622953620276300))

@[reducible] noncomputable def ec53842_1252_1_1771 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  ec53842_1252_1_511 ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_1772 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529441223911200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529441223911200) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 872305872233851041640412622529441223911200))

@[reducible] noncomputable def ec53842_1252_1_1775 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352))

@[reducible] noncomputable def ec53842_1252_1_1776 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018582728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018582728) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018582728) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1080891692628018582728))

@[reducible] noncomputable def ec53842_1252_1_1777 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_1019

@[reducible] noncomputable def ec53842_1252_1_1782 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4352132950612665029178174806400))

@[reducible] noncomputable def ec53842_1252_1_1785 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10128528054038388995581923219210440))

@[reducible] noncomputable def ec53842_1252_1_1787 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12237074405596107417229885440004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12237074405596107417229885440004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12237074405596107417229885440004) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12237074405596107417229885440004))

@[reducible] noncomputable def ec53842_1252_1_1788 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 332124457259796103210141292332005772000))

@[reducible] noncomputable def ec53842_1252_1_1833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1376

@[reducible] noncomputable def ec53842_1252_1_1834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1515

@[reducible] noncomputable def ec53842_1252_1_1840 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1377

@[reducible] noncomputable def ec53842_1252_1_1843 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1746

@[reducible] noncomputable def ec53842_1252_1_1846 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1417

@[reducible] noncomputable def ec53842_1252_1_1856 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_1435

@[reducible] noncomputable def ec53842_1252_1_1863 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1583

@[reducible] noncomputable def ec53842_1252_1_1873 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_1777

@[reducible] noncomputable def ec53842_1252_1_1875 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_1607

@[reducible] noncomputable def ec53842_1252_1_1876 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  ec53842_1252_1_539 ec53842_1252_1_927

@[reducible] noncomputable def ec53842_1252_1_1882 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_1469

@[reducible] noncomputable def ec53842_1252_1_1883 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_1466

@[reducible] noncomputable def ec53842_1252_1_1889 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1645

@[reducible] noncomputable def ec53842_1252_1_1892 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1583 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1583) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1583

@[reducible] noncomputable def ec53842_1252_1_1903 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_1631

@[reducible] noncomputable def ec53842_1252_1_1908 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_1721

@[reducible] noncomputable def ec53842_1252_1_1911 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_1757

@[reducible] noncomputable def ec53842_1252_1_1920 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1734 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1734) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1734

@[reducible] noncomputable def ec53842_1252_1_1921 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_1387

@[reducible] noncomputable def ec53842_1252_1_1924 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_684 (ec53842_1252_1_558 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_1939 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_1464

@[reducible] noncomputable def ec53842_1252_1_1940 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  ec53842_1252_1_539 ec53842_1252_1_859

@[reducible] noncomputable def ec53842_1252_1_1948 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1606 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1606) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1606

@[reducible] noncomputable def ec53842_1252_1_1955 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1606

@[reducible] noncomputable def ec53842_1252_1_1956 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) (nat_lit 1) ec53842_1252_1_984 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 104))

@[reducible] noncomputable def ec53842_1252_1_1964 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1406 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1406) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1406

@[reducible] noncomputable def ec53842_1252_1_1971 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_1252_1_225 ec53842_1252_1_927 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_1974 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_1541

@[reducible] noncomputable def ec53842_1252_1_1981 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1406

@[reducible] noncomputable def ec53842_1252_1_1984 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_1364

@[reducible] noncomputable def ec53842_1252_1_1985 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_1722

@[reducible] noncomputable def ec53842_1252_1_1991 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1425

@[reducible] noncomputable def ec53842_1252_1_1994 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_1603

@[reducible] noncomputable def ec53842_1252_1_1997 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_1723

@[reducible] noncomputable def ec53842_1252_1_2000 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_1457

@[reducible] noncomputable def ec53842_1252_1_2004 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1375

@[reducible] noncomputable def ec53842_1252_1_2005 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  ec53842_1252_1_511 ec53842_1252_1_927

@[reducible] noncomputable def ec53842_1252_1_2016 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_1600

@[reducible] noncomputable def ec53842_1252_1_2023 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_1682

@[reducible] noncomputable def ec53842_1252_1_2024 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_1428

@[reducible] noncomputable def ec53842_1252_1_2025 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1624 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1624) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1624

@[reducible] noncomputable def ec53842_1252_1_2026 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1375 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1375) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1375

@[reducible] noncomputable def ec53842_1252_1_2029 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_1544

@[reducible] noncomputable def ec53842_1252_1_2032 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_1467 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_1467) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_1467

@[reducible] noncomputable def ec53842_1252_1_2049 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_1535

@[reducible] noncomputable def ec53842_1252_1_2057 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1624

@[reducible] noncomputable def ec53842_1252_1_2058 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_1252_1_225 ec53842_1252_1_859 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_2062 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec53842_1252_1_89 ec53842_1252_1_927 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec53842_1252_1_2063 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) ec53842_1252_1_1631 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_1631) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11968365614184828830239969700) ec53842_1252_1_1631

@[reducible] noncomputable def ec53842_1252_1_2065 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_1443

@[reducible] noncomputable def ec53842_1252_1_2068 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_1377 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1377) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) ec53842_1252_1_1377

@[reducible] noncomputable def ec53842_1252_1_2073 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1734

@[reducible] noncomputable def ec53842_1252_1_2075 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_1649

@[reducible] noncomputable def ec53842_1252_1_2078 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_1467

@[reducible] noncomputable def ec53842_1252_1_2098 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_1455

@[reducible] noncomputable def ec53842_1252_1_2099 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_1417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1417) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_1417

@[reducible] noncomputable def ec53842_1252_1_2101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_1383

@[reducible] noncomputable def ec53842_1252_1_2106 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) ↦ ec53842_1252_1_553 (ec53842_1252_1_1211 C)

@[reducible] noncomputable def ec53842_1252_1_2115 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Nat) ↦ ec53842_1252_1_553 (ec53842_1252_1_1277 c)

@[reducible] noncomputable def ec53842_1252_1_2133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2078

@[reducible] noncomputable def ec53842_1252_1_2134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_1984

@[reducible] noncomputable def ec53842_1252_1_2141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_1994

@[reducible] noncomputable def ec53842_1252_1_2142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_2101

@[reducible] noncomputable def ec53842_1252_1_2143 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2073 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2073) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2073

@[reducible] noncomputable def ec53842_1252_1_2147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1889

@[reducible] noncomputable def ec53842_1252_1_2149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_1974

@[reducible] noncomputable def ec53842_1252_1_2151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_1873

@[reducible] noncomputable def ec53842_1252_1_2152 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2078 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2078) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_2078

@[reducible] noncomputable def ec53842_1252_1_2155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_395) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_395 ec53842_1252_1_859

@[reducible] noncomputable def ec53842_1252_1_2160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_1883

@[reducible] noncomputable def ec53842_1252_1_2162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_1997

@[reducible] noncomputable def ec53842_1252_1_2163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_1882

@[reducible] noncomputable def ec53842_1252_1_2169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1843

@[reducible] noncomputable def ec53842_1252_1_2170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_1911

@[reducible] noncomputable def ec53842_1252_1_2171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2029

@[reducible] noncomputable def ec53842_1252_1_2177 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2057 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2057) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2057

@[reducible] noncomputable def ec53842_1252_1_2185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_1908

@[reducible] noncomputable def ec53842_1252_1_2188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_1856

@[reducible] noncomputable def ec53842_1252_1_2198 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1863 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1863) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1863

@[reducible] noncomputable def ec53842_1252_1_2202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1846

@[reducible] noncomputable def ec53842_1252_1_2205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1955

@[reducible] noncomputable def ec53842_1252_1_2206 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2004 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2004) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2004

@[reducible] noncomputable def ec53842_1252_1_2209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_2049

@[reducible] noncomputable def ec53842_1252_1_2210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_1921

@[reducible] noncomputable def ec53842_1252_1_2213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2073

@[reducible] noncomputable def ec53842_1252_1_2215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1833

@[reducible] noncomputable def ec53842_1252_1_2219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_2075

@[reducible] noncomputable def ec53842_1252_1_2220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1840

@[reducible] noncomputable def ec53842_1252_1_2244 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_1846 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1846) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_1846

@[reducible] noncomputable def ec53842_1252_1_2246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2057

@[reducible] noncomputable def ec53842_1252_1_2247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1991

@[reducible] noncomputable def ec53842_1252_1_2249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2000

@[reducible] noncomputable def ec53842_1252_1_2265 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1955 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1955) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1955

@[reducible] noncomputable def ec53842_1252_1_2272 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) ec53842_1252_1_1903 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11968365614184828830239969700) ec53842_1252_1_1903

@[reducible] noncomputable def ec53842_1252_1_2280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1981

@[reducible] noncomputable def ec53842_1252_1_2281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_2024

@[reducible] noncomputable def ec53842_1252_1_2283 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_1840 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1840) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) ec53842_1252_1_1840

@[reducible] noncomputable def ec53842_1252_1_2284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2016

@[reducible] noncomputable def ec53842_1252_1_2304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_406 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_406) :=
  ec53842_1252_1_649 ec53842_1252_1_984

@[reducible] noncomputable def ec53842_1252_1_2305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1863

@[reducible] noncomputable def ec53842_1252_1_2307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_2098

@[reducible] noncomputable def ec53842_1252_1_2308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1834

@[reducible] noncomputable def ec53842_1252_1_2310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_1939

@[reducible] noncomputable def ec53842_1252_1_2313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2004

@[reducible] noncomputable def ec53842_1252_1_2315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2023

@[reducible] noncomputable def ec53842_1252_1_2316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_2065

@[reducible] noncomputable def ec53842_1252_1_2327 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1981 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1981) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1981

@[reducible] noncomputable def ec53842_1252_1_2329 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_1875

@[reducible] noncomputable def ec53842_1252_1_2331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_464 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  ec53842_1252_1_841 ec53842_1252_1_859

@[reducible] noncomputable def ec53842_1252_1_2336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_1985

@[reducible] noncomputable def ec53842_1252_1_2354 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_553 (ec53842_1252_1_1617 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_2361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2213

@[reducible] noncomputable def ec53842_1252_1_2373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2169

@[reducible] noncomputable def ec53842_1252_1_2378 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2133) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_2133

@[reducible] noncomputable def ec53842_1252_1_2382 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2280 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2280) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2280

@[reducible] noncomputable def ec53842_1252_1_2386 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246

@[reducible] noncomputable def ec53842_1252_1_2392 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2305 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2305) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2305

@[reducible] noncomputable def ec53842_1252_1_2393 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2280

@[reducible] noncomputable def ec53842_1252_1_2408 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2205) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2205

@[reducible] noncomputable def ec53842_1252_1_2409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_2329

@[reducible] noncomputable def ec53842_1252_1_2413 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2336

@[reducible] noncomputable def ec53842_1252_1_2415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2149

@[reducible] noncomputable def ec53842_1252_1_2422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2133

@[reducible] noncomputable def ec53842_1252_1_2426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2185

@[reducible] noncomputable def ec53842_1252_1_2435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_2210

@[reducible] noncomputable def ec53842_1252_1_2445 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2284

@[reducible] noncomputable def ec53842_1252_1_2455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2305

@[reducible] noncomputable def ec53842_1252_1_2457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_2142

@[reducible] noncomputable def ec53842_1252_1_2458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2313 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2313

@[reducible] noncomputable def ec53842_1252_1_2465 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2249

@[reducible] noncomputable def ec53842_1252_1_2466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2163

@[reducible] noncomputable def ec53842_1252_1_2470 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2213 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2213) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2213

@[reducible] noncomputable def ec53842_1252_1_2473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2308

@[reducible] noncomputable def ec53842_1252_1_2478 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2247

@[reducible] noncomputable def ec53842_1252_1_2480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_2202

@[reducible] noncomputable def ec53842_1252_1_2482 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_2307

@[reducible] noncomputable def ec53842_1252_1_2491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2215

@[reducible] noncomputable def ec53842_1252_1_2495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_2310

@[reducible] noncomputable def ec53842_1252_1_2496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_2281

@[reducible] noncomputable def ec53842_1252_1_2498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2205

@[reducible] noncomputable def ec53842_1252_1_2505 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2162

@[reducible] noncomputable def ec53842_1252_1_2506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_2316

@[reducible] noncomputable def ec53842_1252_1_2507 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_2220 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917480172400) ec53842_1252_1_2220

@[reducible] noncomputable def ec53842_1252_1_2508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2151

@[reducible] noncomputable def ec53842_1252_1_2509 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_2141

@[reducible] noncomputable def ec53842_1252_1_2510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_2219

@[reducible] noncomputable def ec53842_1252_1_2514 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_2209

@[reducible] noncomputable def ec53842_1252_1_2515 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_2147

@[reducible] noncomputable def ec53842_1252_1_2527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_2188

@[reducible] noncomputable def ec53842_1252_1_2533 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_2202 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_2202) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_2202

@[reducible] noncomputable def ec53842_1252_1_2537 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2315

@[reducible] noncomputable def ec53842_1252_1_2538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2160

@[reducible] noncomputable def ec53842_1252_1_2546 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2170

@[reducible] noncomputable def ec53842_1252_1_2550 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_2134

@[reducible] noncomputable def ec53842_1252_1_2553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2171

@[reducible] noncomputable def ec53842_1252_1_2569 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2393

@[reducible] noncomputable def ec53842_1252_1_2578 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_2409

@[reducible] noncomputable def ec53842_1252_1_2579 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2422

@[reducible] noncomputable def ec53842_1252_1_2580 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2426

@[reducible] noncomputable def ec53842_1252_1_2581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2413

@[reducible] noncomputable def ec53842_1252_1_2584 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2361

@[reducible] noncomputable def ec53842_1252_1_2588 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_2527

@[reducible] noncomputable def ec53842_1252_1_2591 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_2482

@[reducible] noncomputable def ec53842_1252_1_2592 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_2509

@[reducible] noncomputable def ec53842_1252_1_2595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2455

@[reducible] noncomputable def ec53842_1252_1_2596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2498

@[reducible] noncomputable def ec53842_1252_1_2602 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2537

@[reducible] noncomputable def ec53842_1252_1_2609 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_2457

@[reducible] noncomputable def ec53842_1252_1_2612 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_2495

@[reducible] noncomputable def ec53842_1252_1_2613 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2553

@[reducible] noncomputable def ec53842_1252_1_2619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2478

@[reducible] noncomputable def ec53842_1252_1_2624 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_2480 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_2480) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_2480

@[reducible] noncomputable def ec53842_1252_1_2625 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2465

@[reducible] noncomputable def ec53842_1252_1_2627 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2546

@[reducible] noncomputable def ec53842_1252_1_2628 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2498 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2498) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2498

@[reducible] noncomputable def ec53842_1252_1_2629 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2538

@[reducible] noncomputable def ec53842_1252_1_2639 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2445

@[reducible] noncomputable def ec53842_1252_1_2640 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2473

@[reducible] noncomputable def ec53842_1252_1_2642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2415

@[reducible] noncomputable def ec53842_1252_1_2644 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_2506

@[reducible] noncomputable def ec53842_1252_1_2650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_2510

@[reducible] noncomputable def ec53842_1252_1_2657 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2422 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2422) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_2422

@[reducible] noncomputable def ec53842_1252_1_2664 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2505

@[reducible] noncomputable def ec53842_1252_1_2669 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_2514

@[reducible] noncomputable def ec53842_1252_1_2670 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2361 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2361) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2361

@[reducible] noncomputable def ec53842_1252_1_2675 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2508

@[reducible] noncomputable def ec53842_1252_1_2676 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_2435

@[reducible] noncomputable def ec53842_1252_1_2679 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2466

@[reducible] noncomputable def ec53842_1252_1_2682 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_2496

@[reducible] noncomputable def ec53842_1252_1_2685 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_2550

@[reducible] noncomputable def ec53842_1252_1_2698 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_2480

@[reducible] noncomputable def ec53842_1252_1_2702 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2393 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2393) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2393

@[reducible] noncomputable def ec53842_1252_1_2703 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2455 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2455) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2455

@[reducible] noncomputable def ec53842_1252_1_2705 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2491

@[reducible] noncomputable def ec53842_1252_1_2707 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2373

@[reducible] noncomputable def ec53842_1252_1_2715 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_2515

@[reducible] noncomputable def ec53842_1252_1_2727 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) ec53842_1252_1_196) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2319450368) ec53842_1252_1_196 ec53842_1252_1_330 ec53842_1252_1_1657

@[reducible] noncomputable def ec53842_1252_1_2728 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_1252_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) ec53842_1252_1_59 ec53842_1252_1_326 ec53842_1252_1_1501

@[reducible] noncomputable def ec53842_1252_1_2730 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec53842_1252_1_223) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec53842_1252_1_223 ec53842_1252_1_330 ec53842_1252_1_1542

@[reducible] noncomputable def ec53842_1252_1_2734 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec53842_1252_1_264) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) ec53842_1252_1_264 ec53842_1252_1_340 ec53842_1252_1_1413

@[reducible] noncomputable def ec53842_1252_1_2736 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2698

@[reducible] noncomputable def ec53842_1252_1_2741 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_1252_1_243) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) ec53842_1252_1_243 ec53842_1252_1_326 ec53842_1252_1_1759

@[reducible] noncomputable def ec53842_1252_1_2744 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2698

@[reducible] noncomputable def ec53842_1252_1_2745 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec53842_1252_1_211) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) ec53842_1252_1_211 ec53842_1252_1_331 ec53842_1252_1_1601

@[reducible] noncomputable def ec53842_1252_1_2751 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_2588

@[reducible] noncomputable def ec53842_1252_1_2754 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2619

@[reducible] noncomputable def ec53842_1252_1_2758 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_2644

@[reducible] noncomputable def ec53842_1252_1_2761 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2642

@[reducible] noncomputable def ec53842_1252_1_2763 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2639

@[reducible] noncomputable def ec53842_1252_1_2765 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2675

@[reducible] noncomputable def ec53842_1252_1_2768 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_2698 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20615485181679236) ec53842_1252_1_2698

@[reducible] noncomputable def ec53842_1252_1_2769 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_2715

@[reducible] noncomputable def ec53842_1252_1_2771 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2579

@[reducible] noncomputable def ec53842_1252_1_2775 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2664

@[reducible] noncomputable def ec53842_1252_1_2777 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_2592

@[reducible] noncomputable def ec53842_1252_1_2784 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2707

@[reducible] noncomputable def ec53842_1252_1_2793 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2640

@[reducible] noncomputable def ec53842_1252_1_2797 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2580

@[reducible] noncomputable def ec53842_1252_1_2801 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2625

@[reducible] noncomputable def ec53842_1252_1_2805 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_2612

@[reducible] noncomputable def ec53842_1252_1_2809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2595

@[reducible] noncomputable def ec53842_1252_1_2810 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2569) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2569

@[reducible] noncomputable def ec53842_1252_1_2812 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2602

@[reducible] noncomputable def ec53842_1252_1_2816 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2569

@[reducible] noncomputable def ec53842_1252_1_2820 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2581

@[reducible] noncomputable def ec53842_1252_1_2827 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2627

@[reducible] noncomputable def ec53842_1252_1_2833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_2650

@[reducible] noncomputable def ec53842_1252_1_2834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_2682

@[reducible] noncomputable def ec53842_1252_1_2836 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2584 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2584) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2584

@[reducible] noncomputable def ec53842_1252_1_2840 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2679

@[reducible] noncomputable def ec53842_1252_1_2844 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_2578

@[reducible] noncomputable def ec53842_1252_1_2849 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2613

@[reducible] noncomputable def ec53842_1252_1_2851 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_2685

@[reducible] noncomputable def ec53842_1252_1_2853 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2705

@[reducible] noncomputable def ec53842_1252_1_2854 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2579 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2579) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_2579

@[reducible] noncomputable def ec53842_1252_1_2855 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2629

@[reducible] noncomputable def ec53842_1252_1_2856 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_2591

@[reducible] noncomputable def ec53842_1252_1_2863 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2595 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2595) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2595

@[reducible] noncomputable def ec53842_1252_1_2868 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2596

@[reducible] noncomputable def ec53842_1252_1_2869 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_2676

@[reducible] noncomputable def ec53842_1252_1_2874 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2596 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2596) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2596

@[reducible] noncomputable def ec53842_1252_1_2878 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_2669

@[reducible] noncomputable def ec53842_1252_1_2881 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_2609

@[reducible] noncomputable def ec53842_1252_1_2882 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2584

@[reducible] noncomputable def ec53842_1252_1_2905 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2844

@[reducible] noncomputable def ec53842_1252_1_2911 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_225 (ec53842_1252_1_2368 ι ec_h0 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_2913 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53842_1252_1_120) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1724 ι ec_h0 ec53842_1252_1_1360

@[reducible] noncomputable def ec53842_1252_1_2915 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2844

@[reducible] noncomputable def ec53842_1252_1_2919 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_56) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_56 (ec53842_1252_1_558 ι ec_h0) ec53842_1252_1_1412

@[reducible] noncomputable def ec53842_1252_1_2927 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2840

@[reducible] noncomputable def ec53842_1252_1_2931 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_2878

@[reducible] noncomputable def ec53842_1252_1_2937 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_2834

@[reducible] noncomputable def ec53842_1252_1_2944 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2801

@[reducible] noncomputable def ec53842_1252_1_2946 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2853

@[reducible] noncomputable def ec53842_1252_1_2950 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2855

@[reducible] noncomputable def ec53842_1252_1_2954 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771

@[reducible] noncomputable def ec53842_1252_1_2955 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2765

@[reducible] noncomputable def ec53842_1252_1_2965 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_2758

@[reducible] noncomputable def ec53842_1252_1_2968 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2761

@[reducible] noncomputable def ec53842_1252_1_2975 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2754

@[reducible] noncomputable def ec53842_1252_1_2976 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2849

@[reducible] noncomputable def ec53842_1252_1_2984 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2820

@[reducible] noncomputable def ec53842_1252_1_2991 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_2856

@[reducible] noncomputable def ec53842_1252_1_2993 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_2769

@[reducible] noncomputable def ec53842_1252_1_2994 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2809

@[reducible] noncomputable def ec53842_1252_1_2995 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_2881

@[reducible] noncomputable def ec53842_1252_1_3006 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2775

@[reducible] noncomputable def ec53842_1252_1_3018 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2809 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2809) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2809

@[reducible] noncomputable def ec53842_1252_1_3023 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_2851

@[reducible] noncomputable def ec53842_1252_1_3025 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2816

@[reducible] noncomputable def ec53842_1252_1_3027 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2868

@[reducible] noncomputable def ec53842_1252_1_3032 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2882 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2882) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2882

@[reducible] noncomputable def ec53842_1252_1_3033 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2816 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2816) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2816

@[reducible] noncomputable def ec53842_1252_1_3035 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_2777

@[reducible] noncomputable def ec53842_1252_1_3037 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2882

@[reducible] noncomputable def ec53842_1252_1_3049 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2812

@[reducible] noncomputable def ec53842_1252_1_3057 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2784

@[reducible] noncomputable def ec53842_1252_1_3058 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_2869

@[reducible] noncomputable def ec53842_1252_1_3061 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2797

@[reducible] noncomputable def ec53842_1252_1_3071 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_2751

@[reducible] noncomputable def ec53842_1252_1_3074 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2763

@[reducible] noncomputable def ec53842_1252_1_3083 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_2833

@[reducible] noncomputable def ec53842_1252_1_3088 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2868 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2868) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2868

@[reducible] noncomputable def ec53842_1252_1_3091 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_2805

@[reducible] noncomputable def ec53842_1252_1_3092 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2793

@[reducible] noncomputable def ec53842_1252_1_3096 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2827

@[reducible] noncomputable def ec53842_1252_1_3104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  ec53842_1252_1_511 ec53842_1252_1_859 ec53842_1252_1_1555

@[reducible] noncomputable def ec53842_1252_1_3106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_63) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_63 ec53842_1252_1_859 ec53842_1252_1_1410

@[reducible] noncomputable def ec53842_1252_1_3107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  ec53842_1252_1_539 ec53842_1252_1_923 ec53842_1252_1_1686

@[reducible] noncomputable def ec53842_1252_1_3109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  ec53842_1252_1_1771 ec53842_1252_1_2062

@[reducible] noncomputable def ec53842_1252_1_3111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec53842_1252_1_237) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148) ec53842_1252_1_237 ec53842_1252_1_984 ec53842_1252_1_1514

@[reducible] noncomputable def ec53842_1252_1_3112 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_134) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_134 ec53842_1252_1_984 ec53842_1252_1_1365

@[reducible] noncomputable def ec53842_1252_1_3113 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2968

@[reducible] noncomputable def ec53842_1252_1_3116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2994

@[reducible] noncomputable def ec53842_1252_1_3119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_31 ec53842_1252_1_859 ec53842_1252_1_1646

@[reducible] noncomputable def ec53842_1252_1_3124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_226) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_226 ec53842_1252_1_984 ec53842_1252_1_1681

@[reducible] noncomputable def ec53842_1252_1_3125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_1252_1_225 ec53842_1252_1_2622 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_3128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_144) :=
  ec53842_1252_1_397 ec53842_1252_1_859 ec53842_1252_1_1547

@[reducible] noncomputable def ec53842_1252_1_3129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_318) :=
  ec53842_1252_1_454 ec53842_1252_1_984 ec53842_1252_1_1462

@[reducible] noncomputable def ec53842_1252_1_3130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_299) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_299 ec53842_1252_1_984 ec53842_1252_1_1769

@[reducible] noncomputable def ec53842_1252_1_3131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3037

@[reducible] noncomputable def ec53842_1252_1_3132 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_136 (ec53842_1252_1_2667 ι ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec53842_1252_1_3133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_268) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_268 ec53842_1252_1_859 ec53842_1252_1_1693

@[reducible] noncomputable def ec53842_1252_1_3134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_306) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) ec53842_1252_1_306 ec53842_1252_1_984 ec53842_1252_1_1782

@[reducible] noncomputable def ec53842_1252_1_3135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_205) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) ec53842_1252_1_205 ec53842_1252_1_984 ec53842_1252_1_1438

@[reducible] noncomputable def ec53842_1252_1_3137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) ec53842_1252_1_55 ec53842_1252_1_859 ec53842_1252_1_1473

@[reducible] noncomputable def ec53842_1252_1_3140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2944

@[reducible] noncomputable def ec53842_1252_1_3141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_169) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_169 ec53842_1252_1_984 ec53842_1252_1_1498

@[reducible] noncomputable def ec53842_1252_1_3142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2994

@[reducible] noncomputable def ec53842_1252_1_3145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854305293009280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) ec53842_1252_1_302) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854305293009280) ec53842_1252_1_302 ec53842_1252_1_859 ec53842_1252_1_1483

@[reducible] noncomputable def ec53842_1252_1_3146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2968

@[reducible] noncomputable def ec53842_1252_1_3147 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529434379904500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_200) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_200 ec53842_1252_1_984 ec53842_1252_1_1735

@[reducible] noncomputable def ec53842_1252_1_3148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_315) :=
  ec53842_1252_1_546 ec53842_1252_1_984 ec53842_1252_1_1633

@[reducible] noncomputable def ec53842_1252_1_3149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_77) :=
  ec53842_1252_1_421 ec53842_1252_1_984 ec53842_1252_1_1407

@[reducible] noncomputable def ec53842_1252_1_3151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_316) :=
  ec53842_1252_1_475 ec53842_1252_1_984 ec53842_1252_1_1396

@[reducible] noncomputable def ec53842_1252_1_3155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2944

@[reducible] noncomputable def ec53842_1252_1_3158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529441223911200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_35 ec53842_1252_1_984 ec53842_1252_1_1772

@[reducible] noncomputable def ec53842_1252_1_3159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  ec53842_1252_1_539 ec53842_1252_1_2622

@[reducible] noncomputable def ec53842_1252_1_3162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3037

@[reducible] noncomputable def ec53842_1252_1_3164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_3025 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_3025

@[reducible] noncomputable def ec53842_1252_1_3169 :
    Nat :=
  ec53842_1252_1_3162 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3057

@[reducible] noncomputable def ec53842_1252_1_3185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_3037 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2369494606444673182552559486000) ec53842_1252_1_3037

@[reducible] noncomputable def ec53842_1252_1_3189 :
    Nat :=
  ec53842_1252_1_2915 ec53842_1252_1_130

@[reducible] noncomputable def ec53842_1252_1_3194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2984

@[reducible] noncomputable def ec53842_1252_1_3199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_3061

@[reducible] noncomputable def ec53842_1252_1_3203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_3096

@[reducible] noncomputable def ec53842_1252_1_3206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_2931

@[reducible] noncomputable def ec53842_1252_1_3211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_2995

@[reducible] noncomputable def ec53842_1252_1_3212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_2991

@[reducible] noncomputable def ec53842_1252_1_3214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_2937

@[reducible] noncomputable def ec53842_1252_1_3239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_3092

@[reducible] noncomputable def ec53842_1252_1_3244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_3091

@[reducible] noncomputable def ec53842_1252_1_3250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_3083

@[reducible] noncomputable def ec53842_1252_1_3253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2927

@[reducible] noncomputable def ec53842_1252_1_3254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2975

@[reducible] noncomputable def ec53842_1252_1_3262 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3027 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3027) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3027

@[reducible] noncomputable def ec53842_1252_1_3264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_3035

@[reducible] noncomputable def ec53842_1252_1_3265 :
    Nat :=
  ec53842_1252_1_2905 ec53842_1252_1_130

@[reducible] noncomputable def ec53842_1252_1_3268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3027

@[reducible] noncomputable def ec53842_1252_1_3270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2976

@[reducible] noncomputable def ec53842_1252_1_3280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_3023

@[reducible] noncomputable def ec53842_1252_1_3295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3006

@[reducible] noncomputable def ec53842_1252_1_3296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3074

@[reducible] noncomputable def ec53842_1252_1_3299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_3071

@[reducible] noncomputable def ec53842_1252_1_3308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2955

@[reducible] noncomputable def ec53842_1252_1_3311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2950

@[reducible] noncomputable def ec53842_1252_1_3317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2946

@[reducible] noncomputable def ec53842_1252_1_3324 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_2993

@[reducible] noncomputable def ec53842_1252_1_3344 :
    Nat :=
  ec53842_1252_1_2744 ec53842_1252_1_529

@[reducible] noncomputable def ec53842_1252_1_3352 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_3058

@[reducible] noncomputable def ec53842_1252_1_3356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3049

@[reducible] noncomputable def ec53842_1252_1_3357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_2965

@[reducible] noncomputable def ec53842_1252_1_3360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2994 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2994

@[reducible] noncomputable def ec53842_1252_1_3361 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3206

@[reducible] noncomputable def ec53842_1252_1_3367 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3206

@[reducible] noncomputable def ec53842_1252_1_3370 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3199

@[reducible] noncomputable def ec53842_1252_1_3373 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_387 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_387) :=
  ec53842_1252_1_766 ec53842_1252_1_2622

@[reducible] noncomputable def ec53842_1252_1_3374 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3199

@[reducible] noncomputable def ec53842_1252_1_3378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_529 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_529) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_529 ec53842_1252_1_2622

@[reducible] noncomputable def ec53842_1252_1_3389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_3250

@[reducible] noncomputable def ec53842_1252_1_3391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3268

@[reducible] noncomputable def ec53842_1252_1_3394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_3244

@[reducible] noncomputable def ec53842_1252_1_3408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3295

@[reducible] noncomputable def ec53842_1252_1_3415 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3268 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3268) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3268

@[reducible] noncomputable def ec53842_1252_1_3423 :
    Nat :=
  ec53842_1252_1_2736 ec53842_1252_1_807

@[reducible] noncomputable def ec53842_1252_1_3426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3356

@[reducible] noncomputable def ec53842_1252_1_3428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_3270

@[reducible] noncomputable def ec53842_1252_1_3435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3311

@[reducible] noncomputable def ec53842_1252_1_3437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3194

@[reducible] noncomputable def ec53842_1252_1_3442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_3280

@[reducible] noncomputable def ec53842_1252_1_3444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_3214

@[reducible] noncomputable def ec53842_1252_1_3445 :
    Nat :=
  ec53842_1252_1_3361 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3454 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_3211

@[reducible] noncomputable def ec53842_1252_1_3459 :
    Nat :=
  ec53842_1252_1_2905 ec53842_1252_1_409

@[reducible] noncomputable def ec53842_1252_1_3471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_3203

@[reducible] noncomputable def ec53842_1252_1_3474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_3239

@[reducible] noncomputable def ec53842_1252_1_3476 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_9

@[reducible] noncomputable def ec53842_1252_1_3477 :
    Nat :=
  ec53842_1252_1_3116 ec53842_1252_1_316

@[reducible] noncomputable def ec53842_1252_1_3479 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3317

@[reducible] noncomputable def ec53842_1252_1_3493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_3308

@[reducible] noncomputable def ec53842_1252_1_3506 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_3344

@[reducible] noncomputable def ec53842_1252_1_3510 :
    Nat :=
  ec53842_1252_1_3374 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3513 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_3264

@[reducible] noncomputable def ec53842_1252_1_3520 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_3169

@[reducible] noncomputable def ec53842_1252_1_3523 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_3299

@[reducible] noncomputable def ec53842_1252_1_3525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_3357

@[reducible] noncomputable def ec53842_1252_1_3526 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3253

@[reducible] noncomputable def ec53842_1252_1_3528 :
    Nat :=
  ec53842_1252_1_3155 ec53842_1252_1_9

@[reducible] noncomputable def ec53842_1252_1_3529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3175

@[reducible] noncomputable def ec53842_1252_1_3532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_3352

@[reducible] noncomputable def ec53842_1252_1_3533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3296

@[reducible] noncomputable def ec53842_1252_1_3535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_3212

@[reducible] noncomputable def ec53842_1252_1_3541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3254

@[reducible] noncomputable def ec53842_1252_1_3542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_3324

@[reducible] noncomputable def ec53842_1252_1_3571 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3474

@[reducible] noncomputable def ec53842_1252_1_3573 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3474

@[reducible] noncomputable def ec53842_1252_1_3575 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_3477

@[reducible] noncomputable def ec53842_1252_1_3590 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  ec53842_1252_1_684 ec53842_1252_1_2752

@[reducible] noncomputable def ec53842_1252_1_3595 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) ec53842_1252_1_473 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_473) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11968365614184828830239969700) ec53842_1252_1_473 ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3601 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_3389

@[reducible] noncomputable def ec53842_1252_1_3605 :
    Nat :=
  ec53842_1252_1_3571 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3541

@[reducible] noncomputable def ec53842_1252_1_3622 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3445

@[reducible] noncomputable def ec53842_1252_1_3627 :
    Nat :=
  ec53842_1252_1_3374 ec53842_1252_1_306

@[reducible] noncomputable def ec53842_1252_1_3628 :
    Nat :=
  ec53842_1252_1_2744 ec53842_1252_1_1213

@[reducible] noncomputable def ec53842_1252_1_3631 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_646 (ec53842_1252_1_2913 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_3632 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_3532

@[reducible] noncomputable def ec53842_1252_1_3636 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_3471

@[reducible] noncomputable def ec53842_1252_1_3639 :
    Nat :=
  ec53842_1252_1_3162 ec53842_1252_1_416

@[reducible] noncomputable def ec53842_1252_1_3646 :
    Nat :=
  ec53842_1252_1_3142 ec53842_1252_1_554

@[reducible] noncomputable def ec53842_1252_1_3647 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3435

@[reducible] noncomputable def ec53842_1252_1_3649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_3444

@[reducible] noncomputable def ec53842_1252_1_3650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_3428

@[reducible] noncomputable def ec53842_1252_1_3653 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3479

@[reducible] noncomputable def ec53842_1252_1_3662 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3529

@[reducible] noncomputable def ec53842_1252_1_3664 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_3394

@[reducible] noncomputable def ec53842_1252_1_3666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3526

@[reducible] noncomputable def ec53842_1252_1_3671 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_3454

@[reducible] noncomputable def ec53842_1252_1_3679 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_3535

@[reducible] noncomputable def ec53842_1252_1_3688 :
    Nat :=
  ec53842_1252_1_3361 ec53842_1252_1_266

@[reducible] noncomputable def ec53842_1252_1_3689 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3426

@[reducible] noncomputable def ec53842_1252_1_3695 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_3510

@[reducible] noncomputable def ec53842_1252_1_3705 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_3523

@[reducible] noncomputable def ec53842_1252_1_3711 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3476

@[reducible] noncomputable def ec53842_1252_1_3714 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_3513

@[reducible] noncomputable def ec53842_1252_1_3717 :
    Nat :=
  ec53842_1252_1_3146 ec53842_1252_1_385

@[reducible] noncomputable def ec53842_1252_1_3718 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_3493

@[reducible] noncomputable def ec53842_1252_1_3719 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_3542

@[reducible] noncomputable def ec53842_1252_1_3724 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_3528

@[reducible] noncomputable def ec53842_1252_1_3729 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3533

@[reducible] noncomputable def ec53842_1252_1_3731 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3391

@[reducible] noncomputable def ec53842_1252_1_3733 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_3442

@[reducible] noncomputable def ec53842_1252_1_3735 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3408

@[reducible] noncomputable def ec53842_1252_1_3745 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_3525

@[reducible] noncomputable def ec53842_1252_1_3747 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3391) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3391

@[reducible] noncomputable def ec53842_1252_1_3748 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3437

@[reducible] noncomputable def ec53842_1252_1_3749 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_3445

@[reducible] noncomputable def ec53842_1252_1_3762 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_715 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_715) :=
  ec53842_1252_1_1003 ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3764 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_824 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_824) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) ec53842_1252_1_824 ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3765 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_834 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_834) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_834 ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3767 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_810 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_810) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_810 ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3768 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_647) :=
  ec53842_1252_1_1143 ec53842_1252_1_2752

@[reducible] noncomputable def ec53842_1252_1_3770 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768) :=
  ec53842_1252_1_1306 ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3802 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_3717

@[reducible] noncomputable def ec53842_1252_1_3803 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3729

@[reducible] noncomputable def ec53842_1252_1_3807 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3735

@[reducible] noncomputable def ec53842_1252_1_3809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_3632

@[reducible] noncomputable def ec53842_1252_1_3815 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_3718

@[reducible] noncomputable def ec53842_1252_1_3818 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec53842_1252_1_476) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) ec53842_1252_1_476 ec53842_1252_1_329 ec53842_1252_1_2734

@[reducible] noncomputable def ec53842_1252_1_3820 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_3705

@[reducible] noncomputable def ec53842_1252_1_3822 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3689

@[reducible] noncomputable def ec53842_1252_1_3823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_3650

@[reducible] noncomputable def ec53842_1252_1_3824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3620

@[reducible] noncomputable def ec53842_1252_1_3835 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3731

@[reducible] noncomputable def ec53842_1252_1_3836 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_3636

@[reducible] noncomputable def ec53842_1252_1_3837 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_3733

@[reducible] noncomputable def ec53842_1252_1_3859 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  ec53842_1252_1_435 ec53842_1252_1_2167 ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_3861 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_3719

@[reducible] noncomputable def ec53842_1252_1_3865 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_3714

@[reducible] noncomputable def ec53842_1252_1_3872 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3748

@[reducible] noncomputable def ec53842_1252_1_3879 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_3671

@[reducible] noncomputable def ec53842_1252_1_3880 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_3605

@[reducible] noncomputable def ec53842_1252_1_3881 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec53842_1252_1_392) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec53842_1252_1_392 ec53842_1252_1_335 ec53842_1252_1_2730

@[reducible] noncomputable def ec53842_1252_1_3886 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_1252_1_396) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) ec53842_1252_1_396 ec53842_1252_1_327 ec53842_1252_1_2741

@[reducible] noncomputable def ec53842_1252_1_3888 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_3664

@[reducible] noncomputable def ec53842_1252_1_3893 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_3649

@[reducible] noncomputable def ec53842_1252_1_3894 :
    Nat :=
  ec53842_1252_1_2744 ec53842_1252_1_1417

@[reducible] noncomputable def ec53842_1252_1_3895 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3605

@[reducible] noncomputable def ec53842_1252_1_3896 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_3679

@[reducible] noncomputable def ec53842_1252_1_3898 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3653

@[reducible] noncomputable def ec53842_1252_1_3912 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec53842_1252_1_399) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) ec53842_1252_1_399 ec53842_1252_1_328 ec53842_1252_1_2745

@[reducible] noncomputable def ec53842_1252_1_3913 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_3601

@[reducible] noncomputable def ec53842_1252_1_3921 :
    Nat :=
  ec53842_1252_1_3361 ec53842_1252_1_469

@[reducible] noncomputable def ec53842_1252_1_3922 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3666

@[reducible] noncomputable def ec53842_1252_1_3928 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3731 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3731) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3731

@[reducible] noncomputable def ec53842_1252_1_3943 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3662

@[reducible] noncomputable def ec53842_1252_1_3945 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_3745

@[reducible] noncomputable def ec53842_1252_1_3946 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3647

@[reducible] noncomputable def ec53842_1252_1_3950 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3646

@[reducible] noncomputable def ec53842_1252_1_3955 :
    Nat :=
  ec53842_1252_1_3573 ec53842_1252_1_203

@[reducible] noncomputable def ec53842_1252_1_3963 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 356525522388369904232531230719)) ec53842_1252_1_3622

@[reducible] noncomputable def ec53842_1252_1_3980 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1317729143379945799286783999789)) ec53842_1252_1_3711

@[reducible] noncomputable def ec53842_1252_1_4000 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3898

@[reducible] noncomputable def ec53842_1252_1_4005 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_1538 ι ec_h0 (ec53842_1252_1_2911 ι ec_h0 C)

@[reducible] noncomputable def ec53842_1252_1_4006 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_3896

@[reducible] noncomputable def ec53842_1252_1_4009 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3803

@[reducible] noncomputable def ec53842_1252_1_4010 :
    Nat :=
  ec53842_1252_1_3146 ec53842_1252_1_1039

@[reducible] noncomputable def ec53842_1252_1_4012 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3807

@[reducible] noncomputable def ec53842_1252_1_4018 :
    Nat :=
  ec53842_1252_1_2905 ec53842_1252_1_1607

@[reducible] noncomputable def ec53842_1252_1_4027 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_3913

@[reducible] noncomputable def ec53842_1252_1_4030 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_3893

@[reducible] noncomputable def ec53842_1252_1_4032 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_3861

@[reducible] noncomputable def ec53842_1252_1_4034 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_3820

@[reducible] noncomputable def ec53842_1252_1_4035 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_1278

@[reducible] noncomputable def ec53842_1252_1_4036 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3835

@[reducible] noncomputable def ec53842_1252_1_4037 :
    Nat :=
  ec53842_1252_1_3155 ec53842_1252_1_1278

@[reducible] noncomputable def ec53842_1252_1_4044 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3835 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3835) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3835

@[reducible] noncomputable def ec53842_1252_1_4054 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3943

@[reducible] noncomputable def ec53842_1252_1_4058 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_3837

@[reducible] noncomputable def ec53842_1252_1_4059 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_3809

@[reducible] noncomputable def ec53842_1252_1_4065 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_3865

@[reducible] noncomputable def ec53842_1252_1_4079 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_3955

@[reducible] noncomputable def ec53842_1252_1_4081 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_3823

@[reducible] noncomputable def ec53842_1252_1_4083 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3824

@[reducible] noncomputable def ec53842_1252_1_4087 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_3815

@[reducible] noncomputable def ec53842_1252_1_4090 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3822

@[reducible] noncomputable def ec53842_1252_1_4091 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3872

@[reducible] noncomputable def ec53842_1252_1_4094 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3922

@[reducible] noncomputable def ec53842_1252_1_4104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3946

@[reducible] noncomputable def ec53842_1252_1_4112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_3836

@[reducible] noncomputable def ec53842_1252_1_4113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_3888

@[reducible] noncomputable def ec53842_1252_1_4117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_3879

@[reducible] noncomputable def ec53842_1252_1_4123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_3945

@[reducible] noncomputable def ec53842_1252_1_4137 :
    Nat :=
  ec53842_1252_1_3361 ec53842_1252_1_847

@[reducible] noncomputable def ec53842_1252_1_4158 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_3950

@[reducible] noncomputable def ec53842_1252_1_4164 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4058

@[reducible] noncomputable def ec53842_1252_1_4168 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4058

@[reducible] noncomputable def ec53842_1252_1_4170 :
    Nat :=
  ec53842_1252_1_280 ec53842_1252_1_3895

@[reducible] noncomputable def ec53842_1252_1_4181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_4030

@[reducible] noncomputable def ec53842_1252_1_4182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_4059

@[reducible] noncomputable def ec53842_1252_1_4188 :
    Nat :=
  ec53842_1252_1_3370 ec53842_1252_1_1121

@[reducible] noncomputable def ec53842_1252_1_4198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_4081

@[reducible] noncomputable def ec53842_1252_1_4199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4094

@[reducible] noncomputable def ec53842_1252_1_4200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4012

@[reducible] noncomputable def ec53842_1252_1_4205 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53842_1252_1_120) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1724 ι ec_h0 (ec53842_1252_1_3132 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_4215 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  ec53842_1252_1_511 ec53842_1252_1_2622 ec53842_1252_1_1555

@[reducible] noncomputable def ec53842_1252_1_4218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_4034

@[reducible] noncomputable def ec53842_1252_1_4223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_4032

@[reducible] noncomputable def ec53842_1252_1_4226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_4027

@[reducible] noncomputable def ec53842_1252_1_4227 :
    Nat :=
  ec53842_1252_1_3573 ec53842_1252_1_779

@[reducible] noncomputable def ec53842_1252_1_4233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4091

@[reducible] noncomputable def ec53842_1252_1_4234 :
    Nat :=
  ec53842_1252_1_3113 ec53842_1252_1_1541

@[reducible] noncomputable def ec53842_1252_1_4251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4113

@[reducible] noncomputable def ec53842_1252_1_4261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_4065

@[reducible] noncomputable def ec53842_1252_1_4262 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_4035

@[reducible] noncomputable def ec53842_1252_1_4266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4054

@[reducible] noncomputable def ec53842_1252_1_4267 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4036 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4036) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4036

@[reducible] noncomputable def ec53842_1252_1_4270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4009

@[reducible] noncomputable def ec53842_1252_1_4272 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_1457

@[reducible] noncomputable def ec53842_1252_1_4274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_4123

@[reducible] noncomputable def ec53842_1252_1_4276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4036

@[reducible] noncomputable def ec53842_1252_1_4285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4117

@[reducible] noncomputable def ec53842_1252_1_4291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4000

@[reducible] noncomputable def ec53842_1252_1_4292 :
    Nat :=
  ec53842_1252_1_4168 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_4294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_4112

@[reducible] noncomputable def ec53842_1252_1_4295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4087

@[reducible] noncomputable def ec53842_1252_1_4299 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371

@[reducible] noncomputable def ec53842_1252_1_4301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4104

@[reducible] noncomputable def ec53842_1252_1_4305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4090

@[reducible] noncomputable def ec53842_1252_1_4306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4083

@[reducible] noncomputable def ec53842_1252_1_4307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_150) :=
  ec53842_1252_1_509 ec53842_1252_1_2622 ec53842_1252_1_1392

@[reducible] noncomputable def ec53842_1252_1_4316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_4006

@[reducible] noncomputable def ec53842_1252_1_4322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  ec53842_1252_1_3159 ec53842_1252_1_1686

@[reducible] noncomputable def ec53842_1252_1_4323 :
    Nat :=
  ec53842_1252_1_2736 ec53842_1252_1_2202

@[reducible] noncomputable def ec53842_1252_1_4325 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4274

@[reducible] noncomputable def ec53842_1252_1_4326 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4198

@[reducible] noncomputable def ec53842_1252_1_4329 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4274

@[reducible] noncomputable def ec53842_1252_1_4330 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4198

@[reducible] noncomputable def ec53842_1252_1_4339 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166946304120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166946304120) ec53842_1252_1_313) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166946304120) ec53842_1252_1_313 ec53842_1252_1_2813 ec53842_1252_1_1668

@[reducible] noncomputable def ec53842_1252_1_4340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec53842_1252_1_133) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670

@[reducible] noncomputable def ec53842_1252_1_4343 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_4188

@[reducible] noncomputable def ec53842_1252_1_4346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec53842_1252_1_111) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) ec53842_1252_1_111 ec53842_1252_1_2813 ec53842_1252_1_1775

@[reducible] noncomputable def ec53842_1252_1_4348 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4301

@[reducible] noncomputable def ec53842_1252_1_4352 :
    Nat :=
  ec53842_1252_1_3155 ec53842_1252_1_2000

@[reducible] noncomputable def ec53842_1252_1_4355 :
    Nat :=
  ec53842_1252_1_4164 ec53842_1252_1_84

@[reducible] noncomputable def ec53842_1252_1_4356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_4294

@[reducible] noncomputable def ec53842_1252_1_4360 :
    Nat :=
  ec53842_1252_1_4329 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_4364 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771724000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) ec53842_1252_1_114) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771724000) ec53842_1252_1_114 ec53842_1252_1_2813 ec53842_1252_1_1442

@[reducible] noncomputable def ec53842_1252_1_4365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4306

@[reducible] noncomputable def ec53842_1252_1_4368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_203) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) ec53842_1252_1_203 ec53842_1252_1_2813 ec53842_1252_1_1594

@[reducible] noncomputable def ec53842_1252_1_4372 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169249614746048084468043740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169249614746048084468043740) ec53842_1252_1_58 ec53842_1252_1_2813 ec53842_1252_1_1748

@[reducible] noncomputable def ec53842_1252_1_4375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_4181

@[reducible] noncomputable def ec53842_1252_1_4377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_4261

@[reducible] noncomputable def ec53842_1252_1_4378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_4218

@[reducible] noncomputable def ec53842_1252_1_4383 :
    Nat :=
  ec53842_1252_1_2905 ec53842_1252_1_2329

@[reducible] noncomputable def ec53842_1252_1_4386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4266

@[reducible] noncomputable def ec53842_1252_1_4387 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_119) :=
  ec53842_1252_1_556 ec53842_1252_1_2813 ec53842_1252_1_1677

@[reducible] noncomputable def ec53842_1252_1_4388 :
    Nat :=
  ec53842_1252_1_3370 ec53842_1252_1_1721

@[reducible] noncomputable def ec53842_1252_1_4390 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_90) :=
  ec53842_1252_1_461 ec53842_1252_1_2813 ec53842_1252_1_1591

@[reducible] noncomputable def ec53842_1252_1_4395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_4316

@[reducible] noncomputable def ec53842_1252_1_4398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_4223

@[reducible] noncomputable def ec53842_1252_1_4400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4199

@[reducible] noncomputable def ec53842_1252_1_4402 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4251

@[reducible] noncomputable def ec53842_1252_1_4405 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) ec53842_1252_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086880) ec53842_1252_1_68 ec53842_1252_1_2752 ec53842_1252_1_1647

@[reducible] noncomputable def ec53842_1252_1_4409 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4276 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4276) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4276

@[reducible] noncomputable def ec53842_1252_1_4412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4285

@[reducible] noncomputable def ec53842_1252_1_4413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec53842_1252_1_284) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec53842_1252_1_284 ec53842_1252_1_2752 ec53842_1252_1_1502

@[reducible] noncomputable def ec53842_1252_1_4415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_1252_1_224) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec53842_1252_1_224 ec53842_1252_1_2813 ec53842_1252_1_1390

@[reducible] noncomputable def ec53842_1252_1_4424 :
    Nat :=
  ec53842_1252_1_2736 ec53842_1252_1_2480

@[reducible] noncomputable def ec53842_1252_1_4425 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14197686721937199277890067391448208508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_255) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_255 ec53842_1252_1_2752 ec53842_1252_1_1750

@[reducible] noncomputable def ec53842_1252_1_4427 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4305

@[reducible] noncomputable def ec53842_1252_1_4428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_115) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_115 ec53842_1252_1_2813 ec53842_1252_1_1517

@[reducible] noncomputable def ec53842_1252_1_4429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4295

@[reducible] noncomputable def ec53842_1252_1_4433 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850108) ec53842_1252_1_94) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850108) ec53842_1252_1_94 ec53842_1252_1_2752 ec53842_1252_1_1409

@[reducible] noncomputable def ec53842_1252_1_4434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53842_1252_1_91) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec53842_1252_1_91 ec53842_1252_1_2813 ec53842_1252_1_1651

@[reducible] noncomputable def ec53842_1252_1_4437 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_4234

@[reducible] noncomputable def ec53842_1252_1_4441 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_23 ec53842_1252_1_2813 ec53842_1252_1_1726

@[reducible] noncomputable def ec53842_1252_1_4443 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_126) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_126 ec53842_1252_1_2813 ec53842_1252_1_1611

@[reducible] noncomputable def ec53842_1252_1_4446 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347696) ec53842_1252_1_78) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347696) ec53842_1252_1_78 ec53842_1252_1_2752 ec53842_1252_1_1562

@[reducible] noncomputable def ec53842_1252_1_4448 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_4272

@[reducible] noncomputable def ec53842_1252_1_4449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4291

@[reducible] noncomputable def ec53842_1252_1_4450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_4226

@[reducible] noncomputable def ec53842_1252_1_4452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_4182

@[reducible] noncomputable def ec53842_1252_1_4456 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_4292

@[reducible] noncomputable def ec53842_1252_1_4463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4276

@[reducible] noncomputable def ec53842_1252_1_4464 :
    Nat :=
  ec53842_1252_1_3367 ec53842_1252_1_1535

@[reducible] noncomputable def ec53842_1252_1_4466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4270

@[reducible] noncomputable def ec53842_1252_1_4468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116307449626109512305959039778160291577876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_277) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_277 ec53842_1252_1_2752 ec53842_1252_1_1597

@[reducible] noncomputable def ec53842_1252_1_4474 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7229376401295482465134849740800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7229376401295482465134849740800) ec53842_1252_1_123) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7229376401295482465134849740800) ec53842_1252_1_123 ec53842_1252_1_2813 ec53842_1252_1_1699

@[reducible] noncomputable def ec53842_1252_1_4476 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_4272

@[reducible] noncomputable def ec53842_1252_1_4482 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4233

@[reducible] noncomputable def ec53842_1252_1_4483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4200

@[reducible] noncomputable def ec53842_1252_1_4484 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec53842_1252_1_244) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec53842_1252_1_244 ec53842_1252_1_2813 ec53842_1252_1_1658

@[reducible] noncomputable def ec53842_1252_1_4489 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_319) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_319 ec53842_1252_1_2813 ec53842_1252_1_1632

@[reducible] noncomputable def ec53842_1252_1_4492 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4402

@[reducible] noncomputable def ec53842_1252_1_4495 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4412

@[reducible] noncomputable def ec53842_1252_1_4496 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4450

@[reducible] noncomputable def ec53842_1252_1_4497 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4463

@[reducible] noncomputable def ec53842_1252_1_4498 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4412

@[reducible] noncomputable def ec53842_1252_1_4499 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_4262

@[reducible] noncomputable def ec53842_1252_1_4504 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_1252_1_773 ec53842_1252_1_3859

@[reducible] noncomputable def ec53842_1252_1_4507 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4450

@[reducible] noncomputable def ec53842_1252_1_4514 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4463

@[reducible] noncomputable def ec53842_1252_1_4517 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4402

@[reducible] noncomputable def ec53842_1252_1_4529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463

@[reducible] noncomputable def ec53842_1252_1_4533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4482

@[reducible] noncomputable def ec53842_1252_1_4538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_4377

@[reducible] noncomputable def ec53842_1252_1_4546 :
    Nat :=
  ec53842_1252_1_4514 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_4552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_4356

@[reducible] noncomputable def ec53842_1252_1_4554 :
    Nat :=
  ec53842_1252_1_4497 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_4563 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  ec53842_1252_1_539 ec53842_1252_1_2752 ec53842_1252_1_2058

@[reducible] noncomputable def ec53842_1252_1_4568 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4386

@[reducible] noncomputable def ec53842_1252_1_4569 :
    Nat :=
  ec53842_1252_1_3142 ec53842_1252_1_2305

@[reducible] noncomputable def ec53842_1252_1_4571 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4348

@[reducible] noncomputable def ec53842_1252_1_4574 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4429

@[reducible] noncomputable def ec53842_1252_1_4578 :
    Nat :=
  ec53842_1252_1_3116 ec53842_1252_1_2305

@[reducible] noncomputable def ec53842_1252_1_4590 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4365

@[reducible] noncomputable def ec53842_1252_1_4597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4427

@[reducible] noncomputable def ec53842_1252_1_4599 :
    Nat :=
  ec53842_1252_1_4492 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_4605 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_4378

@[reducible] noncomputable def ec53842_1252_1_4614 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_4395

@[reducible] noncomputable def ec53842_1252_1_4615 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_4452

@[reducible] noncomputable def ec53842_1252_1_4617 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4466

@[reducible] noncomputable def ec53842_1252_1_4622 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_4464

@[reducible] noncomputable def ec53842_1252_1_4633 :
    Nat :=
  ec53842_1252_1_4325 ec53842_1252_1_58

@[reducible] noncomputable def ec53842_1252_1_4637 :
    Nat :=
  ec53842_1252_1_3361 ec53842_1252_1_2049

@[reducible] noncomputable def ec53842_1252_1_4639 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_4375

@[reducible] noncomputable def ec53842_1252_1_4640 :
    Nat :=
  ec53842_1252_1_3367 ec53842_1252_1_2049

@[reducible] noncomputable def ec53842_1252_1_4642 :
    Nat :=
  ec53842_1252_1_4164 ec53842_1252_1_494

@[reducible] noncomputable def ec53842_1252_1_4643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_4398

@[reducible] noncomputable def ec53842_1252_1_4649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4483

@[reducible] noncomputable def ec53842_1252_1_4651 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_2249

@[reducible] noncomputable def ec53842_1252_1_4655 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4449

@[reducible] noncomputable def ec53842_1252_1_4657 :
    Nat :=
  ec53842_1252_1_3113 ec53842_1252_1_2149

@[reducible] noncomputable def ec53842_1252_1_4663 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_4360

@[reducible] noncomputable def ec53842_1252_1_4667 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_807 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_807) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_807 ec53842_1252_1_3781

@[reducible] noncomputable def ec53842_1252_1_4669 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4400

@[reducible] noncomputable def ec53842_1252_1_4673 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4574

@[reducible] noncomputable def ec53842_1252_1_4675 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4574

@[reducible] noncomputable def ec53842_1252_1_4735 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4669

@[reducible] noncomputable def ec53842_1252_1_4743 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_4633

@[reducible] noncomputable def ec53842_1252_1_4746 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_4615

@[reducible] noncomputable def ec53842_1252_1_4749 :
    Nat :=
  Nat.mul (nat_lit 11000) ec53842_1252_1_4578

@[reducible] noncomputable def ec53842_1252_1_4753 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4617

@[reducible] noncomputable def ec53842_1252_1_4754 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4571

@[reducible] noncomputable def ec53842_1252_1_4755 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4533

@[reducible] noncomputable def ec53842_1252_1_4760 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4590

@[reducible] noncomputable def ec53842_1252_1_4763 :
    Nat :=
  ec53842_1252_1_4514 ec53842_1252_1_318

@[reducible] noncomputable def ec53842_1252_1_4768 :
    Nat :=
  ec53842_1252_1_3131 ec53842_1252_1_2361

@[reducible] noncomputable def ec53842_1252_1_4773 :
    Nat :=
  Nat.mul (nat_lit 5000) ec53842_1252_1_4569

@[reducible] noncomputable def ec53842_1252_1_4775 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_4605

@[reducible] noncomputable def ec53842_1252_1_4777 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_4614

@[reducible] noncomputable def ec53842_1252_1_4796 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_4554

@[reducible] noncomputable def ec53842_1252_1_4797 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_4538

@[reducible] noncomputable def ec53842_1252_1_4801 :
    Nat :=
  ec53842_1252_1_3162 ec53842_1252_1_2361

@[reducible] noncomputable def ec53842_1252_1_4809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4649

@[reducible] noncomputable def ec53842_1252_1_4823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_4552

@[reducible] noncomputable def ec53842_1252_1_4824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4597

@[reducible] noncomputable def ec53842_1252_1_4827 :
    Nat :=
  ec53842_1252_1_2915 ec53842_1252_1_2578

@[reducible] noncomputable def ec53842_1252_1_4832 :
    Nat :=
  ec53842_1252_1_3367 ec53842_1252_1_2209

@[reducible] noncomputable def ec53842_1252_1_4833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4655

@[reducible] noncomputable def ec53842_1252_1_4835 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_4639

@[reducible] noncomputable def ec53842_1252_1_4838 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_4546

@[reducible] noncomputable def ec53842_1252_1_4840 :
    Nat :=
  ec53842_1252_1_3142 ec53842_1252_1_2455

@[reducible] noncomputable def ec53842_1252_1_4848 :
    Nat :=
  ec53842_1252_1_4675 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_4850 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_4643

@[reducible] noncomputable def ec53842_1252_1_4855 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4568

@[reducible] noncomputable def ec53842_1252_1_4856 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_2465

@[reducible] noncomputable def ec53842_1252_1_4868 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_4796

@[reducible] noncomputable def ec53842_1252_1_4876 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_4768

@[reducible] noncomputable def ec53842_1252_1_4880 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) ec53842_1252_1_417) :=
  ec53842_1252_1_726 ec53842_1252_1_2167 ec53842_1252_1_2727

@[reducible] noncomputable def ec53842_1252_1_4887 :
    Nat :=
  ec53842_1252_1_4168 ec53842_1252_1_1271

@[reducible] noncomputable def ec53842_1252_1_4889 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_4850

@[reducible] noncomputable def ec53842_1252_1_4903 :
    Nat :=
  ec53842_1252_1_4517 ec53842_1252_1_351

@[reducible] noncomputable def ec53842_1252_1_4935 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4760

@[reducible] noncomputable def ec53842_1252_1_4944 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_4823

@[reducible] noncomputable def ec53842_1252_1_4946 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4735

@[reducible] noncomputable def ec53842_1252_1_4947 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4754

@[reducible] noncomputable def ec53842_1252_1_4965 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4833

@[reducible] noncomputable def ec53842_1252_1_4970 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4755

@[reducible] noncomputable def ec53842_1252_1_4971 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4824

@[reducible] noncomputable def ec53842_1252_1_4972 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_4848

@[reducible] noncomputable def ec53842_1252_1_4974 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_4835

@[reducible] noncomputable def ec53842_1252_1_4979 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_4775

@[reducible] noncomputable def ec53842_1252_1_4980 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_4777

@[reducible] noncomputable def ec53842_1252_1_4986 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_4746

@[reducible] noncomputable def ec53842_1252_1_4998 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4855

@[reducible] noncomputable def ec53842_1252_1_5003 :
    Nat :=
  ec53842_1252_1_3131 ec53842_1252_1_2584

@[reducible] noncomputable def ec53842_1252_1_5007 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4753

@[reducible] noncomputable def ec53842_1252_1_5008 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4809

@[reducible] noncomputable def ec53842_1252_1_5013 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_4832

@[reducible] noncomputable def ec53842_1252_1_5020 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_4797

@[reducible] noncomputable def ec53842_1252_1_5025 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_1252_1_819) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) ec53842_1252_1_819 ec53842_1252_1_331 ec53842_1252_1_3886

@[reducible] noncomputable def ec53842_1252_1_5044 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 77884452878022414360403450493383213054)) ec53842_1252_1_4838

@[reducible] noncomputable def ec53842_1252_1_5046 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec53842_1252_1_635) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec53842_1252_1_635 ec53842_1252_1_340 ec53842_1252_1_3881

@[reducible] noncomputable def ec53842_1252_1_5048 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_1663 C (ec53842_1252_1_4005 ι ec_h0 C)

@[reducible] noncomputable def ec53842_1252_1_5055 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4965

@[reducible] noncomputable def ec53842_1252_1_5059 :
    Nat :=
  ec53842_1252_1_4492 ec53842_1252_1_724

@[reducible] noncomputable def ec53842_1252_1_5069 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4947

@[reducible] noncomputable def ec53842_1252_1_5077 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_4944

@[reducible] noncomputable def ec53842_1252_1_5086 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4970

@[reducible] noncomputable def ec53842_1252_1_5088 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4971

@[reducible] noncomputable def ec53842_1252_1_5093 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_2801

@[reducible] noncomputable def ec53842_1252_1_5094 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_5003

@[reducible] noncomputable def ec53842_1252_1_5111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4998

@[reducible] noncomputable def ec53842_1252_1_5113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_4986

@[reducible] noncomputable def ec53842_1252_1_5115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4935

@[reducible] noncomputable def ec53842_1252_1_5119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5008

@[reducible] noncomputable def ec53842_1252_1_5120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_4980

@[reducible] noncomputable def ec53842_1252_1_5130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4946

@[reducible] noncomputable def ec53842_1252_1_5137 :
    Nat :=
  ec53842_1252_1_4497 ec53842_1252_1_846

@[reducible] noncomputable def ec53842_1252_1_5142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_5020

@[reducible] noncomputable def ec53842_1252_1_5144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_4979

@[reducible] noncomputable def ec53842_1252_1_5147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_4974

@[reducible] noncomputable def ec53842_1252_1_5159 :
    Nat :=
  ec53842_1252_1_3113 ec53842_1252_1_2761

@[reducible] noncomputable def ec53842_1252_1_5162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_5007

@[reducible] noncomputable def ec53842_1252_1_5163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_4889

@[reducible] noncomputable def ec53842_1252_1_5171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  ec53842_1252_1_435 ec53842_1252_1_3781 ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5119

@[reducible] noncomputable def ec53842_1252_1_5176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5162

@[reducible] noncomputable def ec53842_1252_1_5180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5119

@[reducible] noncomputable def ec53842_1252_1_5198 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5162

@[reducible] noncomputable def ec53842_1252_1_5200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5130

@[reducible] noncomputable def ec53842_1252_1_5201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5144

@[reducible] noncomputable def ec53842_1252_1_5204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5055

@[reducible] noncomputable def ec53842_1252_1_5205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5088

@[reducible] noncomputable def ec53842_1252_1_5206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_5142

@[reducible] noncomputable def ec53842_1252_1_5229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5113

@[reducible] noncomputable def ec53842_1252_1_5239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5111

@[reducible] noncomputable def ec53842_1252_1_5242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5086

@[reducible] noncomputable def ec53842_1252_1_5243 :
    Nat :=
  ec53842_1252_1_5198 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5120

@[reducible] noncomputable def ec53842_1252_1_5258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5115

@[reducible] noncomputable def ec53842_1252_1_5261 :
    Nat :=
  ec53842_1252_1_4329 ec53842_1252_1_1443

@[reducible] noncomputable def ec53842_1252_1_5274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5147

@[reducible] noncomputable def ec53842_1252_1_5281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5069

@[reducible] noncomputable def ec53842_1252_1_5284 :
    Nat :=
  ec53842_1252_1_3370 ec53842_1252_1_2797

@[reducible] noncomputable def ec53842_1252_1_5286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5077

@[reducible] noncomputable def ec53842_1252_1_5294 :
    Nat :=
  ec53842_1252_1_4498 ec53842_1252_1_1075

@[reducible] noncomputable def ec53842_1252_1_5299 :
    Nat :=
  ec53842_1252_1_5180 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5163

@[reducible] noncomputable def ec53842_1252_1_5318 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5281

@[reducible] noncomputable def ec53842_1252_1_5320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53842_1252_1_377) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec53842_1252_1_377 ec53842_1252_1_328 ec53842_1252_1_4434

@[reducible] noncomputable def ec53842_1252_1_5321 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec53842_1252_1_505) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec53842_1252_1_505 ec53842_1252_1_329 ec53842_1252_1_4413

@[reducible] noncomputable def ec53842_1252_1_5328 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_1252_1_420) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec53842_1252_1_420 ec53842_1252_1_327 ec53842_1252_1_4415

@[reducible] noncomputable def ec53842_1252_1_5330 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5281

@[reducible] noncomputable def ec53842_1252_1_5336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5200

@[reducible] noncomputable def ec53842_1252_1_5342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5201

@[reducible] noncomputable def ec53842_1252_1_5347 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5299

@[reducible] noncomputable def ec53842_1252_1_5359 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5204

@[reducible] noncomputable def ec53842_1252_1_5374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5239

@[reducible] noncomputable def ec53842_1252_1_5376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5258

@[reducible] noncomputable def ec53842_1252_1_5380 :
    Nat :=
  ec53842_1252_1_4517 ec53842_1252_1_1464

@[reducible] noncomputable def ec53842_1252_1_5393 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5274

@[reducible] noncomputable def ec53842_1252_1_5402 :
    Nat :=
  ec53842_1252_1_3367 ec53842_1252_1_2931

@[reducible] noncomputable def ec53842_1252_1_5403 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5242

@[reducible] noncomputable def ec53842_1252_1_5406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5253

@[reducible] noncomputable def ec53842_1252_1_5416 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5243

@[reducible] noncomputable def ec53842_1252_1_5418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5286

@[reducible] noncomputable def ec53842_1252_1_5425 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5229

@[reducible] noncomputable def ec53842_1252_1_5430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_5206

@[reducible] noncomputable def ec53842_1252_1_5443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5309

@[reducible] noncomputable def ec53842_1252_1_5445 :
    Nat :=
  Nat.mul (nat_lit 7) ec53842_1252_1_5294

@[reducible] noncomputable def ec53842_1252_1_5452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5205

@[reducible] noncomputable def ec53842_1252_1_5469 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_526) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_526 ec53842_1252_1_2813 (ec53842_1252_1_2919 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_5477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5336

@[reducible] noncomputable def ec53842_1252_1_5481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5452

@[reducible] noncomputable def ec53842_1252_1_5486 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_5430

@[reducible] noncomputable def ec53842_1252_1_5488 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5425

@[reducible] noncomputable def ec53842_1252_1_5491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5374

@[reducible] noncomputable def ec53842_1252_1_5492 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5418

@[reducible] noncomputable def ec53842_1252_1_5493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5406

@[reducible] noncomputable def ec53842_1252_1_5510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5376

@[reducible] noncomputable def ec53842_1252_1_5512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5443

@[reducible] noncomputable def ec53842_1252_1_5521 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5342

@[reducible] noncomputable def ec53842_1252_1_5523 :
    Nat :=
  ec53842_1252_1_5180 ec53842_1252_1_393

@[reducible] noncomputable def ec53842_1252_1_5525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5393

@[reducible] noncomputable def ec53842_1252_1_5526 :
    Nat :=
  ec53842_1252_1_3571 ec53842_1252_1_3092

@[reducible] noncomputable def ec53842_1252_1_5539 :
    Nat :=
  ec53842_1252_1_4164 ec53842_1252_1_2550

@[reducible] noncomputable def ec53842_1252_1_5544 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5403

@[reducible] noncomputable def ec53842_1252_1_5555 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5359

@[reducible] noncomputable def ec53842_1252_1_5586 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_351) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) ec53842_1252_1_351 ec53842_1252_1_2752 ec53842_1252_1_3137

@[reducible] noncomputable def ec53842_1252_1_5589 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec53842_1252_1_512) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148) ec53842_1252_1_512 ec53842_1252_1_2813 ec53842_1252_1_3111

@[reducible] noncomputable def ec53842_1252_1_5591 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_535) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_535 ec53842_1252_1_2752 ec53842_1252_1_3133

@[reducible] noncomputable def ec53842_1252_1_5596 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  ec53842_1252_1_841 ec53842_1252_1_2752 ec53842_1252_1_3104

@[reducible] noncomputable def ec53842_1252_1_5597 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_406) :=
  ec53842_1252_1_649 ec53842_1252_1_2813 ec53842_1252_1_3148

@[reducible] noncomputable def ec53842_1252_1_5600 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854305293009280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) ec53842_1252_1_408) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854305293009280) ec53842_1252_1_408 ec53842_1252_1_2752 ec53842_1252_1_3145

@[reducible] noncomputable def ec53842_1252_1_5606 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_393) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_393 ec53842_1252_1_2813 ec53842_1252_1_3112

@[reducible] noncomputable def ec53842_1252_1_5607 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_516) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_516 ec53842_1252_1_2752 ec53842_1252_1_3119

@[reducible] noncomputable def ec53842_1252_1_5611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_493) :=
  ec53842_1252_1_670 ec53842_1252_1_2752 ec53842_1252_1_3128

@[reducible] noncomputable def ec53842_1252_1_5614 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_525) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_525 ec53842_1252_1_2813 ec53842_1252_1_3124

@[reducible] noncomputable def ec53842_1252_1_5615 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_380) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) ec53842_1252_1_380 ec53842_1252_1_2813 ec53842_1252_1_3135

@[reducible] noncomputable def ec53842_1252_1_5616 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_442) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_442 ec53842_1252_1_2813 ec53842_1252_1_3130

@[reducible] noncomputable def ec53842_1252_1_5628 :
    Nat :=
  Nat.add ec53842_1252_1_3265 ec53842_1252_1_3459

@[reducible] noncomputable def ec53842_1252_1_5629 :
    Nat :=
  ec53842_1252_1_5180 ec53842_1252_1_712

@[reducible] noncomputable def ec53842_1252_1_5642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5488

@[reducible] noncomputable def ec53842_1252_1_5643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_5486

@[reducible] noncomputable def ec53842_1252_1_5649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5512

@[reducible] noncomputable def ec53842_1252_1_5652 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (S : Nat) ↦ ec53842_1252_1_435 (ec53842_1252_1_4475 S) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5654 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5525

@[reducible] noncomputable def ec53842_1252_1_5668 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5521

@[reducible] noncomputable def ec53842_1252_1_5676 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5491

@[reducible] noncomputable def ec53842_1252_1_5678 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5510

@[reducible] noncomputable def ec53842_1252_1_5680 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5492

@[reducible] noncomputable def ec53842_1252_1_5683 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (c : Nat) ↦ ec53842_1252_1_435 (ec53842_1252_1_4353 c) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5688 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5544

@[reducible] noncomputable def ec53842_1252_1_5699 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5481

@[reducible] noncomputable def ec53842_1252_1_5706 :
    Nat :=
  ec53842_1252_1_5176 ec53842_1252_1_788

@[reducible] noncomputable def ec53842_1252_1_5708 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5555

@[reducible] noncomputable def ec53842_1252_1_5711 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5493

@[reducible] noncomputable def ec53842_1252_1_5718 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_5523

@[reducible] noncomputable def ec53842_1252_1_5724 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5477

@[reducible] noncomputable def ec53842_1252_1_5727 :
    Nat :=
  ec53842_1252_1_4168 ec53842_1252_1_2685

@[reducible] noncomputable def ec53842_1252_1_5737 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5649

@[reducible] noncomputable def ec53842_1252_1_5738 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5643

@[reducible] noncomputable def ec53842_1252_1_5742 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5643

@[reducible] noncomputable def ec53842_1252_1_5743 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5649

@[reducible] noncomputable def ec53842_1252_1_5750 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5708

@[reducible] noncomputable def ec53842_1252_1_5753 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5676

@[reducible] noncomputable def ec53842_1252_1_5759 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5676

@[reducible] noncomputable def ec53842_1252_1_5760 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5680

@[reducible] noncomputable def ec53842_1252_1_5763 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5708

@[reducible] noncomputable def ec53842_1252_1_5773 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5680

@[reducible] noncomputable def ec53842_1252_1_5778 :
    Nat :=
  ec53842_1252_1_5773 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5779 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5724

@[reducible] noncomputable def ec53842_1252_1_5782 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_5706

@[reducible] noncomputable def ec53842_1252_1_5784 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_435 (ec53842_1252_1_4530 ι ec_h0) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5785 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (c : Nat) ↦ ec53842_1252_1_435 (ec53842_1252_1_4661 c) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5788 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_435 (ec53842_1252_1_4553 ι ec_h0) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5811 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5688

@[reducible] noncomputable def ec53842_1252_1_5812 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5642

@[reducible] noncomputable def ec53842_1252_1_5813 :
    Nat :=
  ec53842_1252_1_4164 ec53842_1252_1_2851

@[reducible] noncomputable def ec53842_1252_1_5822 :
    Nat :=
  ec53842_1252_1_5742 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5711

@[reducible] noncomputable def ec53842_1252_1_5827 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5678

@[reducible] noncomputable def ec53842_1252_1_5829 :
    Nat :=
  Nat.add ec53842_1252_1_3506 ec53842_1252_1_3423

@[reducible] noncomputable def ec53842_1252_1_5831 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5699

@[reducible] noncomputable def ec53842_1252_1_5838 :
    Nat :=
  ec53842_1252_1_4514 ec53842_1252_1_2498

@[reducible] noncomputable def ec53842_1252_1_5842 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5654

@[reducible] noncomputable def ec53842_1252_1_5856 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5668

@[reducible] noncomputable def ec53842_1252_1_5867 :
    Nat :=
  ec53842_1252_1_5750 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5868 :
    Nat :=
  ec53842_1252_1_5759 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5878 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5831

@[reducible] noncomputable def ec53842_1252_1_5882 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5827

@[reducible] noncomputable def ec53842_1252_1_5884 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5831

@[reducible] noncomputable def ec53842_1252_1_5885 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5779

@[reducible] noncomputable def ec53842_1252_1_5887 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5827

@[reducible] noncomputable def ec53842_1252_1_5889 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5779

@[reducible] noncomputable def ec53842_1252_1_5898 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5812

@[reducible] noncomputable def ec53842_1252_1_5904 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5811

@[reducible] noncomputable def ec53842_1252_1_5910 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  ec53842_1252_1_435 ec53842_1252_1_4813 ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5913 :
    Nat :=
  ec53842_1252_1_5884 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5920 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5856

@[reducible] noncomputable def ec53842_1252_1_5927 :
    Nat :=
  ec53842_1252_1_5887 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5928 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5778

@[reducible] noncomputable def ec53842_1252_1_5934 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5867

@[reducible] noncomputable def ec53842_1252_1_5942 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5842

@[reducible] noncomputable def ec53842_1252_1_5952 :
    Nat :=
  ec53842_1252_1_4168 ec53842_1252_1_3023

@[reducible] noncomputable def ec53842_1252_1_5970 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5822

@[reducible] noncomputable def ec53842_1252_1_5978 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5823

@[reducible] noncomputable def ec53842_1252_1_5993 :
    Nat :=
  ec53842_1252_1_5885 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_6010 :
    Nat :=
  ec53842_1252_1_5743 ec53842_1252_1_204

@[reducible] noncomputable def ec53842_1252_1_6012 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5868

@[reducible] noncomputable def ec53842_1252_1_6023 :
    Nat :=
  ec53842_1252_1_292 ec53842_1252_1_5829

@[reducible] noncomputable def ec53842_1252_1_6045 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_6010

@[reducible] noncomputable def ec53842_1252_1_6051 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5904

@[reducible] noncomputable def ec53842_1252_1_6060 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5920

@[reducible] noncomputable def ec53842_1252_1_6066 :
    Nat :=
  ec53842_1252_1_4496 ec53842_1252_1_2833

@[reducible] noncomputable def ec53842_1252_1_6069 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_6010

@[reducible] noncomputable def ec53842_1252_1_6074 :
    Nat :=
  ec53842_1252_1_5743 ec53842_1252_1_347

@[reducible] noncomputable def ec53842_1252_1_6075 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_5993

@[reducible] noncomputable def ec53842_1252_1_6076 :
    Nat :=
  ec53842_1252_1_5738 ec53842_1252_1_540

@[reducible] noncomputable def ec53842_1252_1_6078 :
    Nat :=
  ec53842_1252_1_5885 ec53842_1252_1_169

@[reducible] noncomputable def ec53842_1252_1_6081 :
    Nat :=
  Nat.add ec53842_1252_1_3688 ec53842_1252_1_3749

@[reducible] noncomputable def ec53842_1252_1_6082 :
    Nat :=
  ec53842_1252_1_4517 ec53842_1252_1_2805

@[reducible] noncomputable def ec53842_1252_1_6101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5898

@[reducible] noncomputable def ec53842_1252_1_6115 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5927

@[reducible] noncomputable def ec53842_1252_1_6132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5942

@[reducible] noncomputable def ec53842_1252_1_6136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5978

@[reducible] noncomputable def ec53842_1252_1_6173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6060

@[reducible] noncomputable def ec53842_1252_1_6185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6051

@[reducible] noncomputable def ec53842_1252_1_6188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_6132

@[reducible] noncomputable def ec53842_1252_1_6202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6136

@[reducible] noncomputable def ec53842_1252_1_6213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6101

@[reducible] noncomputable def ec53842_1252_1_6226 :
    Nat :=
  ec53842_1252_1_4507 ec53842_1252_1_3083

@[reducible] noncomputable def ec53842_1252_1_6236 :
    Nat :=
  ec53842_1252_1_5737 ec53842_1252_1_674

@[reducible] noncomputable def ec53842_1252_1_6245 :
    Nat :=
  ec53842_1252_1_4325 ec53842_1252_1_3357

@[reducible] noncomputable def ec53842_1252_1_6257 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_6078

@[reducible] noncomputable def ec53842_1252_1_6262 :
    Nat :=
  ec53842_1252_1_4330 ec53842_1252_1_3270

@[reducible] noncomputable def ec53842_1252_1_6265 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_6074

@[reducible] noncomputable def ec53842_1252_1_6290 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6188

@[reducible] noncomputable def ec53842_1252_1_6302 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6188

@[reducible] noncomputable def ec53842_1252_1_6308 :
    Nat :=
  ec53842_1252_1_5887 ec53842_1252_1_809

@[reducible] noncomputable def ec53842_1252_1_6313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6202

@[reducible] noncomputable def ec53842_1252_1_6317 :
    Nat :=
  ec53842_1252_1_4326 ec53842_1252_1_3428

@[reducible] noncomputable def ec53842_1252_1_6337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6173

@[reducible] noncomputable def ec53842_1252_1_6342 :
    Nat :=
  ec53842_1252_1_5750 ec53842_1252_1_1073

@[reducible] noncomputable def ec53842_1252_1_6344 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_6236

@[reducible] noncomputable def ec53842_1252_1_6347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6185

@[reducible] noncomputable def ec53842_1252_1_6359 :
    Nat :=
  ec53842_1252_1_5742 ec53842_1252_1_1068

@[reducible] noncomputable def ec53842_1252_1_6365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6213

@[reducible] noncomputable def ec53842_1252_1_6369 :
    Nat :=
  ec53842_1252_1_5773 ec53842_1252_1_1059

@[reducible] noncomputable def ec53842_1252_1_6374 :
    Nat :=
  ec53842_1252_1_5180 ec53842_1252_1_2505

@[reducible] noncomputable def ec53842_1252_1_6382 :
    Nat :=
  ec53842_1252_1_4507 ec53842_1252_1_3250

@[reducible] noncomputable def ec53842_1252_1_6397 :
    Nat :=
  ec53842_1252_1_5759 ec53842_1252_1_1156

@[reducible] noncomputable def ec53842_1252_1_6417 :
    Nat :=
  ec53842_1252_1_48 ec53842_1252_1_6257

@[reducible] noncomputable def ec53842_1252_1_6423 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19660899)) ec53842_1252_1_6265

@[reducible] noncomputable def ec53842_1252_1_6434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6347

@[reducible] noncomputable def ec53842_1252_1_6445 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6313

@[reducible] noncomputable def ec53842_1252_1_6452 :
    Nat :=
  ec53842_1252_1_5753 ec53842_1252_1_1746

@[reducible] noncomputable def ec53842_1252_1_6464 :
    Nat :=
  ec53842_1252_1_5760 ec53842_1252_1_1757

@[reducible] noncomputable def ec53842_1252_1_6467 :
    Nat :=
  ec53842_1252_1_5773 ec53842_1252_1_1757

@[reducible] noncomputable def ec53842_1252_1_6475 :
    Nat :=
  ec53842_1252_1_5743 ec53842_1252_1_1645

@[reducible] noncomputable def ec53842_1252_1_6498 :
    Nat :=
  ec53842_1252_1_5180 ec53842_1252_1_2664

@[reducible] noncomputable def ec53842_1252_1_6502 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6365

@[reducible] noncomputable def ec53842_1252_1_6509 :
    Nat :=
  ec53842_1252_1_5889 ec53842_1252_1_1295

@[reducible] noncomputable def ec53842_1252_1_6510 :
    Nat :=
  ec53842_1252_1_4326 ec53842_1252_1_3650

@[reducible] noncomputable def ec53842_1252_1_6515 :
    Nat :=
  ec53842_1252_1_5742 ec53842_1252_1_1603

@[reducible] noncomputable def ec53842_1252_1_6516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6337

@[reducible] noncomputable def ec53842_1252_1_6520 :
    Nat :=
  ec53842_1252_1_4496 ec53842_1252_1_3389

@[reducible] noncomputable def ec53842_1252_1_6524 :
    Nat :=
  Nat.add ec53842_1252_1_4079 ec53842_1252_1_3880

@[reducible] noncomputable def ec53842_1252_1_6529 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_6515

@[reducible] noncomputable def ec53842_1252_1_6536 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) ec53842_1252_1_417) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_726 (ec53842_1252_1_4530 ι ec_h0) ec53842_1252_1_2727

@[reducible] noncomputable def ec53842_1252_1_6546 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_6509

@[reducible] noncomputable def ec53842_1252_1_6551 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_477) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_477 ec53842_1252_1_3009 ec53842_1252_1_4489

@[reducible] noncomputable def ec53842_1252_1_6554 :
    Nat :=
  ec53842_1252_1_5760 ec53842_1252_1_1911

@[reducible] noncomputable def ec53842_1252_1_6563 :
    Nat :=
  ec53842_1252_1_4496 ec53842_1252_1_3601

@[reducible] noncomputable def ec53842_1252_1_6564 :
    Nat :=
  ec53842_1252_1_5737 ec53842_1252_1_1889

@[reducible] noncomputable def ec53842_1252_1_6565 :
    Nat :=
  ec53842_1252_1_4498 ec53842_1252_1_3671

@[reducible] noncomputable def ec53842_1252_1_6570 :
    Nat :=
  Nat.add ec53842_1252_1_3628 ec53842_1252_1_4424

@[reducible] noncomputable def ec53842_1252_1_6573 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6445

@[reducible] noncomputable def ec53842_1252_1_6596 :
    Nat :=
  ec53842_1252_1_5763 ec53842_1252_1_1833

@[reducible] noncomputable def ec53842_1252_1_6600 :
    Nat :=
  ec53842_1252_1_5738 ec53842_1252_1_1994

@[reducible] noncomputable def ec53842_1252_1_6609 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6464

@[reducible] noncomputable def ec53842_1252_1_6614 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6516

@[reducible] noncomputable def ec53842_1252_1_6619 :
    Nat :=
  ec53842_1252_1_4675 ec53842_1252_1_3493

@[reducible] noncomputable def ec53842_1252_1_6621 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6452

@[reducible] noncomputable def ec53842_1252_1_6624 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6502

@[reducible] noncomputable def ec53842_1252_1_6630 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6434

@[reducible] noncomputable def ec53842_1252_1_6636 :
    Nat :=
  Nat.add ec53842_1252_1_3894 ec53842_1252_1_4323

@[reducible] noncomputable def ec53842_1252_1_6642 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614

@[reducible] noncomputable def ec53842_1252_1_6648 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614

@[reducible] noncomputable def ec53842_1252_1_6650 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_1252_1_444) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) ec53842_1252_1_444 ec53842_1252_1_4813 ec53842_1252_1_2728

@[reducible] noncomputable def ec53842_1252_1_6652 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_435 (ec53842_1252_1_5626 ι ec_h0 C) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_6656 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_435 (ec53842_1252_1_5645 ι ec_h0 C c) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_6659 :
    Nat :=
  ec53842_1252_1_3575 ec53842_1252_1_4773

@[reducible] noncomputable def ec53842_1252_1_6662 :
    Nat :=
  ec53842_1252_1_5180 ec53842_1252_1_3006

@[reducible] noncomputable def ec53842_1252_1_6664 :
    Nat :=
  Nat.add ec53842_1252_1_4801 ec53842_1252_1_3520

@[reducible] noncomputable def ec53842_1252_1_6666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6624

@[reducible] noncomputable def ec53842_1252_1_6670 :
    Nat :=
  ec53842_1252_1_4514 ec53842_1252_1_3835

@[reducible] noncomputable def ec53842_1252_1_6671 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6596

@[reducible] noncomputable def ec53842_1252_1_6675 :
    Nat :=
  ec53842_1252_1_5882 ec53842_1252_1_1991

@[reducible] noncomputable def ec53842_1252_1_6680 :
    Nat :=
  ec53842_1252_1_5742 ec53842_1252_1_2141

@[reducible] noncomputable def ec53842_1252_1_6700 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6564

@[reducible] noncomputable def ec53842_1252_1_6703 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6573

@[reducible] noncomputable def ec53842_1252_1_6708 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6600

@[reducible] noncomputable def ec53842_1252_1_6713 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6554

@[reducible] noncomputable def ec53842_1252_1_6728 :
    Nat :=
  ec53842_1252_1_5173 ec53842_1252_1_3006

@[reducible] noncomputable def ec53842_1252_1_6736 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6630

@[reducible] noncomputable def ec53842_1252_1_6752 :
    Nat :=
  ec53842_1252_1_4495 ec53842_1252_1_3879

@[reducible] noncomputable def ec53842_1252_1_6762 :
    Nat :=
  ec53842_1252_1_292 ec53842_1252_1_6570

@[reducible] noncomputable def ec53842_1252_1_6778 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6703

@[reducible] noncomputable def ec53842_1252_1_6786 :
    Nat :=
  ec53842_1252_1_4492 ec53842_1252_1_4113

@[reducible] noncomputable def ec53842_1252_1_6797 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6675

@[reducible] noncomputable def ec53842_1252_1_6800 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6666

@[reducible] noncomputable def ec53842_1252_1_6808 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6728

@[reducible] noncomputable def ec53842_1252_1_6814 :
    Nat :=
  Nat.add ec53842_1252_1_4018 ec53842_1252_1_4383

@[reducible] noncomputable def ec53842_1252_1_6817 :
    Nat :=
  Nat.add ec53842_1252_1_4640 ec53842_1252_1_3921

@[reducible] noncomputable def ec53842_1252_1_6823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6736

@[reducible] noncomputable def ec53842_1252_1_6824 :
    Nat :=
  Nat.add ec53842_1252_1_3980 ec53842_1252_1_4499

@[reducible] noncomputable def ec53842_1252_1_6845 :
    Nat :=
  ec53842_1252_1_4876 ec53842_1252_1_3639

@[reducible] noncomputable def ec53842_1252_1_6857 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_277

@[reducible] noncomputable def ec53842_1252_1_6862 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6800

@[reducible] noncomputable def ec53842_1252_1_6868 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346) :=
  ec53842_1252_1_791 ec53842_1252_1_3781 ec53842_1252_1_4299

@[reducible] noncomputable def ec53842_1252_1_6873 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6800

@[reducible] noncomputable def ec53842_1252_1_6876 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  ec53842_1252_1_435 ec53842_1252_1_5881 ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_6877 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_6659

@[reducible] noncomputable def ec53842_1252_1_6892 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6823

@[reducible] noncomputable def ec53842_1252_1_6900 :
    Nat :=
  ec53842_1252_1_4517 ec53842_1252_1_4251

@[reducible] noncomputable def ec53842_1252_1_6903 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_6857

@[reducible] noncomputable def ec53842_1252_1_6912 :
    Nat :=
  ec53842_1252_1_4497 ec53842_1252_1_4276

@[reducible] noncomputable def ec53842_1252_1_6916 :
    Nat :=
  ec53842_1252_1_5173 ec53842_1252_1_3408

@[reducible] noncomputable def ec53842_1252_1_6931 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6778

@[reducible] noncomputable def ec53842_1252_1_6954 :
    Nat :=
  ec53842_1252_1_4496 ec53842_1252_1_4226

@[reducible] noncomputable def ec53842_1252_1_6988 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6931

@[reducible] noncomputable def ec53842_1252_1_6992 :
    Nat :=
  ec53842_1252_1_249 ec53842_1252_1_6817

@[reducible] noncomputable def ec53842_1252_1_6994 :
    Nat :=
  ec53842_1252_1_188 ec53842_1252_1_6845

@[reducible] noncomputable def ec53842_1252_1_6997 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6931

@[reducible] noncomputable def ec53842_1252_1_7003 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6916

@[reducible] noncomputable def ec53842_1252_1_7011 :
    Nat :=
  ec53842_1252_1_6862 ec53842_1252_1_35

@[reducible] noncomputable def ec53842_1252_1_7012 :
    Nat :=
  ec53842_1252_1_5173 ec53842_1252_1_3735

@[reducible] noncomputable def ec53842_1252_1_7029 :
    Nat :=
  ec53842_1252_1_6988 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_7045 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6892

@[reducible] noncomputable def ec53842_1252_1_7048 :
    Nat :=
  Nat.add ec53842_1252_1_3724 ec53842_1252_1_5093

@[reducible] noncomputable def ec53842_1252_1_7051 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_6912

@[reducible] noncomputable def ec53842_1252_1_7057 :
    Nat :=
  ec53842_1252_1_4673 ec53842_1252_1_4295

@[reducible] noncomputable def ec53842_1252_1_7065 :
    Nat :=
  Nat.add ec53842_1252_1_4388 ec53842_1252_1_4343

@[reducible] noncomputable def ec53842_1252_1_7099 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_714

@[reducible] noncomputable def ec53842_1252_1_7143 :
    Nat :=
  Nat.add ec53842_1252_1_4651 ec53842_1252_1_4476

@[reducible] noncomputable def ec53842_1252_1_7170 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_7029

@[reducible] noncomputable def ec53842_1252_1_7171 :
    Nat :=
  Nat.add ec53842_1252_1_4657 ec53842_1252_1_4437

@[reducible] noncomputable def ec53842_1252_1_7173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7045

@[reducible] noncomputable def ec53842_1252_1_7183 :
    Nat :=
  Nat.add ec53842_1252_1_3802 ec53842_1252_1_5159

@[reducible] noncomputable def ec53842_1252_1_7193 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_7057

@[reducible] noncomputable def ec53842_1252_1_7207 :
    Nat :=
  Nat.add ec53842_1252_1_3695 ec53842_1252_1_5284

@[reducible] noncomputable def ec53842_1252_1_7219 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_7012

@[reducible] noncomputable def ec53842_1252_1_7228 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 71434239999)) ec53842_1252_1_7048

@[reducible] noncomputable def ec53842_1252_1_7249 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346) :=
  fun (c : Nat) ↦ ec53842_1252_1_791 (ec53842_1252_1_4353 c) ec53842_1252_1_4299

@[reducible] noncomputable def ec53842_1252_1_7269 :
    Nat :=
  Nat.add ec53842_1252_1_4856 ec53842_1252_1_4448

@[reducible] noncomputable def ec53842_1252_1_7282 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346) :=
  fun (S : Nat) ↦ ec53842_1252_1_791 (ec53842_1252_1_4475 S) ec53842_1252_1_4299

@[reducible] noncomputable def ec53842_1252_1_7289 :
    Nat :=
  ec53842_1252_1_6997 ec53842_1252_1_367

@[reducible] noncomputable def ec53842_1252_1_7298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7173

@[reducible] noncomputable def ec53842_1252_1_7299 :
    Nat :=
  ec53842_1252_1_6873 ec53842_1252_1_655

@[reducible] noncomputable def ec53842_1252_1_7322 :
    Nat :=
  ec53842_1252_1_6290 ec53842_1252_1_2496

@[reducible] noncomputable def ec53842_1252_1_7333 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 58982399999)) ec53842_1252_1_7207

@[reducible] noncomputable def ec53842_1252_1_7335 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_7289

@[reducible] noncomputable def ec53842_1252_1_7342 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 64946175999)) ec53842_1252_1_7183

@[reducible] noncomputable def ec53842_1252_1_7345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7298

@[reducible] noncomputable def ec53842_1252_1_7360 :
    Nat :=
  ec53842_1252_1_6290 ec53842_1252_1_2682

@[reducible] noncomputable def ec53842_1252_1_7377 :
    Nat :=
  ec53842_1252_1_6997 ec53842_1252_1_727

@[reducible] noncomputable def ec53842_1252_1_7404 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (c : Nat) ↦ ec53842_1252_1_435 (ec53842_1252_1_6461 c) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_7414 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_791 (ec53842_1252_1_4553 ι ec_h0) ec53842_1252_1_4299

@[reducible] noncomputable def ec53842_1252_1_7424 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346) :=
  fun (c : Nat) ↦ ec53842_1252_1_791 (ec53842_1252_1_4661 c) ec53842_1252_1_4299

@[reducible] noncomputable def ec53842_1252_1_7425 :
    Nat :=
  Nat.add ec53842_1252_1_4743 ec53842_1252_1_4663

@[reducible] noncomputable def ec53842_1252_1_7451 :
    Nat :=
  Nat.add ec53842_1252_1_4749 ec53842_1252_1_4840

@[reducible] noncomputable def ec53842_1252_1_7470 :
    Nat :=
  Nat.add ec53842_1252_1_4903 ec53842_1252_1_4599

@[reducible] noncomputable def ec53842_1252_1_7475 :
    Nat :=
  Nat.add ec53842_1252_1_5402 ec53842_1252_1_4137

@[reducible] noncomputable def ec53842_1252_1_7484 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7345

@[reducible] noncomputable def ec53842_1252_1_7500 :
    Nat :=
  Nat.add ec53842_1252_1_5013 ec53842_1252_1_4637

@[reducible] noncomputable def ec53842_1252_1_7518 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec53842_1252_1_805) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148) ec53842_1252_1_805 ec53842_1252_1_3009 ec53842_1252_1_5589

@[reducible] noncomputable def ec53842_1252_1_7572 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7484

@[reducible] noncomputable def ec53842_1252_1_7601 :
    Nat :=
  ec53842_1252_1_5878 ec53842_1252_1_3689

@[reducible] noncomputable def ec53842_1252_1_7603 :
    Nat :=
  ec53842_1252_1_249 ec53842_1252_1_7500

@[reducible] noncomputable def ec53842_1252_1_7606 :
    Nat :=
  ec53842_1252_1_303 ec53842_1252_1_7470

@[reducible] noncomputable def ec53842_1252_1_7610 :
    Nat :=
  ec53842_1252_1_96 ec53842_1252_1_7475

@[reducible] noncomputable def ec53842_1252_1_7611 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572

@[reducible] noncomputable def ec53842_1252_1_7612 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572

@[reducible] noncomputable def ec53842_1252_1_7620 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_7451

@[reducible] noncomputable def ec53842_1252_1_7628 :
    Nat :=
  Nat.add ec53842_1252_1_5137 ec53842_1252_1_4763

@[reducible] noncomputable def ec53842_1252_1_7630 :
    Nat :=
  ec53842_1252_1_5763 ec53842_1252_1_4000

@[reducible] noncomputable def ec53842_1252_1_7639 :
    Nat :=
  Nat.add ec53842_1252_1_4227 ec53842_1252_1_5526

@[reducible] noncomputable def ec53842_1252_1_7646 :
    Nat :=
  ec53842_1252_1_7612 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_7654 :
    Nat :=
  ec53842_1252_1_6290 ec53842_1252_1_3214

@[reducible] noncomputable def ec53842_1252_1_7678 :
    Nat :=
  ec53842_1252_1_7611 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_7685 :
    Nat :=
  ec53842_1252_1_5173 ec53842_1252_1_4809

@[reducible] noncomputable def ec53842_1252_1_7723 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_7646

@[reducible] noncomputable def ec53842_1252_1_7724 :
    Nat :=
  Nat.add ec53842_1252_1_4456 ec53842_1252_1_5539

@[reducible] noncomputable def ec53842_1252_1_7726 :
    Nat :=
  ec53842_1252_1_6648 ec53842_1252_1_2751

@[reducible] noncomputable def ec53842_1252_1_7751 :
    Nat :=
  ec53842_1252_1_6873 ec53842_1252_1_2435

@[reducible] noncomputable def ec53842_1252_1_7760 :
    Nat :=
  ec53842_1252_1_5198 ec53842_1252_1_5007

@[reducible] noncomputable def ec53842_1252_1_7768 :
    Nat :=
  ec53842_1252_1_5759 ec53842_1252_1_4266

@[reducible] noncomputable def ec53842_1252_1_7780 :
    Nat :=
  ec53842_1252_1_5889 ec53842_1252_1_4094

@[reducible] noncomputable def ec53842_1252_1_7789 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_7678

@[reducible] noncomputable def ec53842_1252_1_7798 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_7628

@[reducible] noncomputable def ec53842_1252_1_7808 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_7639

@[reducible] noncomputable def ec53842_1252_1_7842 :
    Nat :=
  Nat.add ec53842_1252_1_5727 ec53842_1252_1_4355

@[reducible] noncomputable def ec53842_1252_1_7843 :
    Nat :=
  ec53842_1252_1_5330 ec53842_1252_1_4947

@[reducible] noncomputable def ec53842_1252_1_7847 :
    Nat :=
  ec53842_1252_1_5889 ec53842_1252_1_4199

@[reducible] noncomputable def ec53842_1252_1_7852 :
    Nat :=
  ec53842_1252_1_6302 ec53842_1252_1_3649

@[reducible] noncomputable def ec53842_1252_1_7857 :
    Nat :=
  ec53842_1252_1_5884 ec53842_1252_1_4305

@[reducible] noncomputable def ec53842_1252_1_7865 :
    Nat :=
  ec53842_1252_1_5753 ec53842_1252_1_4386

@[reducible] noncomputable def ec53842_1252_1_7883 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5153960689663)) ec53842_1252_1_7724

@[reducible] noncomputable def ec53842_1252_1_7899 :
    Nat :=
  ec53842_1252_1_6302 ec53842_1252_1_3893

@[reducible] noncomputable def ec53842_1252_1_7907 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_3299

@[reducible] noncomputable def ec53842_1252_1_7910 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_7843

@[reducible] noncomputable def ec53842_1252_1_7914 :
    Nat :=
  ec53842_1252_1_5318 ec53842_1252_1_5069

@[reducible] noncomputable def ec53842_1252_1_7917 :
    Nat :=
  ec53842_1252_1_7612 ec53842_1252_1_638

@[reducible] noncomputable def ec53842_1252_1_7920 :
    Nat :=
  ec53842_1252_1_5887 ec53842_1252_1_4365

@[reducible] noncomputable def ec53842_1252_1_7923 :
    Nat :=
  ec53842_1252_1_5878 ec53842_1252_1_4427

@[reducible] noncomputable def ec53842_1252_1_7970 :
    Nat :=
  Nat.mul (nat_lit 7) ec53842_1252_1_7914

@[reducible] noncomputable def ec53842_1252_1_7971 :
    Nat :=
  Nat.add ec53842_1252_1_5628 ec53842_1252_1_4827

@[reducible] noncomputable def ec53842_1252_1_7976 :
    Nat :=
  Nat.mul (nat_lit 256) ec53842_1252_1_7917

@[reducible] noncomputable def ec53842_1252_1_7993 :
    Nat :=
  ec53842_1252_1_5885 ec53842_1252_1_4669

@[reducible] noncomputable def ec53842_1252_1_8002 :
    Nat :=
  ec53842_1252_1_7611 ec53842_1252_1_1045

@[reducible] noncomputable def ec53842_1252_1_8009 :
    Nat :=
  ec53842_1252_1_6290 ec53842_1252_1_4030

@[reducible] noncomputable def ec53842_1252_1_8021 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_3523

@[reducible] noncomputable def ec53842_1252_1_8045 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_8009

@[reducible] noncomputable def ec53842_1252_1_8051 :
    Nat :=
  ec53842_1252_1_5753 ec53842_1252_1_4998

@[reducible] noncomputable def ec53842_1252_1_8054 :
    Nat :=
  ec53842_1252_1_4868 ec53842_1252_1_5838

@[reducible] noncomputable def ec53842_1252_1_8065 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_8021

@[reducible] noncomputable def ec53842_1252_1_8068 :
    Nat :=
  Nat.add ec53842_1252_1_5952 ec53842_1252_1_4642

@[reducible] noncomputable def ec53842_1252_1_8070 :
    Nat :=
  ec53842_1252_1_5878 ec53842_1252_1_4824

@[reducible] noncomputable def ec53842_1252_1_8084 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_3705

@[reducible] noncomputable def ec53842_1252_1_8086 :
    Nat :=
  Nat.add ec53842_1252_1_6814 ec53842_1252_1_3189

@[reducible] noncomputable def ec53842_1252_1_8092 :
    Nat :=
  ec53842_1252_1_6290 ec53842_1252_1_4181

@[reducible] noncomputable def ec53842_1252_1_8095 :
    Nat :=
  ec53842_1252_1_5889 ec53842_1252_1_4735

@[reducible] noncomputable def ec53842_1252_1_8122 :
    Nat :=
  ec53842_1252_1_6862 ec53842_1252_1_3532

@[reducible] noncomputable def ec53842_1252_1_8126 :
    Nat :=
  ec53842_1252_1_5759 ec53842_1252_1_5111

@[reducible] noncomputable def ec53842_1252_1_8127 :
    Nat :=
  Nat.add ec53842_1252_1_4887 ec53842_1252_1_5813

@[reducible] noncomputable def ec53842_1252_1_8138 :
    Nat :=
  ec53842_1252_1_5750 ec53842_1252_1_5055

@[reducible] noncomputable def ec53842_1252_1_8144 :
    Nat :=
  ec53842_1252_1_5753 ec53842_1252_1_5111

@[reducible] noncomputable def ec53842_1252_1_8145 :
    Nat :=
  Nat.add ec53842_1252_1_4622 ec53842_1252_1_6081

@[reducible] noncomputable def ec53842_1252_1_8146 :
    Nat :=
  ec53842_1252_1_7611 ec53842_1252_1_1985

@[reducible] noncomputable def ec53842_1252_1_8153 :
    Nat :=
  ec53842_1252_1_7612 ec53842_1252_1_1985

@[reducible] noncomputable def ec53842_1252_1_8158 :
    Nat :=
  ec53842_1252_1_5884 ec53842_1252_1_4971

@[reducible] noncomputable def ec53842_1252_1_8170 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_8068

@[reducible] noncomputable def ec53842_1252_1_8176 :
    Nat :=
  ec53842_1252_1_73 ec53842_1252_1_8054

@[reducible] noncomputable def ec53842_1252_1_8178 :
    Nat :=
  Nat.add ec53842_1252_1_4170 ec53842_1252_1_6524

@[reducible] noncomputable def ec53842_1252_1_8184 :
    Nat :=
  Nat.mul (nat_lit 4096) ec53842_1252_1_8144

@[reducible] noncomputable def ec53842_1252_1_8189 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_8122

@[reducible] noncomputable def ec53842_1252_1_8202 :
    Nat :=
  ec53842_1252_1_5884 ec53842_1252_1_5088

@[reducible] noncomputable def ec53842_1252_1_8207 :
    Nat :=
  ec53842_1252_1_5887 ec53842_1252_1_5115

@[reducible] noncomputable def ec53842_1252_1_8209 :
    Nat :=
  ec53842_1252_1_5889 ec53842_1252_1_5130

@[reducible] noncomputable def ec53842_1252_1_8223 :
    Nat :=
  Nat.mul (nat_lit 1024) ec53842_1252_1_8126

@[reducible] noncomputable def ec53842_1252_1_8227 :
    Nat :=
  Nat.mul (nat_lit 20000) ec53842_1252_1_8138

@[reducible] noncomputable def ec53842_1252_1_8236 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_8127

@[reducible] noncomputable def ec53842_1252_1_8240 :
    Nat :=
  ec53842_1252_1_26 ec53842_1252_1_8145

@[reducible] noncomputable def ec53842_1252_1_8267 :
    Nat :=
  ec53842_1252_1_6302 ec53842_1252_1_4835

@[reducible] noncomputable def ec53842_1252_1_8295 :
    Nat :=
  ec53842_1252_1_7611 ec53842_1252_1_2413

@[reducible] noncomputable def ec53842_1252_1_8326 :
    Nat :=
  Nat.add ec53842_1252_1_3627 ec53842_1252_1_7065

@[reducible] noncomputable def ec53842_1252_1_8328 :
    Nat :=
  ec53842_1252_1_7611 ec53842_1252_1_2581

@[reducible] noncomputable def ec53842_1252_1_8333 :
    Nat :=
  Nat.add ec53842_1252_1_6082 ec53842_1252_1_5059

@[reducible] noncomputable def ec53842_1252_1_8433 :
    Nat :=
  ec53842_1252_1_6988 ec53842_1252_1_4006

@[reducible] noncomputable def ec53842_1252_1_8440 :
    Nat :=
  ec53842_1252_1_5885 ec53842_1252_1_5477

@[reducible] noncomputable def ec53842_1252_1_8441 :
    Nat :=
  Nat.add ec53842_1252_1_5629 ec53842_1252_1_5718

@[reducible] noncomputable def ec53842_1252_1_8447 :
    Nat :=
  ec53842_1252_1_308 ec53842_1252_1_8333

@[reducible] noncomputable def ec53842_1252_1_8452 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8326

@[reducible] noncomputable def ec53842_1252_1_8473 :
    Nat :=
  ec53842_1252_1_6302 ec53842_1252_1_5274

@[reducible] noncomputable def ec53842_1252_1_8478 :
    Nat :=
  Nat.add ec53842_1252_1_6245 ec53842_1252_1_5261

@[reducible] noncomputable def ec53842_1252_1_8527 :
    Nat :=
  Nat.add ec53842_1252_1_4037 ec53842_1252_1_7143

@[reducible] noncomputable def ec53842_1252_1_8532 :
    Nat :=
  Nat.add ec53842_1252_1_4010 ec53842_1252_1_7171

@[reducible] noncomputable def ec53842_1252_1_8543 :
    Nat :=
  ec53842_1252_1_6988 ec53842_1252_1_4395

@[reducible] noncomputable def ec53842_1252_1_8553 :
    Nat :=
  Nat.add ec53842_1252_1_6619 ec53842_1252_1_4972

@[reducible] noncomputable def ec53842_1252_1_8569 :
    Nat :=
  ec53842_1252_1_34 ec53842_1252_1_8478

@[reducible] noncomputable def ec53842_1252_1_8580 :
    Nat :=
  ec53842_1252_1_6862 ec53842_1252_1_4746

@[reducible] noncomputable def ec53842_1252_1_8588 :
    Nat :=
  Nat.add ec53842_1252_1_6374 ec53842_1252_1_5347

@[reducible] noncomputable def ec53842_1252_1_8594 :
    Nat :=
  ec53842_1252_1_6988 ec53842_1252_1_4614

@[reducible] noncomputable def ec53842_1252_1_8612 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8527

@[reducible] noncomputable def ec53842_1252_1_8613 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8532

@[reducible] noncomputable def ec53842_1252_1_8614 :
    Nat :=
  Nat.add ec53842_1252_1_5094 ec53842_1252_1_6664

@[reducible] noncomputable def ec53842_1252_1_8645 :
    Nat :=
  Nat.add ec53842_1252_1_6498 ec53842_1252_1_5347

@[reducible] noncomputable def ec53842_1252_1_8681 :
    Nat :=
  ec53842_1252_1_6873 ec53842_1252_1_5113

@[reducible] noncomputable def ec53842_1252_1_8689 :
    Nat :=
  Nat.add ec53842_1252_1_6565 ec53842_1252_1_5445

@[reducible] noncomputable def ec53842_1252_1_8710 :
    Nat :=
  ec53842_1252_1_6648 ec53842_1252_1_5342

@[reducible] noncomputable def ec53842_1252_1_8714 :
    Nat :=
  Nat.add ec53842_1252_1_4352 ec53842_1252_1_7269

@[reducible] noncomputable def ec53842_1252_1_8720 :
    Nat :=
  ec53842_1252_1_188 ec53842_1252_1_8614

@[reducible] noncomputable def ec53842_1252_1_8761 :
    Nat :=
  Nat.add ec53842_1252_1_6662 ec53842_1252_1_5347

@[reducible] noncomputable def ec53842_1252_1_8771 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_5521

@[reducible] noncomputable def ec53842_1252_1_8801 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8714

@[reducible] noncomputable def ec53842_1252_1_8805 :
    Nat :=
  Nat.add ec53842_1252_1_6369 ec53842_1252_1_5928

@[reducible] noncomputable def ec53842_1252_1_8812 :
    Nat :=
  Nat.add ec53842_1252_1_6397 ec53842_1252_1_6012

@[reducible] noncomputable def ec53842_1252_1_8834 :
    Nat :=
  Nat.add ec53842_1252_1_6359 ec53842_1252_1_5970

@[reducible] noncomputable def ec53842_1252_1_8835 :
    Nat :=
  Nat.add ec53842_1252_1_6342 ec53842_1252_1_5934

@[reducible] noncomputable def ec53842_1252_1_8870 :
    Nat :=
  Nat.add ec53842_1252_1_6467 ec53842_1252_1_5928

@[reducible] noncomputable def ec53842_1252_1_8875 :
    Nat :=
  Nat.add ec53842_1252_1_6308 ec53842_1252_1_6115

@[reducible] noncomputable def ec53842_1252_1_8878 :
    Nat :=
  Nat.add ec53842_1252_1_5380 ec53842_1252_1_6900

@[reducible] noncomputable def ec53842_1252_1_8881 :
    Nat :=
  Nat.add ec53842_1252_1_6344 ec53842_1252_1_6045

@[reducible] noncomputable def ec53842_1252_1_8919 :
    Nat :=
  Nat.add ec53842_1252_1_6475 ec53842_1252_1_6069

@[reducible] noncomputable def ec53842_1252_1_8948 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 196618)) ec53842_1252_1_8881

@[reducible] noncomputable def ec53842_1252_1_8979 :
    Nat :=
  Nat.add ec53842_1252_1_6546 ec53842_1252_1_6075

@[reducible] noncomputable def ec53842_1252_1_9010 :
    Nat :=
  Nat.add ec53842_1252_1_6317 ec53842_1252_1_6510

@[reducible] noncomputable def ec53842_1252_1_9025 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 744488)) ec53842_1252_1_8979

@[reducible] noncomputable def ec53842_1252_1_9075 :
    Nat :=
  Nat.add ec53842_1252_1_6954 ec53842_1252_1_6066

@[reducible] noncomputable def ec53842_1252_1_9090 :
    Nat :=
  Nat.add ec53842_1252_1_6520 ec53842_1252_1_6563

@[reducible] noncomputable def ec53842_1252_1_9133 :
    Nat :=
  ec53842_1252_1_6529 ec53842_1252_1_6680

@[reducible] noncomputable def ec53842_1252_1_9179 :
    Nat :=
  Nat.add ec53842_1252_1_6636 ec53842_1252_1_6762

@[reducible] noncomputable def ec53842_1252_1_9195 :
    Nat :=
  Nat.add ec53842_1252_1_7760 ec53842_1252_1_5416

@[reducible] noncomputable def ec53842_1252_1_9326 :
    Nat :=
  Nat.add ec53842_1252_1_7051 ec53842_1252_1_6670

@[reducible] noncomputable def ec53842_1252_1_9367 :
    Nat :=
  ec53842_1252_1_24 ec53842_1252_1_9326

@[reducible] noncomputable def ec53842_1252_1_9524 :
    Nat :=
  Nat.add ec53842_1252_1_7620 ec53842_1252_1_6877

@[reducible] noncomputable def ec53842_1252_1_9563 :
    Nat :=
  Nat.add ec53842_1252_1_6992 ec53842_1252_1_7603

@[reducible] noncomputable def ec53842_1252_1_9970 :
    Nat :=
  Nat.add ec53842_1252_1_6808 ec53842_1252_1_8645

@[reducible] noncomputable def ec53842_1252_1_9971 :
    Nat :=
  Nat.add ec53842_1252_1_7726 ec53842_1252_1_8065

@[reducible] noncomputable def ec53842_1252_1_9974 :
    Nat :=
  Nat.add ec53842_1252_1_6752 ec53842_1252_1_8689

@[reducible] noncomputable def ec53842_1252_1_9975 :
    Nat :=
  Nat.add ec53842_1252_1_7601 ec53842_1252_1_8202

@[reducible] noncomputable def ec53842_1252_1_9988 :
    Nat :=
  Nat.add ec53842_1252_1_7910 ec53842_1252_1_7970

@[reducible] noncomputable def ec53842_1252_1_9989 :
    Nat :=
  Nat.add ec53842_1252_1_7322 ec53842_1252_1_8473

@[reducible] noncomputable def ec53842_1252_1_9991 :
    Nat :=
  Nat.add ec53842_1252_1_7377 ec53842_1252_1_8433

@[reducible] noncomputable def ec53842_1252_1_9992 :
    Nat :=
  Nat.add ec53842_1252_1_6621 ec53842_1252_1_8812

@[reducible] noncomputable def ec53842_1252_1_9994 :
    Nat :=
  Nat.add ec53842_1252_1_6609 ec53842_1252_1_8805

@[reducible] noncomputable def ec53842_1252_1_9995 :
    Nat :=
  Nat.add ec53842_1252_1_8070 ec53842_1252_1_7857

@[reducible] noncomputable def ec53842_1252_1_9996 :
    Nat :=
  Nat.add ec53842_1252_1_8092 ec53842_1252_1_7852

@[reducible] noncomputable def ec53842_1252_1_9997 :
    Nat :=
  Nat.add ec53842_1252_1_7630 ec53842_1252_1_8227

@[reducible] noncomputable def ec53842_1252_1_10000 :
    Nat :=
  Nat.add ec53842_1252_1_8452 ec53842_1252_1_7333

@[reducible] noncomputable def ec53842_1252_1_10001 :
    Nat :=
  Nat.add ec53842_1252_1_7610 ec53842_1252_1_8240

@[reducible] noncomputable def ec53842_1252_1_10002 :
    Nat :=
  Nat.add ec53842_1252_1_7193 ec53842_1252_1_8553

@[reducible] noncomputable def ec53842_1252_1_10003 :
    Nat :=
  ec53842_1252_1_251 ec53842_1252_1_9974

@[reducible] noncomputable def ec53842_1252_1_10004 :
    Nat :=
  ec53842_1252_1_151 ec53842_1252_1_9971

@[reducible] noncomputable def ec53842_1252_1_10005 :
    Nat :=
  ec53842_1252_1_127 ec53842_1252_1_9975

@[reducible] noncomputable def ec53842_1252_1_10006 :
    Nat :=
  ec53842_1252_1_254 ec53842_1252_1_9970

@[reducible] noncomputable def ec53842_1252_1_10007 :
    Nat :=
  Nat.add ec53842_1252_1_6708 ec53842_1252_1_8834

@[reducible] noncomputable def ec53842_1252_1_10008 :
    Nat :=
  Nat.add ec53842_1252_1_7798 ec53842_1252_1_8176

@[reducible] noncomputable def ec53842_1252_1_10009 :
    Nat :=
  Nat.add ec53842_1252_1_6423 ec53842_1252_1_8948

@[reducible] noncomputable def ec53842_1252_1_10010 :
    Nat :=
  ec53842_1252_1_7335 ec53842_1252_1_8543

@[reducible] noncomputable def ec53842_1252_1_10011 :
    Nat :=
  Nat.add ec53842_1252_1_8594 ec53842_1252_1_7170

@[reducible] noncomputable def ec53842_1252_1_10012 :
    Nat :=
  Nat.add ec53842_1252_1_7360 ec53842_1252_1_8473

@[reducible] noncomputable def ec53842_1252_1_10013 :
    Nat :=
  Nat.add ec53842_1252_1_8045 ec53842_1252_1_7899

@[reducible] noncomputable def ec53842_1252_1_10014 :
    Nat :=
  Nat.add ec53842_1252_1_8184 ec53842_1252_1_7768

@[reducible] noncomputable def ec53842_1252_1_10015 :
    Nat :=
  Nat.add ec53842_1252_1_6262 ec53842_1252_1_9010

@[reducible] noncomputable def ec53842_1252_1_10016 :
    Nat :=
  Nat.add ec53842_1252_1_7219 ec53842_1252_1_8588

@[reducible] noncomputable def ec53842_1252_1_10017 :
    Nat :=
  Nat.add ec53842_1252_1_7808 ec53842_1252_1_8178

@[reducible] noncomputable def ec53842_1252_1_10018 :
    Nat :=
  Nat.add ec53842_1252_1_6671 ec53842_1252_1_8835

@[reducible] noncomputable def ec53842_1252_1_10019 :
    Nat :=
  Nat.add ec53842_1252_1_7907 ec53842_1252_1_8084

@[reducible] noncomputable def ec53842_1252_1_10020 :
    Nat :=
  Nat.add ec53842_1252_1_7654 ec53842_1252_1_8267

@[reducible] noncomputable def ec53842_1252_1_10021 :
    Nat :=
  Nat.add ec53842_1252_1_8189 ec53842_1252_1_7751

@[reducible] noncomputable def ec53842_1252_1_10022 :
    Nat :=
  ec53842_1252_1_247 ec53842_1252_1_9992

@[reducible] noncomputable def ec53842_1252_1_10023 :
    Nat :=
  Nat.add ec53842_1252_1_8801 ec53842_1252_1_6824

@[reducible] noncomputable def ec53842_1252_1_10024 :
    Nat :=
  ec53842_1252_1_142 ec53842_1252_1_10002

@[reducible] noncomputable def ec53842_1252_1_10025 :
    Nat :=
  ec53842_1252_1_43 ec53842_1252_1_9996

@[reducible] noncomputable def ec53842_1252_1_10026 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_9995

@[reducible] noncomputable def ec53842_1252_1_10027 :
    Nat :=
  ec53842_1252_1_81 ec53842_1252_1_9997

@[reducible] noncomputable def ec53842_1252_1_10028 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255999)) ec53842_1252_1_9988

@[reducible] noncomputable def ec53842_1252_1_10029 :
    Nat :=
  ec53842_1252_1_60 ec53842_1252_1_9989

@[reducible] noncomputable def ec53842_1252_1_10030 :
    Nat :=
  ec53842_1252_1_185 ec53842_1252_1_9991

@[reducible] noncomputable def ec53842_1252_1_10031 :
    Nat :=
  ec53842_1252_1_174 ec53842_1252_1_9994

@[reducible] noncomputable def ec53842_1252_1_10032 :
    Nat :=
  Nat.add ec53842_1252_1_7842 ec53842_1252_1_8170

@[reducible] noncomputable def ec53842_1252_1_10034 :
    Nat :=
  Nat.add ec53842_1252_1_7865 ec53842_1252_1_8223

@[reducible] noncomputable def ec53842_1252_1_10035 :
    Nat :=
  Nat.add ec53842_1252_1_9367 ec53842_1252_1_5044

@[reducible] noncomputable def ec53842_1252_1_10036 :
    Nat :=
  Nat.add ec53842_1252_1_8612 ec53842_1252_1_7228

@[reducible] noncomputable def ec53842_1252_1_10037 :
    Nat :=
  Nat.add ec53842_1252_1_6713 ec53842_1252_1_8870

@[reducible] noncomputable def ec53842_1252_1_10038 :
    Nat :=
  Nat.add ec53842_1252_1_8771 ec53842_1252_1_6903

@[reducible] noncomputable def ec53842_1252_1_10039 :
    Nat :=
  Nat.add ec53842_1252_1_7923 ec53842_1252_1_8158

@[reducible] noncomputable def ec53842_1252_1_10040 :
    Nat :=
  Nat.add ec53842_1252_1_6994 ec53842_1252_1_8720

@[reducible] noncomputable def ec53842_1252_1_10041 :
    Nat :=
  Nat.add ec53842_1252_1_8710 ec53842_1252_1_7099

@[reducible] noncomputable def ec53842_1252_1_10042 :
    Nat :=
  Nat.add ec53842_1252_1_7847 ec53842_1252_1_8209

@[reducible] noncomputable def ec53842_1252_1_10043 :
    Nat :=
  Nat.add ec53842_1252_1_7971 ec53842_1252_1_8086

@[reducible] noncomputable def ec53842_1252_1_10044 :
    Nat :=
  Nat.add ec53842_1252_1_8095 ec53842_1252_1_7993

@[reducible] noncomputable def ec53842_1252_1_10045 :
    Nat :=
  Nat.add ec53842_1252_1_8295 ec53842_1252_1_7789

@[reducible] noncomputable def ec53842_1252_1_10046 :
    Nat :=
  Nat.add ec53842_1252_1_8580 ec53842_1252_1_7299

@[reducible] noncomputable def ec53842_1252_1_10047 :
    Nat :=
  Nat.add ec53842_1252_1_7011 ec53842_1252_1_8681

@[reducible] noncomputable def ec53842_1252_1_10048 :
    Nat :=
  Nat.add ec53842_1252_1_3963 ec53842_1252_1_9563

@[reducible] noncomputable def ec53842_1252_1_10049 :
    Nat :=
  ec53842_1252_1_43 ec53842_1252_1_10020

@[reducible] noncomputable def ec53842_1252_1_10050 :
    Nat :=
  ec53842_1252_1_146 ec53842_1252_1_10012

@[reducible] noncomputable def ec53842_1252_1_10051 :
    Nat :=
  Nat.add ec53842_1252_1_4158 ec53842_1252_1_9524

@[reducible] noncomputable def ec53842_1252_1_10052 :
    Nat :=
  Nat.add ec53842_1252_1_7425 ec53842_1252_1_8569

@[reducible] noncomputable def ec53842_1252_1_10053 :
    Nat :=
  ec53842_1252_1_297 ec53842_1252_1_10016

@[reducible] noncomputable def ec53842_1252_1_10054 :
    Nat :=
  ec53842_1252_1_321 ec53842_1252_1_10007

@[reducible] noncomputable def ec53842_1252_1_10055 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_10015

@[reducible] noncomputable def ec53842_1252_1_10056 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74)) ec53842_1252_1_10014

@[reducible] noncomputable def ec53842_1252_1_10057 :
    Nat :=
  ec53842_1252_1_185 ec53842_1252_1_10010

@[reducible] noncomputable def ec53842_1252_1_10058 :
    Nat :=
  ec53842_1252_1_146 ec53842_1252_1_10013

@[reducible] noncomputable def ec53842_1252_1_10059 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_10021

@[reducible] noncomputable def ec53842_1252_1_10060 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39427275489279574)) ec53842_1252_1_10018

@[reducible] noncomputable def ec53842_1252_1_10061 :
    Nat :=
  Nat.add ec53842_1252_1_7685 ec53842_1252_1_8441

@[reducible] noncomputable def ec53842_1252_1_10062 :
    Nat :=
  Nat.add ec53842_1252_1_7723 ec53842_1252_1_8328

@[reducible] noncomputable def ec53842_1252_1_10063 :
    Nat :=
  Nat.add ec53842_1252_1_8613 ec53842_1252_1_7342

@[reducible] noncomputable def ec53842_1252_1_10064 :
    Nat :=
  Nat.add ec53842_1252_1_7003 ec53842_1252_1_8761

@[reducible] noncomputable def ec53842_1252_1_10065 :
    Nat :=
  Nat.add ec53842_1252_1_6417 ec53842_1252_1_9025

@[reducible] noncomputable def ec53842_1252_1_10066 :
    Nat :=
  Nat.add ec53842_1252_1_7883 ec53842_1252_1_8236

@[reducible] noncomputable def ec53842_1252_1_10067 :
    Nat :=
  Nat.add ec53842_1252_1_8153 ec53842_1252_1_8002

@[reducible] noncomputable def ec53842_1252_1_10068 :
    Nat :=
  Nat.add ec53842_1252_1_8207 ec53842_1252_1_7920

@[reducible] noncomputable def ec53842_1252_1_10069 :
    Nat :=
  Nat.add ec53842_1252_1_6797 ec53842_1252_1_8875

@[reducible] noncomputable def ec53842_1252_1_10070 :
    Nat :=
  Nat.add ec53842_1252_1_7606 ec53842_1252_1_8447

@[reducible] noncomputable def ec53842_1252_1_10071 :
    Nat :=
  Nat.add ec53842_1252_1_6076 ec53842_1252_1_9133

@[reducible] noncomputable def ec53842_1252_1_10072 :
    Nat :=
  Nat.add ec53842_1252_1_6700 ec53842_1252_1_8919

@[reducible] noncomputable def ec53842_1252_1_10073 :
    Nat :=
  Nat.add ec53842_1252_1_7976 ec53842_1252_1_8146

@[reducible] noncomputable def ec53842_1252_1_10074 :
    Nat :=
  Nat.add ec53842_1252_1_5782 ec53842_1252_1_9195

@[reducible] noncomputable def ec53842_1252_1_10075 :
    Nat :=
  Nat.add ec53842_1252_1_8878 ec53842_1252_1_6786

@[reducible] noncomputable def ec53842_1252_1_10076 :
    Nat :=
  Nat.add ec53842_1252_1_6226 ec53842_1252_1_9075

@[reducible] noncomputable def ec53842_1252_1_10078 :
    Nat :=
  ec53842_1252_1_286 ec53842_1252_1_10044

@[reducible] noncomputable def ec53842_1252_1_10079 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 183500799)) ec53842_1252_1_10046

@[reducible] noncomputable def ec53842_1252_1_10080 :
    Nat :=
  ec53842_1252_1_251 ec53842_1252_1_10047

@[reducible] noncomputable def ec53842_1252_1_10081 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_10034

@[reducible] noncomputable def ec53842_1252_1_10082 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 44)) ec53842_1252_1_10037

@[reducible] noncomputable def ec53842_1252_1_10083 :
    Nat :=
  ec53842_1252_1_151 ec53842_1252_1_10041

@[reducible] noncomputable def ec53842_1252_1_10084 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_10039

@[reducible] noncomputable def ec53842_1252_1_10086 :
    Nat :=
  Nat.add ec53842_1252_1_6382 ec53842_1252_1_9090

@[reducible] noncomputable def ec53842_1252_1_10087 :
    Nat :=
  Nat.add ec53842_1252_1_6023 ec53842_1252_1_9179

@[reducible] noncomputable def ec53842_1252_1_10088 :
    Nat :=
  Nat.add ec53842_1252_1_7780 ec53842_1252_1_8440

@[reducible] noncomputable def ec53842_1252_1_10089 :
    Nat :=
  Nat.add ec53842_1252_1_8051 ec53842_1252_1_8126

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable (e : Layout) [Big e]

/-! ## Rank losses -/

/-- Cost in rank for one set of instruction approximations. -/
def chip : ℝ := e.recipe.length * e.dust

/-! ## Precision costs at the sample scale -/

/-- Generous log bound for samples, controls and gauges. -/
def cap : ℝ := (e.k:ℝ)^3 * e.ℓ

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_HostVerify
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

variable {s}

/-! ## Complexity of the local check -/

section
variable (s) (w : ℕ)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) :=
  ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono (by
      rw [pow_qh]
      exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 3) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap
    (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true
    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s)
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queue_depth s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_pow s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s))
    (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T s))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000) (nat_lit 0) (nat_lit 15)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat
    (nat_lit 40)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem length_ok : 2 * (stateCodec s).len < s.n := by
  exact (@Nat.lt_of_le_of_lt (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.State s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateCodec s))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.State s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateCodec s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.State s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateCodec s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.len_le (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.State s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateCodec s) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_state s (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))) (@Nat.lt_of_lt_of_le (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))

end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega

def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, by have := length_ok s; omega⟩

def middle (s : Scale) : Fin s.n :=
  ⟨(stateCodec s).len, by have := length_ok s; omega⟩

/-! ## Global cable compatibility -/

def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, "Diagonal assembly" (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ## Canonical serialization of sparse vectors -/

/-! ## Public summary coordinates -/

variable (s : Scale)

namespace Starter

variable {s} (A : Starter s)

def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)

def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)

def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)

/-- Test a public summary against the exterior data. -/
def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat

/-! ## Profiles -/

structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  admits : A.Admits x (A.net p)

/-! ## Executions

At each job, a sorted vector of rows with this key, presenting
exactly this job's summary. The job packets themselves must be canonically
sorted (and have nonzero amounts). These checks are private to one job.
-/

/-! ## Factorization of the starting value -/

end Starter

/-! ## Encoding budget and profile entropy -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseBSlabs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

namespace Starter

variable (A : Starter s)

/-! ## Slab inputs -/

abbrev Field (n : Index s) := A.Key × (Slots n → A.Packet)
abbrev Guess (n : Index s) := A.Field n × A.Vec

variable (n : Index s)

abbrev codec : Codec (A.Guess n) :=
  (A.data.key.prod (.pi fun _ => A.packetCodec)).prod (.pi fun _ => A.data.row.option)

def job (g : A.Guess n) : A.Job := ⟨g.1.1, n, g.1.2⟩

def lab (g : A.Guess n) : Terminals n → Bool :=
  A.bits (A.job n g)

def wt (g : A.Guess n) : ℤ :=
  if A.Pass (A.job n g) g.2 then A.weights (contents g.2) else 0

/-! ## Canonical formatting -/

/-! ## Summary check

A zero test on one big collection of sparse emissions:
those from all rows minus those from all packets.
-/

/-! ## Grid compilation -/

end Starter

/-! ## The compressed stage -/

namespace Stage

variable {A : Starter s} (E : Stage A)

def bundle (p : A.Profile) : ℝ :=
  bundleValue (fun j : p => E.kit j.val.index) E.gate
    (fun j => A.bits j.val) (A.temperature p)

def value (x : s.Input) : ℝ :=
  ∑ᶠ p : {p // A.Allowed x p}, E.bundle p.val

/-! ## Exposing the grammar executions inward of bundle value -/

def exponent (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.exponent (A.temperature p) (E.cost p v)

def term (p : A.Profile) (v : Jobs.Choices E.State p) : ℝ :=
  (2:ℝ) ^ E.exponent p v *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ℤ) : ℝ)

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding a compressed job execution by a multiset of rows

At a worker (given by the key and capsule length), we have a kit.
Rows are kit records, with one extra packet field. On a successful
kit execution, packets decorate designated terminal records, one
per slot (all other packet fields are blank). Each of these terminals
also acts as an **anchor**, enforcing consistency of *all* exposed
bits in its slot with the encoding of its key and packet.

Here we give additive charges for verifying an individual worker,
and prove faithful encoding and decoding (`Stage.emit`,
`Stage.faithful`, `Stage.decode`).

We keep the row structure flat so that the eventual variable-length
libraries, with a huge number of workers, will still have fast
*per-row* descriptions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

namespace Starter

variable (A : Starter s)

abbrev Worker := A.Key × Index s
def worker (j : A.Job) : A.Worker := (j.key, j.index)

def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)

end Starter

namespace Stage

variable {A : Starter s} (E : Stage A)

abbrev Color := Σ n, (E.kit n).K

def tileBit (t : E.Tile) := (E.kit t.1).bit t.2

def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst

def Anchor (t : E.Tile) := E.position t = some (first s)

/-- Flattened row codec domain, before checking decoration off anchor. -/
abbrev Raw := (A.Key × E.Tile) × A.Packet
def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank

abbrev Row := {r // E.Allowed r}

def key (r : E.Row) := r.val.1.1
def tile (r : E.Row) := r.val.1.2
def packet (r : E.Row) := r.val.2
def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)

def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => ite_eq_right h⟩

def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)

/-! ## Reading fields off terminal records -/

variable {n : Index s}

/-! ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit;
subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits.
-/

def address (t : E.Tile) := addressEmb _ (E.slot t)

def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)

def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0

def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0

/-! ## Checking the knitting, on padded colors -/

def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)

def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)

def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0

abbrev roots := Jobs.total (fun r => E.root (E.tile r))

abbrev Balanced := Bal (E.socket ∘ E.tile)

variable {V : Type} [Fintype V]

/-! ## Combining local checks -/

abbrev Local := Socket E.Color ⊕ Token s

def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)

def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseBOutput
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: assembling the smaller soup

The public coordinates, gate dimensions and volume check are
global. The root count check is local to a key. All remaining checks
are local to a worker, i.e. key and packet count.

This file constructs the output soup `Stage.output`, and proves
its value is exactly the sum of compressed bundle values. The
re-indexing lemma is `Jobs.Faithful.tally`: the heart here is the
iff for validity at each aggregate (`aggregate_valid`) and the
ability to read out a kit execution in each valid worker fiber
(`localize`, using `Rows`).

The second half checks fast local description of this smaller soup;
we finally deduce phase B.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ### Row statistics -/

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage A)

def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0

def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0

def fee (t : E.Tile) := (E.kit t.1).charge t.2

def score (t : E.Tile) := (E.kit t.1).wt t.2

def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot

abbrev aggregate := Jobs.aggregate E.emit

variable (p : A.Profile) (v : Jobs.Choices E.State p)

/-! ### The soup -/

local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance

abbrev Small := Option E.C.D
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)

def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))

def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit

def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))

def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0

/-- The output rows are the decorated kit records.

Charge components:
* packets posted into the original public coordinates;
* grammar acceptance plus one volume coordinate, with constant offsets supplied
  at the exterior;
* key uniqueness via root count (threshold 1);
* per-worker check charges from `Rows` (threshold zero).

The output exponent adds the packet contribution to the kit fee exponent. -/
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2

def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat

/-! ### Validity of an aggregate -/

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec

abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec

abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed

abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))

abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))

abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))

/-! ### Gate fees -/

/-! ### Local checks -/

/-! ### Exterior charges -/

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorProgress
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Merging parts by heavy arcs

Given a connected partition p (i.e., each part is connected), merge according
to a star forest on the quotient, via an idempotent f on part names. Each
merger must use an arc whose weight (number of parallel edges) is "heavy" for
the source: at least a constant fraction of its load, where

    load = boundary degree + size / Q.

This ensures the loads are controlled (hence sizes are, too). Choose the stars
greedily, in descending load order, each part becoming a center just if no
earlier center has enough parallel edges to it. Then all arcs between distinct
centers are light for *both* endpoints. A layer-cake argument exploits sparsity
of simple minors to bound the total weight of these arcs by a small fraction of
all crossing darts plus error. The incident weight at non-centers is controlled
by progress: charging it to the heavy merging arcs. Thus the cross-edge count
decreases geometrically to a floor.

Here we prove the requisite estimates for one round. To keep everything
integral the `load` definition is scaled by Q throughout.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator

open Finset

variable {V I : Type}

variable [DecidableEq I] [Fintype V]

variable {G : Map V} {n p : V → I}

variable [Fintype I]

variable {f : I → I} {Q : ℕ}

theorem Step.led (h : Step G p Q f) (hp : Led G n p) :
    Led G n (fun v => f (p v)) := by
  constructor
  · intro i
    let t (v) := f (p v) = i
    have toCenter (x : Subtype t) : ∃ y : Subtype t,
        (G.induce t).Reach x y ∧ p y = i := by
      by_cases hx : f (p x) = p x
      · exact ⟨x, .refl _, hx.symm.trans x.property⟩
      obtain ⟨d, hd, _, hd'⟩ := h.dart hx
      let z : Subtype t := ⟨d.1, (congrArg f hd).trans x.property⟩
      have rz : (G.induce t).Reach x z :=
        flood (hp.part (p x)) (fun _ e => (congrArg f e).trans x.property) rfl hd
      have rz' := (G.induce t).reach_flip (z, d.2)
      rw [G.induce_flip_of_pos t (z, d.2)
        (((congrArg f hd').trans (h.idem _)).trans x.property)] at rz'
      exact ⟨_, rz.trans rz', hd'.trans x.property⟩
    intro x y
    obtain ⟨x', r, he⟩ := toCenter x
    obtain ⟨y', r', he'⟩ := toCenter y

    have hsub : ∀ v, p v = i → t v := fun _ e =>
      (congrArg f (e.trans he.symm)).trans x'.property
    exact r.trans ((flood (hp.part i) hsub he he').trans r'.symm)
  · intro v
    obtain ⟨x, hx⟩ : ∃ x, p x = f (p v) := by
      by_cases he : f (p v) = p v
      · exact ⟨_, he.symm⟩
      · obtain ⟨d, _, _, e⟩ := h.dart he
        exact ⟨_, e⟩
    obtain ⟨w, hw, hw'⟩ := hp.leader x
    exact ⟨w, (congrArg f (hw.trans hx)).trans (h.idem _), hw'.trans hx⟩

/-! ## Iterating -/

theorem iterates (G : Map V) (n : V → I) (hn : Function.Injective n)
    (p : ℕ → V → I) (p0 : p 0 = n) {b Q}
    (hs : ∀ t < 4096*b, ∃ f, Step G (p t) Q f ∧ p (t+1) = fun v => f (p t v))
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    Cut G n (p (4096*b)) a K := by
  have good (t) (ht : t ≤ 4096*b) :
      Led G n (p t) ∧ ∀ i, load G (p t) Q i ≤ 1025^t * (Q*4+1) := by
    induction t with
    | zero =>
      rw [p0, pow_zero, one_mul]
      exact ⟨.base _ _ hn, load_singleton _ _ hn _⟩
    | succ t ih =>
      obtain ⟨ihg, ih⟩ := ih (by omega)
      obtain ⟨f, hf, e⟩ := hs t (by omega)
      rw [e, pow_succ', mul_assoc]
      exact ⟨hf.led ihg, fun i => le_trans (hf.load_le i) (Nat.mul_le_mul_left _ (ih i))⟩
  have reach (t) (ht : t ≤ 4096*b) (i) : load G (p t) Q i ≤ K :=
    ((good t ht).2 i).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) ht)).trans hK)
  have led := (good _ le_rfl).1
  refine ⟨led.part, led.leader, fun i => ?_, ?_⟩
  · rw [←vol_card]
    exact le_trans (Nat.le_add_left ..) (reach _ le_rfl i)

  · intro k hk
    have raw (t) (ht : t < 4096*b) :
        Q * G.cross (p t) + 4096 * (Q * G.cross (p (t+1))) ≤
          4096 * (Q * G.cross (p t)) + (Nat.card V + K * k) := by
      obtain ⟨f, hf, e⟩ := hs t ht
      rw [e, ←add_assoc (4096 * (Q * G.cross (p t)))]
      exact hf.progress (good t ht.le).1.part (reach t ht.le) hk
    have bound : Q * G.cross (p (4096*b)) - (Nat.card V + K * k) ≤ Nat.card V := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
      exact (decay (fun t => Q * G.cross (p t)) _ b raw).trans (calc
        Q * G.cross (p 0) ≤ Q * Nat.card (Dart V) :=
          Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)
        _ = 4*Q * Nat.card V := by
          rw [Nat.card_prod, Nat.card_fin, mul_comm _ 4, ← mul_assoc, mul_comm Q 4]
        _ ≤ 2^b * Nat.card V := Nat.mul_le_mul_right _ hb)
    have := Nat.mul_le_mul_right (G.cross (p (4096*b))) ha
    rw [mul_assoc] at this
    omega

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

variable {I V : Type}

namespace Parent

variable {M : ℕ}

variable {G : Map V} {root : V → Bool} {p : V → Label M}

theorem Valid.preconn (h : Valid G root p) (hr : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨_, e, hx⟩ := (h.path x).reached
  obtain ⟨_, e', hy⟩ := (h.path y).reached
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm

theorem exists_valid [Finite V] (hm : Nat.card V ≤ M) (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : V → Label M, Valid G root p := by
  classical
  obtain ⟨r, er, _⟩ := hr
  have hex (v) : ∃ n, Path G root v n := by
    refine (hg r v).induct (P := fun v => ∃ n, Path G root v n) ⟨_, .nil _ er⟩ ?_
    rintro x i ⟨n, h⟩
    exact ⟨_, .step (G.adj_flip (x, i)).symm h⟩
  let d (v) := Nat.find (hex v)
  have path (v) : Path G root v (d v) := Nat.find_spec (hex v)
  have zero (v) (e : root v = true) : d v = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ (.nil _ e))

  have lip (v) (i) : d v ≤ d (G.flip (v, i)).1 + 1 :=
    Nat.find_min' _ (.step (G.adj_flip (v, i)) (path _))
  have down (v) (e : root v = false) : ∃ i, d v = d (G.flip (v, i)).1 + 1 := by
    have h := path v
    generalize hv : d v = n at h ⊢
    cases h with
    | nil _ ee => simp [e] at ee
    | step a h =>
      obtain ⟨i, rfl⟩ := a
      exact ⟨i, le_antisymm (hv ▸ lip v i) (Nat.succ_le_succ (Nat.find_min' _ h))⟩
  have bound (v) : d v < M := by
    have surj (k) (z) (hk : k ≤ d z) : ∃ x, d x = k := by
      induction z using (measure d).wf.induction with
      | h z ih =>
        rcases hk.eq_or_lt with he | h
        · exact ⟨z, he.symm⟩
        have e : root z = false := Bool.eq_false_iff.mpr fun t => by have := zero z t; omega
        obtain ⟨i, hi⟩ := down z e
        exact ih _ (Nat.lt_of_succ_le hi.symm.le) (by omega)
    choose f hf using fun k : Fin (d v + 1) => surj k v (Nat.le_of_lt_succ k.isLt)
    have h := Nat.card_le_card_of_injective f
      (fun i j e => Fin.ext ((hf i).symm.trans ((congrArg d e).trans (hf j))))
    rw [Nat.card_fin] at h
    exact lt_of_lt_of_le h hm
  have slot (v) : ∃ i : Port,
      (root v = true → i = 0) ∧
      (root v = false → d v = d (G.flip (v, i)).1 + 1 ∧
        ∀ j, d v = d (G.flip (v, j)).1 + 1 → i ≤ j) := by
    cases e : root v
    · let s := Finset.univ.filter fun i => d v = d (G.flip (v, i)).1 + 1
      have h : s.Nonempty := by simpa [s, Finset.Nonempty] using down v e
      refine ⟨s.min' h, by simp, fun _ => ⟨?_, fun j hj => ?_⟩⟩
      · exact (Finset.mem_filter.mp (s.min'_mem h)).2
      · exact s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · exact ⟨0, by simp⟩
  choose slot hs using slot
  exact ⟨fun v => (⟨d v, bound v⟩, slot v), fun v =>
    ⟨lip v, fun e => ⟨zero v e, (hs v).1 e⟩, (hs v).2⟩⟩

variable {s wt : V → ℕ}

/-! ## Names by intervals -/

variable {n : V → ℕ}

/-! ## Packaging the local certificates -/

variable {t u : ℕ}

theorem count [Fintype V] (c : V → Row M t u)
    (hr : ∃! x, root x = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) (wt v)) (v : V) :
    (c v).2.2.val = ∑ u, wt u := by
  obtain ⟨hp, ht⟩ := checked (wt := wt) c fun v => (h v).1
  obtain ⟨r, er, _⟩ := id hr
  have const := (hp.preconn hr v r).const (fun x => (c x).2.2)
    (fun d => (h d.1).2.2 d.2)

  exact (congrArg Fin.val const).trans (((h r).2.1 er).trans (ht.root_val hp hr r er))

/-- Local certificate for sums. -/
def sumScheme (M B : ℕ) : SumScheme M B where
  alphabet := Row M (M*B) (M*B+1)
  finite := inferInstance
  card := by
    have ht : M*B + 1 ≤ (M+B+2)^2 := by rw [pow_two, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht ht
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg wt hw := by
    let := Fintype.ofFinite V
    have hb : ∑ u, wt u ≤ M*B := calc
      _ ≤ ∑ _u : V, B := Finset.sum_le_sum fun u _ => hw u
      _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right B hm
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp wt
    let c (v : V) : Row M (M*B) (M*B+1) :=
      (p v, ⟨s v, Nat.lt_succ_of_le ((ht.bound hp hr v).trans hb)⟩, ⟨_, Nat.lt_succ_of_le hb⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, fun e => (ht.root_val hp hr v e).symm, fun _ => rfl⟩, ?_⟩
    intro b hb'
    obtain ⟨hp', ht'⟩ := checked (wt := wt) b fun v => (hb' v).1
    have p_eq := hp'.unique hp

    rw [p_eq] at ht'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun (uniq _ ht') v)) (Fin.ext (count b hr hb' v)))
  sound _ _ hr _ b hb' v := count b hr hb' v

/-- Number-and-connect certificate. -/
def nameScheme (M : ℕ) : NameScheme M where
  alphabet := Row M M M
  finite := inferInstance
  card := by
    have ht : M+1 ≤ (M+2)^2 := by rw [pow_two, mul_add]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht (by omega)
  test := NameCheck
  name r := r.2.2
  valid {V} _ G root hm hr hg := by
    let := Fintype.ofFinite V
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp (fun _ => 1)
    obtain ⟨n, hn⟩ := prefix_exists hp s
    have rangeS (v) : s v < M+1 := by
      have hs := ht.bound hp hr v
      simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le
        ((show s v ≤ Nat.card V by simpa [Nat.card_eq_fintype_card] using hs).trans hm)
    let c (v) : Row M M M := (p v, ⟨s v, rangeS v⟩,
      ⟨n v, lt_of_lt_of_le ((hn.numbering hp ht hr).2 v) hm⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, hn v⟩, ?_⟩
    intro b hb
    obtain ⟨hp', ht'⟩ := checked (wt := fun _ => 1) b fun v => (hb v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have hn' := checkedPrefix b hb
    rw [p_eq, s_eq] at hn'

    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun s_eq v)) (Fin.ext (congrFun (hn'.unique hp hn) v)))
  sound {V} _ G root hr c hc := by
    let := Fintype.ofFinite V
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    have hn := checkedPrefix c hc
    have inj : Injective (fun v => (c v).2.2) :=
      fun _ _ e => (hn.numbering hp ht hr).1 (congrArg Fin.val e)
    exact ⟨hp.preconn hr, inj, by simpa using Nat.card_le_card_of_injective _ inj⟩
  rooted G root c hc v := by
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    obtain ⟨r, er, _⟩ := (hp.path v).reached
    exact ⟨r, er⟩

end Parent
end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Round
open Function Finset

variable {M : ℕ}

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

/-! ## Local certificate -/

abbrev sums (M : ℕ) := Parent.sumScheme M 4
abbrev Label (M : ℕ) := Block.Label (sums M) (Header M) Stat

def merge (r : Label M) : Fin M := r.1.1

def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test (sums M) (system M Q)

variable {G p}

def Valid (G : Map V) (n p : V → Fin M) (Q : ℕ) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u, p u, c u)) v)

variable {n : V → Fin M}

theorem valid (hn : Injective n) (hp : Led G n p) :
    ∃! c, Valid G n p Q c :=
  Block.compile (sums M) hn hp (solved G p Q hn)

theorem step (hn : Injective n) (hp : Led G n p) {c} (hc : Valid G n p Q c) :
    ∃ f, Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  obtain ⟨h, ok, eq⟩ := Block.Valid.solution (S := sums M) hc hn hp (solved G p Q hn).exists
  exact ⟨_, ((solution_iff ..).mp ok).2.2.2.step, fun v => congrArg Prod.fst (congrFun eq v)⟩

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorConstruction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

abbrev Label (M t : ℕ) := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)

variable {M t : ℕ}

def Test (Q : ℕ) (e : Env (Fin M × Label M t)) : Prop :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i : Fin t,
    Round.Test Q (e.map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)

def key (r : Label M t) := r.1 (Fin.last t)

variable {V : Type} [Fintype V]

def Valid (G : Map V) (n : V → Fin M) (Q : ℕ) (s : V → Label M t) :=
  ∀ v, Test Q (G.env (fun v => (n v, s v)) v)

variable (G : Map V) (n : V → Fin M)

theorem certificate (hn : Injective n) (Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    (∃! s : V → Label M (4096*b), Valid G n Q s) ∧
    ∀ s : V → Label M (4096*b), Valid G n Q s → Cut G n (key ∘ s) a K := by
  let P := {p // Led G n p}
  choose c ok uniq using fun p : P => Round.valid Q hn p.property
  choose f step eq using fun p : P => Round.step Q hn p.property (ok p)
  let init : P := ⟨n, .base _ _ hn⟩
  let go (p : P) : P := ⟨fun v => f p (p.val v), (step p).led p.property⟩
  let p : ℕ → P := Nat.rec init (fun _ => go)
  have peq (i) (v) : (p (i+1)).val v = Round.merge (c (p i) v) :=
    (eq (p i) v).symm
  let t := 4096*b
  let s (v) : Label M t := (fun i => (p i.val).val v, fun i => c (p i.val) v)
  have hs : Valid G n Q s := fun v => ⟨rfl, fun i => ⟨ok (p i.val) v, peq i.val v⟩⟩
  have only (w : V → Label M t) (hw : Valid G n Q w) : w = s := by

    let correct (i : Fin (t+1)) := (fun v => (w v).1 i) = (p i.val).val
    have rd (i : Fin t) (hi : correct i.castSucc) :
        (fun v => (w v).2 i) = c (p i.val) := by
      apply uniq (p i.val)
      have hi : (fun v => (w v).1 i.castSucc) = (p i.val).val := hi
      rw [←hi]
      exact fun v => ((hw v).2 i).1
    have all (i : Fin (t+1)) : correct i := by
      induction i using Fin.induction with
      | zero => exact funext fun v => (hw v).1
      | succ i ih =>
          refine funext fun v => (((hw v).2 i).2.trans ?_).trans (peq i.val v).symm
          exact congrArg Round.merge (congrFun (rd i ih) v)
    funext v
    exact Prod.ext (funext fun i => congrFun (all i) v)
      (funext fun i => congrFun (rd i (all _)) v)
  refine ⟨⟨s, hs, only⟩, fun w hw => ?_⟩
  rw [only w hw]
  exact iterates G n hn (fun i => (p i).val) rfl
    (fun i _ => ⟨_, step (p i), rfl⟩) ha hb hK

def scheme (M Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M (4096*b)
  finite := inferInstance
  test := Test Q
  key := key
  valid {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).1
  cut {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).2

end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorFast
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The separator tests in the DSL

They involve only bounded scans and arithmetic on unsigned quantities. We
assume (very generous) budgets; see `room` hypotheses in the final results
here.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Fast
open Graded

variable {M Q t : ℕ} {σ : Type} {S : Source σ}

abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)

abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)

abbrev roundInput (M : ℕ) :=
  (Codec.fin M).prod ((Codec.fin M).prod (round M))

abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod
    (Codec.pi fun _ : Fin t => round M)

abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)

/-! ## Tree checks -/

/-! ## Header stats and checks -/

/-! ## Iteration -/

end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end


