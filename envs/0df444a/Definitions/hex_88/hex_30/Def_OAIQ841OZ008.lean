-- Prove2me | Definitions.hex_88.hex_30.Def_OAIQ841OZ008
-- name    : OAIQ841OZ008
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T11:22:48.794802+00:00
-- url     : https://prove2.me/theorems/8830d54d-ec67-554b-bc2f-b734fb27c6cf
-- title:
--   Definitions bundle OAIQ841OZ008 of the split of OpenAI, Algebraic independence of odd zeta values
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1570 declarations of OpenAI's Lean: 1371 definitions, 31 inductive types or structures, 9 instances and 159 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Curves.CoverReady`, `OAI.NumberTheory.Transcendence.Curves.CoverReadyQual`, `OAI.NumberTheory.Transcendence.Curves.Covering.isoFiberOver`, `OAI.NumberTheory.Transcendence.Curves.FiniteLabels.Arrow`, `OAI.NumberTheory.Transcendence.Curves.FiniteLabels.Arrow.act`, `OAI.NumberTheory.Transcendence.Curves.FiniteLabels.F`, `OAI.NumberTheory.Transcendence.Curves.FiniteLabels.FrameTag`, `OAI.NumberTheory.Transcendence.Curves.FiniteLabels.FrameTag.tag`, `OAI.NumberTheory.Transcendence.Curves.FiniteLabels.GroupMat`, `OAI.NumberTheory.Transcendence.Curves.FiniteLabels.Stable`, `OAI.NumberTheory.Transcendence.Curves.FiniteLabels.action`, `OAI.NumberTheory.Transcendence.Curves.FiniteLabels.coverOf`, `OAI.NumberTheory.Transcendence.Curves.FiniteLabels.loop`, `OAI.NumberTheory.Transcendence.Curves.FiniteLabels.mat`, `OAI.NumberTheory.Transcendence.Curves.FiniteLabels.thenArrow`, `OAI.NumberTheory.Transcendence.Curves.FrameAtlas.action`, `OAI.NumberTheory.Transcendence.Curves.FrameAtlas.basis`, `OAI.NumberTheory.Transcendence.Curves.FrameAtlas.frame`, `OAI.NumberTheory.Transcendence.Curves.FrameAtlas.sheaf`, `OAI.NumberTheory.Transcendence.Curves.FreeCover`, `OAI.NumberTheory.Transcendence.Curves.FreeLine`, `OAI.NumberTheory.Transcendence.Curves.GM.Aligned`, `OAI.NumberTheory.Transcendence.Curves.GM.R`, `OAI.NumberTheory.Transcendence.Curves.GM.base`, `OAI.NumberTheory.Transcendence.Curves.GM.empty`, `OAI.NumberTheory.Transcendence.Curves.GM.expPath`, `OAI.NumberTheory.Transcendence.Curves.GM.forms`, `OAI.NumberTheory.Transcendence.Curves.GM.letter`, `OAI.NumberTheory.Transcendence.Curves.GM.line`, `OAI.NumberTheory.Transcendence.Curves.GM.matrix`, `OAI.NumberTheory.Transcendence.Curves.GM.pt`, `OAI.NumberTheory.Transcendence.Curves.GM.t`, `OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv`, `OAI.NumberTheory.Transcendence.Curves.GM.ω`, `OAI.NumberTheory.Transcendence.Curves.IsTraverse`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier`, `OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim`, `OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Link`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Packet` and 1362 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Curves_Algebra`, `Transcendence_Curves_Continuation_Dominance`, `Transcendence_Curves_Cover_Existence`, `Transcendence_Curves_Cover_Tame`, `Transcendence_Curves_GM_Basic`, `Transcendence_Curves_GM_Basis`, `Transcendence_Curves_GM_Matrix`, `Transcendence_Curves_Integrals_Affine`, `Transcendence_Curves_Integrals_Comparison`, `Transcendence_Curves_Integrals_Frame`, `Transcendence_Curves_Integrals_Line`, `Transcendence_Curves_Integrals_Pole`, `Transcendence_Curves_Integrals_PoleGauge`, `Transcendence_Curves_Integrals_Straight`, `Transcendence_Curves_Integrals_Systems`, `Transcendence_Curves_Integrals_Traverse`, `Transcendence_Curves_Integrals_WordDeriv`, `Transcendence_Curves_Localization_CarrierSpec`, `Transcendence_Curves_Localization_Defs`, `Transcendence_Curves_Localization_Trace`, `Transcendence_Curves_Localization_Weight`, `Transcendence_Curves_Patching`, `Transcendence_Curves_Paths_BasisSpec`, `Transcendence_Curves_Paths_Covering`, `Transcendence_Curves_Paths_FiniteLabels`, `Transcendence_Curves_Paths_GalExists`, `Transcendence_Curves_Paths_GalMatrix`, `Transcendence_Curves_Paths_GalRel`, `Transcendence_Curves_Paths_ProBetti`, `Transcendence_Curves_Paths_Riemann`, `Transcendence_Curves_Paths_SheetBounds`, `Transcendence_Curves_Paths_TopRealize`, `Transcendence_Curves_RCost_DetCost`, `Transcendence_Curves_RCost_Division`, `Transcendence_Curves_RCost_Height`, `Transcendence_Curves_RCost_LocalJet`, `Transcendence_Curves_RCost_SplitDiagonal`, `Transcendence_Deep_Et_EtO`, `Transcendence_Drive_Deploy`, `Transcendence_Drive_Engine`, `Transcendence_Drive_Fixed`, `Transcendence_Drive_Path`, `Transcendence_Drive_Primitive`, `Transcendence_Drive_RSys`, `Transcendence_Geo_QC_BaseChange`, `Transcendence_Geo_Topos_AssocCx`, `Transcendence_Groups_Hodge_Defs`, `Transcendence_Groups_Hodge_Tate`, `Transcendence_Groups_RSys_Defs`, `Transcendence_Groups_RSys_Reindex`, `Transcendence_Groups_RSys_Restrict`, `Transcendence_Groups_RSys_TateDefs`, `Transcendence_MatrixApprox_Height`, `Transcendence_MixedTate_Actor_Proof`, `Transcendence_MixedTate_Actor_Reflection`, `Transcendence_MixedTate_Hoffman_KZPath`, `Transcendence_MixedTate_Kalman`, `Transcendence_MixedTate_Kalman_Game`, `Transcendence_MixedTate_Kalman_Reach`, `Transcendence_MixedTate_LoopD_Engine`, `Transcendence_MixedTate_LoopD_World`, `Transcendence_MixedTate_TMatrix_Reindex`, `Transcendence_MixedTate_TMatrix_Sys`, `Transcendence_Mobile_Scales`, `Transcendence_Mobile_Spec`.
--
--   **Imports.** It imports the bundles `OAIQ841OZ003` and `OAIQ841OZ004` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ841OZ012`, `OAIQ841OZ013` and `OAIQ841OZ015`; the statements `OAI_NumberTheory_Transcendence_Curves_CoverReadyQual_assembled`, `OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled_s841`, `OAI_NumberTheory_Transcendence_Curves_RCost_DetCost_assembled`, `OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled_s841`, `OAI_NumberTheory_Transcendence_LoopD_DRigid_assemblyStep`, `OAI.NumberTheory.Transcendence.LoopD.DRigid.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_LoopD_WorldLaw_assembled`, `OAI_NumberTheory_Transcendence_MixedTate_Hoffman_ActorAssembly_assemblyStep`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_CloseDown_obstruction`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Down_unwear`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Lattice_bound`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Lattice_solves`, `OAI_NumberTheory_Transcendence_Mobile_Layout_M_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.M_quota_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Net_flat_expands`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Y_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Y_quota_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_bScale`, `OAI_NumberTheory_Transcendence_Mobile_Layout_bits_le_quota`, `OAI_NumberTheory_Transcendence_Mobile_Layout_card_tile`, `OAI_NumberTheory_Transcendence_Mobile_Layout_charge_floor`, `OAI.NumberTheory.Transcendence.Mobile.Layout.charge_floor_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_degree_lt_edge`, `OAI_NumberTheory_Transcendence_Mobile_Layout_demo_obstruction`, `OAI.NumberTheory.Transcendence.Mobile.Layout.demo_obstruction_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_down_terminal`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_5177_1_935`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_8209_1_2142`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_28`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_28_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_edge_le_deg`, `OAI_NumberTheory_Transcendence_Mobile_Layout_expands_rectified`, `OAI_NumberTheory_Transcendence_Mobile_Layout_gas_le`, `OAI.NumberTheory.Transcendence.Mobile.Layout.gas_le_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_kScale`, `OAI_NumberTheory_Transcendence_Mobile_Layout_one_le_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.one_le_quota_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_precision_room`, `OAI.NumberTheory.Transcendence.Mobile.Layout.precision_room_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_s_le_ell`, `OAI_NumberTheory_Transcendence_Mobile_Layout_sectors_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.sectors_quota_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_bits_inj`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_slabs` and `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_word_easy`; the proofs of `OAI_NumberTheory_Transcendence_Curves_CoverReadyQual_assembled`, `OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled_s841`, `OAI_NumberTheory_Transcendence_Curves_Cover_FrameSheets_assembled`, `OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled_s841`, `OAI_NumberTheory_Transcendence_Curves_Cover_HasTransferQual_assembled`, `OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled_s841`, `OAI_NumberTheory_Transcendence_Curves_Perfect_assembled`, `OAI.NumberTheory.Transcendence.Curves.Perfect.assembled_s841`, `OAI_NumberTheory_Transcendence_Curves_RCost_DetCost_assembled`, `OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled_s841`, `OAI_NumberTheory_Transcendence_Drive_Closure_assembled`, `OAI.NumberTheory.Transcendence.Drive.Closure.assembled_s841`, `OAI_NumberTheory_Transcendence_LoopD_DRigid_assemblyStep`, `OAI.NumberTheory.Transcendence.LoopD.DRigid.assemblyStep_s841`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, `OAI_NumberTheory_Transcendence_Mobile_Layout_CloseDown_obstruction`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Down_unwear`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Lattice_bound`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Lattice_solves`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Net_flat_expands`, `OAI_NumberTheory_Transcendence_Mobile_Layout_bScale`, `OAI_NumberTheory_Transcendence_Mobile_Layout_card_tile`, `OAI_NumberTheory_Transcendence_Mobile_Layout_edge_le_deg`, `OAI_NumberTheory_Transcendence_Mobile_Layout_expands_rectified`, `OAI_NumberTheory_Transcendence_Mobile_Layout_format_volume`, `OAI.NumberTheory.Transcendence.Mobile.Layout.format_volume_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_kScale`, `OAI_NumberTheory_Transcendence_Tensor_BlockObstruction_assembled`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Fast_slab`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_bits_inj`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_slabs` and `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_word_easy`.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.TrivSqZeroExt.Ideal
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
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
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
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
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
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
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
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Extension.Presentation.Core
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
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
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
import Mathlib.Topology.Homotopy.LocallyContractible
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
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Definitions.hex_cb.hex_d3.Def_OAIQ841OZ003
import Definitions.hex_e4.hex_e9.Def_OAIQ841OZ004

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular forms on affine curves, and their classes

* Calculus of regular differentials `omegaMap` etc for maps of curves
* Pullback of classes `HdR.map` and change of field `HdR.isBaseChange`
* Stability of `SmoothCurve` under étale extensions and base change
-/

section
noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A B C : Type*} [Field k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

instance instSmoothCurveAway [SmoothCurve k A] (a : A) : SmoothCurve k (Localization.Away a) :=
  SmoothCurve.of_etale k A _

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ}

/-! ## Quantitative geometry -/

/-! ## Localization packet -/

section
variable {M : Type*}

variable [NormedAddCommGroup M] [NormedSpace ℂ M] {x : U A}

/-- Analytic continuations with growth controlled in varying norms,
eligible for localization. -/
structure Test (R X : ℝ) (h : ℕ) (N : U A → Seminorm ℂ M)
    (q : ∀ y, πpath x y → M) : Prop where
  extn : Extends (core A (testRadius R X)) N h (Real.exp (X * h))
  analytic {y} (p : πpath x y) :
    AnalyticAt ℂ (fun z => q _ (p.trans (direct y (toU A z)))) (y : ℂ)
  growth {n : ℕ} {y} {p : πpath x y} : Short (testRadius R X) n p →
    N y (q y p) ≤ Real.exp (X * h + (n : ℝ) * h / (overhead R * X))

end

/-- Universal weight packet. All vector spaces to be tested can use
the same weights. -/
structure Packet (A : Finset ℂ) (R X : ℝ) (h : ℕ) where
  w : ∀ x y : U A, πpath x y →₀ ℂ
  short {x y p} : p ∈ (w x y).support → Short R ⌈overhead R * X ^ 2⌉₊ p
  diag {x : U A} : InCore R x → w x x = Finsupp.single (.refl x) 1
  mass (x y : U A) : ∑ p ∈ (w x y).support, ‖w x y p‖ ≤ Real.exp (overhead R * h)
  direct_lower {x y : U A} : InCore R x → InCore R y → dist x y ≤ 1 / overhead R →
    Real.exp (-overhead R * h) ≤ ‖w x y (direct x y)‖
  off_direct {x y : U A} : InCore R x → InCore R y → dist x y ≤ 1 / overhead R →
    ∀ s : Finset (πpath x y), direct x y ∉ s →
    ∑ p ∈ s, ‖w x y p‖ ≤ Real.exp (-(h : ℝ)) * ‖w x y (direct x y)‖
  localize {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    {x : U A} {N : U A → Seminorm ℂ M} {q : ∀ y, πpath x y → M} :
    InCore R x → Test R X h N q → ∃ P : ℂ → M, Poly ⌈overhead R * h⌉₊ P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y →
        N y (P y - ∑ p ∈ (w x y).support, w x y p • q y p) ≤ Real.exp (-X * h)

/-- Quantitative localization theorem. -/
class KernelClaim : Prop where
  packet {A : Finset ℂ} {R X : ℝ} {h : ℕ} :
    Geometry A R → 1 ≤ X → 4 ≤ h → Nonempty (Packet A R X h)

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Dominance
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Packet
open Real (exp)
open scoped Pointwise

variable {A : Finset ℂ} {R X : ℝ} {h : ℕ} (P : Packet A R X h)
  {x y : U A}

/-- `z` matches the packet's weighted sum for the path labels `F`. Typically `z` will be
the value of the output of `P.localize` in suitable coordinates. The discrepancy bound
has slack to allow coordinate changes after localizing. -/
structure Matches {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : πpath x y → E) (z : E) : Prop where
  bound : ∀ p ∈ (P.w x y).support, ‖F p‖ ≤ exp (h / 100)
  error : ‖z - ∑ p ∈ (P.w x y).support, P.w x y p • F p‖ ≤ exp (-X * h / 2)

end OAI.NumberTheory.Transcendence.Curves.Kernel.Packet
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Covering
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Covering maps and monodromy

A few API additions to Mathlib's monodromy:

* Continuous lifts on a locally path connected domain are
  characterized by compatibility with monodromy.
* Coverings over such spaces embed fully faithfully into path actions.
  Also classification at a single fiber in the connected case.
* Lifting profinite paths to finite covers.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Set Function Topology

namespace PathAction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X}
  {F : X → Type*} {G : X → Type*} {H : X → Type*} (T : PathAction F) (S : PathAction G)

section
variable [PathConnectedSpace X]

/-- An equivariant map at a single base point extends uniquely. -/
theorem map_of_loops (k : F x → G x)
    (hk : ∀ (p : πpath x x) a, S.act p (k a) = k (T.act p a)) :
    ∃! f, Map T S f ∧ f x = k := by
  let p (y : X) := ProPath.route (PathConnectedSpace.joined x y)
  let f y a := S.act (p y) (k (T.act (p y).symm a))
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro y z q a
    apply (S.act (p z).symm).injective
    unfold f
    rw [← act_trans, ← act_trans, hk]
    simp
  · simp [f, p]
  · rintro g ⟨hg,h⟩
    funext y a
    unfold f
    rw [← h, hg]
    simp

def isoOfLoops (e : F x ≃ G x)
    (he : ∀ (p : πpath x x) a, S.act p (e a) = e (T.act p a)) :
    {i : Iso T S // i.e x = e} :=
  let f := (map_of_loops T S e he).exists.choose
  have hf : Map T S f ∧ f x = e := (map_of_loops T S e he).exists.choose_spec
  have hb y : Bijective (f y) := by
    let p := ProPath.route (PathConnectedSpace.joined x y)
    have : f y = S.act p ∘ e ∘ T.act p.symm := by
      funext a; rw [Function.comp_apply, Function.comp_apply, ← hf.2, hf.1]; simp
    rw [this]
    exact (S.act p).bijective.comp (e.bijective.comp (T.act p.symm).bijective)
  ⟨⟨fun y => Equiv.ofBijective _ (hb y), fun p a => hf.1 p a⟩, Equiv.ext (congrFun hf.2)⟩

end

end PathAction

namespace Covering

variable {E D X Y : Type*}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {p : E → X} (hp : IsCoveringMap p) {x y : X}

section
variable {q : D → Y} (hq : IsCoveringMap q)

theorem monodromy_natural (f : C(X,Y)) {g : E → D} (hc : Continuous g)
    (h : ∀ a, q (g a) = f (p a))
    (γ : πpath x y) (a : Pfiber p x) :
    hq.monodromy (γ.map f) (fiberMap h x a) =
      fiberMap h y (hp.monodromy γ a) := by
  let Γ := hp.liftPathQuotient γ a
  apply hq.monodromy_eq_of_map_eq (Γ.map ⟨g,hc⟩)
  erw [← Path.Homotopic.Quotient.map_comp, πpath.map_congr Γ
    (f := (ContinuousMap.mk q hq.continuous).comp ⟨g,hc⟩)
    (g := f.comp ⟨p,hp.continuous⟩) h, Path.Homotopic.Quotient.map_comp,
    hp.map_liftPathQuotient γ a]
  erw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast]
  rfl

end

section
variable {q : D → X} (hq : IsCoveringMap q)

theorem map_fiberOver {g : E → D} (hc : Continuous g)
    (h : ∀ a, q (g a) = p a) :
    (action hp).Map (action hq) (fiberOver h) := by
  intro x y γ a
  have := monodromy_natural hp hq (.id X) hc h γ a
  rw [πpath.map_id] at this
  exact this

def isoFiberOver (g : E ≃ₜ D) (h : ∀ a, q (g a) = p a) :
    (action hp).Iso (action hq) where
  e x := g.toEquiv.subtypeEquiv (fun a => by simp [h])
  commutes γ a := map_fiberOver hp hq g.continuous h γ a

end

end Covering

/-! ## Profinite lifting through finite covers -/

universe u

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Tame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tame functions on coverings

By `TameFn` here we mean holomorphic with moderate growth at the
punctures. We test growth along meromorphic approaches, requiring
moderate growth along arbitrary pointwise lifts (the convenient
form for taking traces). We show they give exactly elements of
finite covers over ℂ.
-/

section
noncomputable section

open Polynomial Filter Topology Bornology Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Transcendence.MumfordTate.M.RH

namespace OAI.NumberTheory.Transcendence.Curves

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable {k : Type} [Field k]

namespace Cover
variable {L : Line k} (A : Cover L) (ι : k →+* ℂ)

lemma tame_eval (a : A) : TameFn (A.z (ι := ι)) (fun p => p a) := by
  refine ⟨fun hs h => A.analyticAt_eval hs h a, fun {s x} h => ?_⟩
  obtain ⟨t,ht⟩ := Sol.norm_le_restrict ι (Algebra.IsIntegral.isIntegral (R := L.R) a)
  have hb : Moderate (fun z => (∑ r ∈ t, ‖A.res (s z) r‖) + 1) x :=
    Moderate.add (Moderate.sum fun r _ => (Moderate.of_meromorphicAt
      (L.meromorphicAt_eval (s := fun z => A.res (s z)) h r)).norm) (.const _)
  exact hb.of_isBigO (.of_bound 1 (.of_forall fun z => by
    rw [one_mul]
    exact (ht (s z)).trans (le_abs_self _)))

end Cover

namespace Line
variable (L : Line ℂ)

lemma tame_baseEval (r : L.R) : TameFn Subtype.val (fun z => L.baseEval z r) :=
  ((Cover.unit L).tame_eval (RingHom.id ℂ) r).comp (p := L.baseEval)
    (L.solEquiv _).symm.continuous (L.baseEval_t)

end Line

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Existence
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Full faithfulness and complex existence

We show the functor to finite covering spaces is fully faithful over
algebraically closed fields. And (using the separation lemma) we
show essential surjectivity when working over ℂ; descent will follow.
-/

section
noncomputable section

open Filter Topology Module

namespace OAI.NumberTheory.Transcendence.Curves

namespace Realization

variable (L : Line ℂ) {X : Type} [TopologicalSpace X]

-- Package parameter so fields depend definitionally on proof hp.
structure Model where
  proj : X → L.Base
  fin : FinCovering proj
  sep : Kernel.SeparatorClaim.{0}

namespace Model
variable {L} (m : Model L (X := X))

def A : Type := ↥(tameAlgebra (Subtype.val ∘ m.proj))

instance instCommRingA : CommRing m.A := by unfold A; infer_instance

def ev (x : X) : m.A →+* ℂ where
  toFun a := a.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma ext {a b : m.A} (h : ∀ x, m.ev x a = m.ev x b) : a = b :=
  Subtype.ext (funext h)

instance instAlgebraRComplexA : Algebra L.R m.A := RingHom.toAlgebra {
  toFun r := ⟨_, (L.tame_baseEval r).comp m.fin.covering.continuous (fun _ => rfl)⟩
  map_one' := m.ext fun x => map_one (L.baseEval (m.proj x))
  map_zero' := m.ext fun x => map_zero (L.baseEval (m.proj x))
  map_add' a b := m.ext fun x => map_add (L.baseEval (m.proj x)) a b
  map_mul' a b := m.ext fun x => map_mul (L.baseEval (m.proj x)) a b }

lemma ev_algebraMap (x : X) (r : L.R) :
    m.ev x (algebraMap L.R m.A r) = L.baseEval (m.proj x) r := rfl

instance instFintypePfiberElemComplexBaseProj (y : L.Base) : Fintype (Pfiber m.proj y) :=
  letI := m.fin.finite y
  Fintype.ofFinite _

def pt (y : L.Base) (x : Pfiber m.proj y) :
    Sol (L.baseEval y).toRingHom m.A where
  toRingHom := m.ev x.val
  commutes' r := (m.ev_algebraMap _ _).trans
    (congrArg (fun z => L.baseEval z r) x.property)

end Model

end Realization
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_BasisSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path basis existence specification for smooth affine curves

Also coordinates on additive characters.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

/-- A more precise specification in the case of finite covers of punctured lines.
For nonempty connected spaces the degree is positive. -/
class FreeCover : Prop where
  basis_card {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)
      [ConnectedSpace (A.Pt ι)] :
    ∃ β : Type, Finite β ∧ Nonempty (PathBasis (A.Pt ι) β) ∧
      0 < A.deg ∧ Nat.card β + A.deg = 1 + A.deg * (L.poles ι).card

/-- The conjugacy class of a small positive circle. -/
def PositiveAround {s : Set ℂ} (a : ℂ) {x : s} (γ : πpath x x) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (u : ℂ) (y : s) (p : πpath x y) (q : Path y y),
    u ≠ 0 ∧ ‖u‖ < ε ∧
    (∀ t, (q t : ℂ) = a + u * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) ∧
    γ = (p.trans (.mk q)).trans p.symm

/-- Path basis for punctured lines with standard local monodromy. -/
class FreeLine : Prop where
  positive {α : Type} [Finite α] (s : Set ℂ) (p : α ↪ ℂ)
    (hs : s = (Set.range p)ᶜ) :
    ∃ b : PathBasis s α, ∀ (x : s) (i : α), PositiveAround (p i) (b.gen x i)

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Comparison
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated path comparison

The comparison is by actual iterated integrals of regular forms, reverse timeline
convention, from Magnus coordinates (Word) given by a free path basis. Intrinsic
identification of source with truncated path module: see `Paths.Quotient`.

Whenever the forms give a de Rham basis, this comparison is bijective. In fact it
is triangular with leading blocks the tensor powers of first comparison.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Analytic Matrix Module Series

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {α β : Type*} {x y : Sol ι A}

namespace PathBasis

attribute [local instance] analyticCurve

section

open Path.Homotopic.Quotient

variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  (b : PathBasis D α) (e : C ≃ₜ D)

def viaHomeo (x y : C) : πpath x y ≃ πpath (e x) (e y) where
  toFun γ := γ.map (e : C(C, D))
  invFun γ := (γ.map (e.symm : C(D, C))).cast (by simp) (by simp)
  left_inv γ := cast_map_map_symm e.symm γ
  right_inv := by
    rintro ⟨γ⟩
    exact congrArg (fun p => Path.Homotopic.Quotient.mk p) (Path.ext <| funext fun t =>
      e.apply_symm_apply (γ t))

/-- Use a path basis through a homeomorphism. -/
def comapHomeo : PathBasis C α where
  equiv := (viaHomeo e _ _).trans b.equiv
  equiv_trans p q := by
    change b.equiv ((p.trans q).map e) = b.equiv (q.map e) * b.equiv (p.map e)
    simp

end

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Pole
attribute [-instance] _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.holGerm_rep _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.rep_self _root_.OAI.NumberTheory.Transcendence.Analytic.holGerm_const _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Punctured line matrices

We compute the integrals of dlog and deduce existence of path matrices in
the Tate triangular shape.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic Topology Filter unitInterval

variable {C : Type*} [TopologicalSpace C] [Plots C] {x y : C}

@[simp] theorem iteratedIntegral_cast (γ : πpath x y)
    {x' y' : C} (hx : x' = x) (hy : y' = y) (l) :
    iteratedIntegral (γ.cast hx hy) l = iteratedIntegral γ l := by
  subst_vars
  simp

namespace OneForm

/-- Logarithmic differential. -/
def dlog (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0) : OneForm C :=
  mul _ (fun z => (hf z).inv (hne z)) (d f hf)

end OneForm

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Line
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison for punctured lines

We bridge dlog holonomy on the punctured plane with algebraic path comparisons
on the corresponding affine curve. The dlog forms around the punctures give a
basis of de Rham cohomology.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic KaehlerDifferential Polynomial

variable {α k : Type} [Field k] (p : α ↪ k)

/-- Map punctures through an embedding. -/
def poleMap {K : Type} [Field K] (ι : k →+* K) : α ↪ K :=
  p.trans ⟨ι, ι.injective⟩

@[simp] theorem poleMap_apply {K : Type} [Field K] (ι : k →+* K) (i) :
    poleMap p ι i = ι (p i) := rfl

variable [Finite α]

/-- Algebraic line punctured at specified rational points. -/
def poleLine : Line k := .punctured (Set.finite_range p).toFinset

theorem poleLine_eval {M : Type*} [CommRing M] (ι : k →+* M) (z : M) :
    IsUnit ((poleLine p).d.eval₂ ι z) ↔ ∀ i, IsUnit (z - ι (p i)) := by
  simp [poleLine, Line.punctured, eval₂_finsetProd]

/-- Point of the punctured line. -/
def polePt {M : Type*} [CommRing M] (ι : k →+* M) (z : M)
    (hz : ∀ i, IsUnit (z - ι (p i))) : Sol ι (poleLine p).R :=
  (poleLine p).eval ι z ((poleLine_eval ..).mpr hz)

@[simp] theorem polePt_t {M : Type*} [CommRing M] (ι : k →+* M) (z : M) (hz) :
    polePt p ι z hz (poleLine p).t = z :=
  Line.eval_t ..

theorem isUnit_t_sub {M : Type*} [CommRing M] {ι : k →+* M}
    (x : Sol ι (poleLine p).R) (i : α) : IsUnit (x (poleLine p).t - ι (p i)) :=
  (poleLine_eval ..).mp (Line.eval_isUnit _ x) i

/-- The unit vanishing at the puncture in the ambient affine line. -/
def poleUnit (i : α) : (poleLine p).Rˣ :=
  (isUnit_t_sub p (ι := algebraMap k (poleLine p).R)
    ⟨RingHom.id _, fun _ => rfl⟩ i).unit

/-- The dlog letters. -/
def poleDlog (i : α) : Ω[(poleLine p).R⁄k] :=
  (poleUnit p i)⁻¹.val • D k _ (poleLine p).t

variable (ι : k →+* ℂ)

/-- Homeomorphism on points. -/
def poleEquiv : Sol ι (poleLine p).R ≃ₜ poleDomain (poleMap p ι) where
  toFun x := ⟨x (poleLine p).t, (mem_poleDomain ..).mpr fun i =>
    sub_ne_zero.mp (isUnit_t_sub p x i).ne_zero⟩
  invFun z := polePt p ι z (fun i => (sub_ne_zero.mpr (ne_pole _ z i)).isUnit)
  left_inv _ := Line.sol_ext _ (polePt_t ..)
  right_inv _ := Subtype.ext (polePt_t ..)
  continuous_toFun := (Sol.continuous_apply _).subtype_mk _
  continuous_invFun := by
    have : Topology.IsOpenEmbedding (fun x : Sol ι (poleLine p).R => x (poleLine p).t) :=
      (Sol.polynomialHomeo ι).isOpenEmbedding.comp
        (Sol.isOpenEmbedding_restrict_away _ (poleLine p).d)
    rw [this.isInducing.continuous_iff]
    exact (continuous_subtype_val : Continuous (Subtype.val : poleDomain (poleMap p ι) → ℂ)).congr
      (fun z => (polePt_t p ι z.val _).symm)

theorem poleEquiv_apply (x) :
    (poleEquiv p ι x : ℂ) = x (poleLine p).t := rfl

@[simp] theorem poleEquiv_symm_t (z) :
    (poleEquiv p ι).symm z (poleLine p).t = z :=
  congrArg Subtype.val ((poleEquiv p ι).apply_symm_apply _)

theorem hol_poleEquiv (x) : HolAt (poleEquiv p ι) x :=
  (Sol.regAt_apply _ _).subtype_mk _

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_GM_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gm as a punctured line

Puncture at zero, with singleton index type. We consistently work with
the coordinate algebra of that punctured line; we also provide an
isomorphism with Laurent polynomials.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Polynomial

variable (k : Type) [Field k]

abbrev line := poleLine (puncture k)

abbrev R := (line k).R

abbrev t : R k := (line k).t

@[simp] theorem d_eq : (line k).d = X := by
  have h : (Set.finite_range (puncture k)).toFinset = {0} := by ext; simp [eq_comm]
  simp only [line, poleLine, h, Line.punctured, Finset.prod_singleton, map_zero, sub_zero]

theorem isUnit_t : IsUnit (t k) := by
  have h := (line k).d_unit
  rwa [d_eq] at h

abbrev ω : KaehlerDifferential k (R k) := poleDlog (puncture k) ()

local instance instIsLocalizationPolynomialPowersXR_r5d1e9a_1 : IsLocalization (Submonoid.powers (X : k[X])) (R k) := by
  rw [← d_eq]
  infer_instance
local instance instIsScalarTowerPolynomialLaurentPolynomial_solutions_r5d1e9a_1 : IsScalarTower k k[X] (LaurentPolynomial k) :=
  .of_algebraMap_eq fun x => by
    rw [Polynomial.algebraMap_eq, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
variable {k}

section
local instance instIsLocalizationPolynomialPowersXR_r5d1e9a_2 : IsLocalization (Submonoid.powers (X : k[X])) (R k) := by
  rw [← d_eq]
  infer_instance
local instance instIsScalarTowerPolynomialLaurentPolynomial_solutions_r5d1e9a_2 : IsScalarTower k k[X] (LaurentPolynomial k) :=
  .of_algebraMap_eq fun x => by
    rw [Polynomial.algebraMap_eq, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
variable {M : Type*} [CommRing M] (ι : k →+* M)

def pt (z : M) (hz : IsUnit z) : Sol ι (R k) :=
  polePt (puncture k) ι z (by simpa using hz)

@[simp] theorem pt_t (z : M) (hz) : pt ι z hz (t k) = z := polePt_t ..

theorem ext {x y : Sol ι (R k)} (h : x (t k) = y (t k)) : x = y :=
  (line k).sol_ext h

end

@[simp] theorem val_ne_zero {ι : k →+* ℂ} (x : Sol ι (R k)) : x (t k) ≠ 0 :=
  ((isUnit_t k).map x).ne_zero

def base (k : Type) [Field k] : Sol (RingHom.id k) (R k) :=
  pt (RingHom.id k) 1 isUnit_one

@[simp] theorem base_t : (base k) (t k) = 1 := pt_t ..

variable {ι : k →+* ℂ} {x y : Sol ι (R k)}

open Complex

/-- A path with chosen logarithm. -/
def expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) : Path x y where
  toFun s := pt ι (exp (ℓ * (s : ℝ)) * x (t k)) (by simp)
  continuous_toFun := by
    rw [(poleEquiv (puncture k) ι).isInducing.continuous_iff, continuous_induced_rng]
    simp only [Function.comp_def, poleEquiv_apply, pt_t]
    fun_prop
  source' := ext ι (by simp)
  target' := ext ι (by simp [h])

@[simp] theorem expPath_val (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) (s) :
    expPath ℓ h s (t k) = exp (ℓ * (s : ℝ)) * x (t k) :=
  pt_t _ _ (by simp)

end OAI.NumberTheory.Transcendence.Curves.GM
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Groups.twist_symm_twist _root_.OAI.NumberTheory.Transcendence.Groups.twist_twist_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open Function (Injective Surjective)

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m)

/-! ## Morphisms, subobjects, subquotients -/

/-! ## Tensor operations -/

/-- Tensor product. -/
@[simps]
def tens : RSys K I (n × m) where
  P := glTens (X.P, Y.P)
  T i := glTens (X.T i, Y.T i)

/-- Dual. -/
@[simps]
def dual : RSys K I n where
  P := glDual X.P
  T i := glDual (X.T i)

/-! ## Other operations -/

/-- Reindex coordinates. -/
@[simps]
def reindex (e : n ≃ m) : RSys K I m where
  P := glReindex e X.P
  T i := glReindex e (X.T i)

/-- Change frames. `b`, `d` take old coordinates to new; `b` on the Betti side, `d` on
the de Rham side. This gives an isomorphic system if they are rational over ℚ and K
respectively. -/
@[simps]
def changeFrames (b d : GL n ℂ) : RSys K I n where
  P := d * X.P * b⁻¹
  T i := b * X.T i * b⁻¹

/-- Change base field and indices. Typically used with K ≤ L. -/
@[simps]
def restrict (L : IntermediateField ℚ ℂ) {J : Type*} (r : J → I) : RSys L J n where
  P := X.P
  T j := X.T (r j)

/-! ## Predicates on systems -/

/-! ## Groups, torsors -/

/-- The comparison jump at σ (especially, for σ fixing K). -/
def jump (σ : GalC) : GL n ℂ :=
  X.P⁻¹ * twist σ X.P

/-- Common-indexed family of generators (for the rational Zariski closure). -/
def gen : Gen K I → GL n ℂ :=
  Sum.elim X.T (fun σ => X.jump σ.val)

@[simp]
lemma gen_inl (i : I) : X.gen (.inl i) = X.T i := rfl

@[simp]
lemma gen_inr (σ : {σ : GalC // Fixes σ K}) : X.gen (.inr σ) = X.jump σ.val := rfl

end RSys

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_Hodge_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mixed Hodge structures; compatibility with comparison systems

We work with rational mixed Hodge structures in coordinates. The rational vector space is
`n → ℚ` and its complexification is `n → ℂ` (column vectors). We specify the weight
filtration by complex subspaces defined over ℚ (equivalently, base-changed from ℚ; general
linear descent). For the abstract definition of opposition and Deligne pieces, see
`Groups.Hodge.OpposedDefs`.

We define the torus action via the Deligne splitting. Our sign convention is
`z₁^p z₂^q` on bidegree `(p,q)`; in particular `z₁⁻¹ z₂⁻¹` for Tate(1).
Using the negatives instead just precomposes the torus parameterization by inversion and
does not change the image. The Mumford–Tate group here is given by the smallest rational
algebraic subgroup containing this action. Its tensor characterization is separate.

`RSys.HasMHS` expresses compatibility: the operators in designated slots are the Hodge
torus, and the Hodge filtration in de Rham coordinates is defined over the coefficient
field. In particular, on the Betti side, this says that the data of a rational mixed Hodge
structure can be read off from the operators; in the API one need not keep the mixed Hodge
structure as separate data. Other conditions (e.g. that the weight filtration gives
subobjects) can be imposed separately.

This file gives definitions; see later files for theory (Deligne splitting, tensor
compatibility, strictness, etc.).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-! ## The Hodge torus and Mumford–Tate group -/

/-! ## Systems and mixed Hodge structures -/

/-- Abbreviation for systems over qbar with operators indexed by the Hodge torus. We
don't include `IsMHS` in the type. -/
abbrev HSys (n : Type) [DecidableEq n] [Fintype n] :=
  RSys qbar HT n

end OAI.NumberTheory.Transcendence.Groups
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_TateDefs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twists by lines

For a comparison system `X` and any system `t` on a line (index type `Unit`):

* `X.lineTwist t`: tensor product, indexed just like `X`.
* `t.linePow a`: integer tensor power.
* `X.tateTwist t a` = `X.lineTwist (t.linePow a)`; to use with Tate line.

Includes compatibility with morphisms, subobjects, subquotients and tensor operations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m) (t t' : RSys K I Unit)

/-- Tensor with a line (with unchanged indexing). -/
@[simps]
def lineTwist : RSys K I n where
  P := gl1 t.P • X.P
  T i := gl1 (t.T i) • X.T i

/-- Tensor power of a line. -/
@[simps]
def linePow (a : ℤ) : RSys K I Unit where
  P := t.P ^ a
  T i := t.T i ^ a

@[simp] lemma lineTwist_unit : X.lineTwist (unit K I) = X := by
  simp [RSys.ext_iff, funext_iff]

@[simp] lemma linePow_zero : t.linePow 0 = unit K I := by simp [RSys.ext_iff, funext_iff]

@[simp] lemma linePow_one : t.linePow 1 = t := by simp [RSys.ext_iff, funext_iff]

/-! ## Morphisms, subquotients -/

end RSys

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_Hodge_Tate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.apply_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The Tate line in Hodge comparison systems. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

/-- Tate system ℚ(1). -/
def hTate : HSys Unit where
  P := gl1.symm tatePeriodUnit
  T t := gl1.symm (t.1 * t.2)⁻¹

@[simp]
lemma gl1_hTate_P : gl1 hTate.P = tatePeriodUnit := gl1.apply_symm_apply _

@[simp]
lemma gl1_hTate_T (t : HT) : gl1 (hTate.T t) = (t.1 * t.2)⁻¹ := gl1.apply_symm_apply _

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_TMatrix_Sys
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.apply_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison system of a Tate triangular matrix

`TMatrix.toSys`, `kummer`. Direct sum and Tate twist. Criterion for morphisms:
rational and homogeneous in de Rham; the de Rham matrix is then automatically
rational and equals the associated graded matrix of the (automatically filtered)
Betti matrix.
-/

section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- The Tate torus action, transported from de Rham to Betti. -/
def TMatrix.toSys (p : TMatrix n) : HSys n where
  P := p.P
  T t := p.P⁻¹ * gradeUnit p.deg ((t.1 * t.2)⁻¹) * p.P

namespace TMatrix

variable (p : TMatrix n) (q : TMatrix m)

@[simp]
lemma toSys_P : p.toSys.P = p.P := rfl

/-- Tate line ℚ(k). -/
def tate (k : ℤ) : TMatrix Unit where
  deg _ := k
  P := hTate.P ^ k
  triangular := by
    rintro ⟨⟩ ⟨⟩ _
    rw [ite_eq_left rfl, ← gl1_val, map_zpow, gl1_hTate_P]
    simp

@[simp]
lemma tate_deg (k : ℤ) (i : Unit) : (tate k).deg i = k := rfl

@[simp]
lemma tate_P_apply (k : ℤ) : (tate k).P () () = tatePeriod ^ k :=
  ((tate k).triangular _ _ le_rfl).trans (ite_eq_left rfl)

/-! ## Morphisms -/

end TMatrix

end OAI.NumberTheory.Transcendence.MixedTate
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_TMatrix_Reindex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Groups.glReindex_apply_symm _root_.OAI.NumberTheory.Transcendence.Groups.glReindex_refl _root_.OAI.NumberTheory.Transcendence.Groups.glReindex_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Reindexing a Tate triangular matrix. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.TMatrix

open Matrix Groups

variable {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    [DecidableEq k] [Fintype k]

variable (p : TMatrix n) (e : n ≃ m)

def reindex : TMatrix m where
  deg i := p.deg (e.symm i)
  P := glReindex e p.P
  triangular i j h := by simpa using p.triangular _ _ h

@[simp] theorem reindex_deg (i) : (p.reindex e).deg i = p.deg (e.symm i) := rfl

@[simp] theorem reindex_refl : p.reindex (.refl _) = p := rfl

end OAI.NumberTheory.Transcendence.MixedTate.TMatrix
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_GM_Matrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The Kummer matrix is a path matrix

In length one on Gm with dlog and a path giving the desired logarithm.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Complex Matrix MixedTate

def letter : Word Unit 1 := ⟨[()], le_rfl⟩
def empty : Word Unit 1 := ⟨[], Nat.zero_le _⟩

@[simp] theorem val_letter : letter.val = [()] := rfl
@[simp] theorem val_empty : empty.val = [] := rfl

@[elab_as_elim] theorem casesWord {motive : Word Unit 1 → Prop}
    (h : motive letter) (g : motive empty) (w : Word Unit 1) : motive w := by
  rcases w with ⟨_ | ⟨⟨⟩, _ | _⟩, hw⟩
  · exact g
  · exact h
  · simp at hw

def wordEquiv : Fin 2 ≃ Word Unit 1 where
  toFun := ![letter, empty]
  invFun w := if w = letter then 0 else 1
  left_inv i := by fin_cases i <;> simp [show empty ≠ letter by decide]
  right_inv w := by cases w using casesWord <;> simp [show empty ≠ letter by decide]

@[simp] theorem wordEquiv_zero : wordEquiv 0 = letter := rfl
@[simp] theorem wordEquiv_one : wordEquiv 1 = empty := rfl
@[simp] theorem wordEquiv_symm_letter : wordEquiv.symm letter = 0 := wordEquiv.symm_apply_apply 0
@[simp] theorem wordEquiv_symm_empty : wordEquiv.symm empty = 1 := wordEquiv.symm_apply_apply 1

variable (ℓ : ℂ)

def matrix : TMatrix (Word Unit 1) :=
  (TMatrix.step 0 ℓ).reindex wordEquiv

end OAI.NumberTheory.Transcendence.Curves.GM
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_GM_Basis
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path basis on Gm with prescribed comparison

We normalize the loop generator to have period 2πi, and the chosen
path to correspond to a given logarithm. This needs distinct endpoints
(unless the log is zero) since PathBasis fixes the reference path between
a point and itself.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace GM

open Matrix Complex

variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}

abbrev forms (k : Type) [Field k] := poleDlog (puncture k)

/-- Alignment of the comparison matrix. -/
def Aligned (b : PathBasis (Sol ι (R k)) Unit) (x y : Sol ι (R k)) (ℓ : ℂ) : Prop :=
  b.compGL (forms k) 1 x y = (matrix ℓ).P

end GM
end OAI.NumberTheory.Transcendence.Curves
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_WordDeriv
attribute [-instance] _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instIsAnalyticCurveElemComplexPoleDomainOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Differential equations for word series
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Series Analytic

section

variable {C α : Type*} [TopologicalSpace C] [Plots C] [IsAnalyticCurve C]
  {b : Bound} {s : Set ℂ}

-- A horizontal section on s gives a formula for holonomy along paths in s.

variable {p : ℂ → C} (hp : ∀ z ∈ s, HolAt p z)

theorem horizontal_transport (hs : IsOpen s)
    (ω : α → OneForm C) (F : ℂ → Series ℂ α b)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F (letters (fun i => (ω i).eval p z) * F z) z)
    {x y : s} (γ : πpath x y) :
    F y = holonomy b ω (γ.map (plotMap hp)) * F x := by
  have : IsAnalyticCurve s := .of_isOpen hs
  have hplot : ∀ z, HolAt (plotMap hp) z :=
    fun z => (hp _ z.prop).comp regAt_subtype_val
  rw [holonomy_map _ _ _ _ hplot]
  refine holonomy_unique (x := x) _ (fun z _ => F z) ?_ ?_ γ
  · exact fun {z} _ => (he _ z.prop).trans (he _ x.prop).symm
  intro z _ a l hl
  refine ⟨fun w => F w (a::l), ⟨_, Filter.univ_mem, fun _ _ _ => rfl⟩, ?_⟩
  rintro q t rfl hq
  let f (t : ℂ) : ℂ := q t
  have hf : AnalyticAt ℂ f t := (regAt_subtype_val.comp hq).analyticAt
  dsimp only
  rw [OneForm.pull_eval _ _ _ hq]
  change HasDerivAt _ ((ω a).eval (p ∘ f) _ * F (f t) l) _
  have h' := h _ (q t).prop (a::l)
  rw [letters_mul _ _ _ _ hl] at h'

  rw [OneForm.comp _ (hp _ (q t).prop) hf, mul_right_comm]
  exact h'.comp t hf.differentiableAt.hasDerivAt

end

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_PoleGauge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tangential holonomy on a punctured line, I: gauge solution at a finite endpoint

Alphabet: the finite poles `p i`; forms `dlog(z-p i)`. For `x` an arbitrary
center, take the star domain obtained by cutting the plane from every finite
pole (other than `x`) out along the ray away from `x`. On it take the holomorphic
gauge `G`, normalized to `1` at `x`, reducing the KZ system to `R dlog(z-x)`
with `R = X i` if `x = p i` and zero if `x` is ordinary. The resulting frame
`F(z, w) = G(z) * exp(w • R)` will describe transport from the endpoint
`(x, d)`, for `w` a logarithm of `(z-x)/d`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Tangent

open Set Series Topology Filter

variable {α : Type} (p : α ↪ ℂ)

variable (x : ℂ)

/-- Matrix-free connection coefficient at an ordinary point. -/
def coeff (z : ℂ) : Words ℂ α :=
  letters (fun i => (z - p i)⁻¹)

@[simp] theorem aug_coeff (z) : aug (coeff p z) = 0 := by simp [coeff]

theorem analytic_coeff {z} (hz : z ∈ poleDomain p) (l) :
    AnalyticAt ℂ (fun t => coeff p t l) z := by
  rcases l with _|⟨i, _|_⟩ <;> simp [coeff]
  · exact analyticAt_const
  · exact (analyticAt_id.sub analyticAt_const).inv
      (sub_ne_zero.mpr (fun h => hz ⟨i, h.symm⟩))
  · exact analyticAt_const

/-- Coefficient against `dlog(z-x)`. -/
def scaled (z : ℂ) : Words ℂ α :=
  letters (fun i => if x = p i then 1 else (z-x)/(z-p i))

abbrev residue : Words ℂ α := scaled p x x

@[simp] theorem aug_scaled (z) : aug (scaled p x z) = 0 := by simp [scaled]
@[simp] theorem aug_residue : aug (residue p x) = 0 := aug_scaled ..

theorem residue_singleton (i) :
    residue p x [i] = if x = p i then 1 else 0 := by simp [residue, scaled]

theorem residue_eq_zero (hx : x ∈ poleDomain p) : residue p x = 0 := by
  have h (i) : x ≠ p i := fun e => hx ⟨i, e.symm⟩
  simp [residue, scaled, h]

theorem residue_eq_X (i : α) (hx : x = p i) : residue p x = X i := by
  classical
  subst x
  rw [residue, scaled, ← letters_pi_single]
  congr 1
  funext j
  simp [Pi.single_apply, eq_comm]

theorem scaled_eq_smul {z : ℂ} (hne : z ≠ x) :
    scaled p x z = (z - x) • coeff p z := by
  rw [scaled, coeff, ← letters_smul]
  congr 1
  funext i
  split
  · next hi => rw [← hi, mul_inv_cancel₀ (sub_ne_zero.mpr hne)]
  · rw [div_eq_mul_inv]

theorem analytic_scaled (l) :
    AnalyticOnNhd ℂ (fun z => scaled p x z l) (slit p x) := by
  intro z hz
  rcases l with _|⟨i, _|_⟩ <;> simp [scaled]
  · exact analyticAt_const
  · by_cases hi : x = p i
    · simp_rw [ite_eq_left hi]; exact analyticAt_const
    · simp_rw [ite_eq_right hi]
      exact (analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.sub analyticAt_const) (sub_ne_zero_of_slit p x hz i hi)
  · exact analyticAt_const

variable [Finite α]

theorem exists_gauge :
    ∃ G, IsLogGauge (slit p x) x (scaled p x) G := by
  have : ContractibleSpace (slit p x) :=
    (starConvex_slit p x).contractibleSpace ⟨_, mem_slit p x⟩
  exact exists_log_gauge (isOpen_slit p x) (mem_slit p x)
    (fun _ _ => aug_scaled ..) (analytic_scaled p x)

def gauge : ℂ → Words ℂ α := (exists_gauge p x).choose

theorem gauge_spec : IsLogGauge (slit p x) x (scaled p x) (gauge p x) :=
  (exists_gauge p x).choose_spec

theorem analytic_gauge (l) : AnalyticOnNhd ℂ (fun z => gauge p x z l) (slit p x) :=
  (gauge_spec p x).analytic l

@[simp] theorem gauge_center : gauge p x x = 1 := (gauge_spec p x).center

theorem aug_gauge {z} (hz : z ∈ slit p x) : aug (gauge p x z) = 1 :=
  (gauge_spec p x).aug (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => aug_scaled ..) z hz

theorem deriv_gauge_ne {z} (hz : z ∈ slit p x) (hne : z ≠ x) :
    HasCoeffDerivAt (gauge p x) (coeff p z * gauge p x z -
      (z-x)⁻¹ • (gauge p x z * residue p x)) z := by
  have h := (gauge_spec p x).eqn z hz hne
  rw [scaled_eq_smul p x hne, smul_sub, smul_mul_assoc,
    inv_smul_smul₀ (sub_ne_zero.mpr hne)] at h
  exact h

theorem deriv_gauge (hx : x ∈ poleDomain p) {z} (hz : z ∈ slit p x) :
    HasCoeffDerivAt (gauge p x) (coeff p z * gauge p x z) z := by
  intro l
  have hc : ∀ m, AnalyticOnNhd ℂ (fun z => coeff p z m) (slit p x) :=
    fun _ _ hw => analytic_coeff p (slit_subset p x hx hw) _
  have h := analytic_ext_except (x := x) (isOpen_slit p x)
    ((analytic_gauge p x l).deriv)
    (analytic_mul hc (analytic_gauge p x) l)
    (fun _ hw hn => by simpa [residue_eq_zero p x hx] using (deriv_gauge_ne p x hw hn l).deriv)
    z hz
  rw [← h]
  exact (analytic_gauge p x l z hz).differentiableAt.hasDerivAt

def frame (z w : ℂ) : Words ℂ α :=
  gauge p x z * exp (w • residue p x)

theorem aug_frame {z} (hz : z ∈ slit p x) (w) : aug (frame p x z w) = 1 := by
  simp [frame, aug_gauge p x hz]

theorem frame_eq_gauge (hx : x ∈ poleDomain p) (z w) :
    frame p x z w = gauge p x z := by simp [frame, residue_eq_zero p x hx]

theorem deriv_frame {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]
    {z w : K → ℂ} {t : K} (hz : z t ∈ slit p x) (hne : z t ≠ x) {d : ℂ}
    (hd : HasDerivAt z d t) (hw : HasDerivAt w (d / (z t-x)) t) :
    HasCoeffDerivAt (fun u => frame p x (z u) (w u))
      ((d • coeff p (z t)) * frame p x (z t) (w t)) t := by
  apply HasCoeffDerivAt.frame (aug_residue p x) hw
  simpa only [smul_sub, smul_mul_assoc, smul_smul, div_eq_mul_inv] using
    (deriv_gauge_ne p x hz hne).comp hd

theorem gauge_letter_deriv {z} (hz : z ∈ slit p x) (hne : z ≠ x) (i) :
    HasDerivAt (fun t => gauge p x t [i])
      (if x = p i then 0 else (z - p i)⁻¹) z := by
  have d := deriv_gauge_ne p x hz hne [i]
  rw [Series.sub_apply, Series.smul_apply, Series.mul_singleton, Series.mul_singleton,
    aug_gauge p x hz, residue_singleton] at d
  split
  · next hi => simpa [coeff, hi] using d
  · next hi => simpa [coeff, hi] using d

theorem gauge_letter {z} (hz : z ∈ slit p x) (i) :
    gauge p x z [i] = Complex.log ((z - p i)/(x - p i)) := by
  let f t := Complex.log ((t - p i)/(x - p i))
  have d (t) (ht : t ∈ slit p x) :
      HasDerivAt f (if x = p i then 0 else (t - p i)⁻¹) t := by
    unfold f
    split
    · next he => simp [he]; exact hasDerivAt_const ..
    · next he =>
        convert (((hasDerivAt_id' t).sub_const (p i)).div_const (x - p i)).clog (ht i he) using 1
        all_goals try with_reducible_and_instances rfl
        have := sub_ne_zero.mpr he
        field_simp
  have df : DifferentiableOn ℂ f (slit p x) :=
    fun t ht => (d t ht).differentiableAt.differentiableWithinAt
  have h := analytic_gauge p x [i]
  refine (isOpen_slit p x).eqOn_of_deriv_eq
    (connected_slit p x).isConnected.isPreconnected h.differentiableOn df
    (fun _ hw => analytic_ext_except (x := x) (isOpen_slit p x) h.deriv
      (df.analyticOnNhd (isOpen_slit p x)).deriv
      (fun t ht hn => (gauge_letter_deriv p x ht hn i).deriv.trans (d t ht).deriv.symm) _ hw)
    (mem_slit p x) ?_ hz
  simp [f]

theorem frame_letter {z} (hz : z ∈ slit p x) (w) (i) :
    frame p x z w [i] =
      if x = p i then w else Complex.log ((z - p i)/(x - p i)) := by
  rw [frame, Series.mul_singleton, aug_gauge p x hz, gauge_letter p x hz, aug_exp,
    exp_apply_singleton, Series.smul_apply, residue_singleton]
  by_cases h : x = p i <;> simp [h]

section

open Analytic

theorem pole_transport {s : Set ℂ} (hs : IsOpen s) (f d : ℂ → ℂ)
    (hf : ∀ z ∈ s, HasDerivAt f (d z) z)
    (F : ℂ → Words ℂ α)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F ((d z • coeff p (f z)) * F z) z)
    (φ : C(s, poleDomain p)) (hφ : ∀ z, (φ z : ℂ) = f z)
    {a b : s} (γ : πpath a b) :
    F b = poleHolonomy p .top (γ.map φ) * F a := by
  classical
  let ψ (z : ℂ) := if hz : z ∈ s then φ ⟨z, hz⟩ else φ a
  let g z := (ψ z : ℂ)
  have hg z (hz : z ∈ s) : g z = f z := by simp [g, ψ, hz, hφ]
  have dg z (hz : z ∈ s) : HasDerivAt g (d z) z :=
    (hf z hz).congr_of_eventuallyEq ((hs.eventually_mem hz).mono hg)
  have an : AnalyticOnNhd ℂ g s := DifferentiableOn.analyticOnNhd
    (fun z hz => (dg z hz).differentiableAt.differentiableWithinAt) hs
  have hp z (hz : z ∈ s) : HolAt ψ z :=
    regAt_subtype.mpr (holAt_iff.mpr (an z hz))
  have hplot : plotMap hp = φ := by
    apply ContinuousMap.ext
    rintro ⟨z, hz⟩
    exact dite_eq_left hz
  rw [← hplot]
  refine horizontal_transport hp hs (poleForm p) F he ?_ γ
  intro z hz
  convert h z hz using 1
  all_goals try with_reducible_and_instances rfl
  rw [coeff, ← letters_smul]
  congr 2
  funext i
  rw [poleForm_eval p i (hp z hz)]
  change deriv g z / (g z - p i) = _
  rw [(dg z hz).deriv, hg _ hz, div_eq_mul_inv]

theorem gauge_transport (hx : x ∈ poleDomain p)
    {a b : slit p x} (γ : πpath a b) :
    gauge p x b = poleHolonomy p .top (γ.map (.inclusion (slit_subset p x hx))) * gauge p x a :=
  pole_transport p (isOpen_slit p x) id (fun _ => 1)
    (fun z _ => hasDerivAt_id z)
    (gauge p x) (fun _ hz => aug_gauge p x hz)
    (fun _ hz => by rw [one_smul]; exact deriv_gauge p x hx hz)
    _ (fun _ => rfl) γ

end

end OAI.NumberTheory.Transcendence.Curves.Tangent

namespace OAI.NumberTheory.Transcendence.Curves

namespace Tangent

open Set Series

variable {α : Type} (p : α ↪ ℂ) (x : Endpoint ℂ)

variable [Finite α]

theorem ray_transport {a b : logDomain p x} (γ : πpath a b) :
    frame p x.1 (ray x b) b =
      poleHolonomy p .top (γ.map (rayMap p x)) * frame p x.1 (ray x a) a :=
  pole_transport p (isOpen_logDomain p x) (ray x) (fun z => Complex.exp z * x.2)
    (fun z _ => deriv_ray x z) (fun w => frame p x.1 (ray x w) w)
    (fun z hz => aug_frame p x.1 hz z)
    (fun z hz => deriv_frame p x.1 (z := ray x) (t := z) (w := id)
      hz (ray_ne x z) (deriv_ray x z) (by
      rw [ray_sub, div_self (by simp)]
      exact hasDerivAt_id z))
    (rayMap p x) (fun _ => rfl) γ

namespace Anchor

variable {p x}

def hol (a : Anchor p x) : Words ℂ α := frame p x.1 a.z a.w

@[simp] theorem aug_hol (a : Anchor p x) : aug a.hol = 1 :=
  aug_frame p x.1 a.slit_mem _

@[simp] theorem hol_ordinary (hx : x.1 ∈ poleDomain p) :
    (ordinary p x hx).hol = 1 := by
  simp [hol, frame_eq_gauge p x.1 hx, ordinary]

theorem transport (a b : Anchor p x) :
    ∃ γ : πpath a.z b.z, b.hol = poleHolonomy p .top γ * a.hol := by
  by_cases hx : x.1 ∈ poleDomain p
  · have := isPathConnected_iff_pathConnectedSpace.mp (connected_slit p x.1)
    let t (a : Anchor p x) : slit p x.1 := ⟨a.z, a.slit_mem⟩
    let γ : πpath (t a) (t b) := .mk (PathConnectedSpace.somePath _ _)
    refine ⟨γ.map (.inclusion (slit_subset p x.1 hx)), ?_⟩
    simp only [hol, frame_eq_gauge p x.1 hx]
    exact gauge_transport p x.1 hx γ
  · have := isPathConnected_iff_pathConnectedSpace.mp (connected_logDomain p x)
    have he (a : Anchor p x) : (a.z : ℂ) = ray x a.w :=
      by rw [ray, ← a.log_eq.resolve_left hx, add_sub_cancel]
    let t (a : Anchor p x) : logDomain p x :=
      ⟨a.w, show ray x a.w ∈ slit p x.1 by rw [← he]; exact a.slit_mem⟩
    let γ : πpath (t a) (t b) := .mk (PathConnectedSpace.somePath _ _)
    simp only [hol]
    rw [he, he]
    have he' (a : Anchor p x) : a.z = rayMap p x (t a) := Subtype.ext (he a)
    rw [he', he']
    exact ⟨_, ray_transport p x γ⟩

end Anchor

end Tangent
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Traverse
attribute [-instance] _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.holGerm_rep _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.rep_self _root_.OAI.NumberTheory.Transcendence.Analytic.holGerm_const _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_one _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.reindex_deg _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.reindex_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.tate_P_apply _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.tate_deg _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tangential holonomy on a punctured line, II: composition and shuffle

`IsTraverse p x y V`: `V` is a series of iterated integrals from endpoint `x`
to endpoint `y`, possibly tangential. Defined using log frames on the two
slit domains and ordinary paths in between ("anchors"). Independent of
how far one advances to reach the anchors: changing anchors amounts to
composing with ordinary paths on the two sides and gives the very same
set of series.

To get shuffle without analyzing regularized multiple integrals, we use
the freedom to change anchors and to wind as often as we please. Ordinary
holonomies satisfy shuffle. Comparing with ordinary holonomies at nearby
points `z` yields identities involving the log frames `G(z) * exp(w • R)`.
One can change `w` by any multiple of `2πi`, so these become polynomial
identities in `w`. Substitute `w = 0`, then go to the endpoint; the gauge
disappears.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Set Series Topology Filter Tangent

variable {α : Type} [Finite α]

def IsTraverse (p : α ↪ ℂ) (x y : Endpoint ℂ) (V : Words ℂ α) : Prop :=
  ∃ (a : Anchor p x) (b : Anchor p y) (γ : πpath a.z b.z),
    b.hol * V = poleHolonomy p .top γ * a.hol

namespace IsTraverse

variable {p : α ↪ ℂ} {x y z : Endpoint ℂ} {V W : Words ℂ α}

theorem at_anchors (h : IsTraverse p x y V) (a : Anchor p x) (b : Anchor p y) :
    ∃ γ : πpath a.z b.z, b.hol * V = poleHolonomy p .top γ * a.hol := by
  obtain ⟨a', b', γ, e⟩ := h
  obtain ⟨α, hα⟩ := a.transport a'
  obtain ⟨β, hβ⟩ := b'.transport b
  refine ⟨(α.trans γ).trans β, ?_⟩
  rw [hβ, mul_assoc, e, hα]
  simp [poleHolonomy, holonomy_trans, mul_assoc]

theorem aug (h : IsTraverse p x y V) : Series.aug V = 1 := by
  obtain ⟨a, b, γ, e⟩ := h
  simpa [poleHolonomy] using congrArg Series.aug e

theorem unit (h : IsTraverse p x y V) : IsUnit V :=
  Series.isUnit_iff.mpr (by simp [h.aug])

theorem mul (h : IsTraverse p y z W) (k : IsTraverse p x y V) :
    IsTraverse p x z (W * V) := by
  obtain ⟨b, c, β, e⟩ := h
  inhabit Anchor p x
  obtain ⟨α, g⟩ := k.at_anchors default b
  refine ⟨_, c, α.trans β, ?_⟩
  rw [← mul_assoc, e, mul_assoc, g]
  rw [poleHolonomy, poleHolonomy, poleHolonomy, holonomy_trans, mul_assoc]

theorem inverse (h : IsTraverse p x y V) : IsTraverse p y x (Ring.inverse V) := by
  have hu := h.unit
  obtain ⟨a, b, γ, e⟩ := h
  refine ⟨b, a, γ.symm, hu.mul_right_cancel ?_⟩
  rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one, mul_assoc, e, ← mul_assoc]
  simp [poleHolonomy, ← holonomy_trans]

theorem of_anchors (a : Anchor p x) (b : Anchor p y) (he : a.z = b.z)
    (h : b.hol * V = a.hol) : IsTraverse p x y V := by
  refine ⟨a, b, (.refl b.z : πpath b.z b.z).cast he rfl, ?_⟩
  have h1 {u v : poleDomain p} (e : u = v) :
      poleHolonomy p .top ((.refl v : πpath v v).cast e rfl) = 1 := by
    subst v; simp [poleHolonomy]
  rw [h1, one_mul, h]

theorem anchor (a : Anchor p x) (he : (a.z : ℂ) = y.1) : IsTraverse p x y a.hol :=
  of_anchors a (.ordinary p y (he ▸ a.z.property)) (Subtype.ext he) (by simp)

end IsTraverse

namespace IsShuffle

section
variable {β : Type*}

theorem of_poly {P : Words (Polynomial ℂ) β}
    (h : {z | IsShuffle (Series.map (Polynomial.evalRingHom z) P)}.Infinite)
    (z : ℂ) :
    IsShuffle (Series.map (Polynomial.evalRingHom z) P) := by
  have hP : IsShuffle P := by
    constructor
    · refine Polynomial.eq_of_infinite_eval_eq _ _ (h.mono ?_)
      intro t ht
      change IsShuffle _ at ht
      simpa using ht.nil
    · intro u v
      refine Polynomial.eq_of_infinite_eval_eq _ _ (h.mono ?_)
      intro t ht
      change IsShuffle _ at ht
      let φ := Polynomial.evalRingHom t
      change φ _ = φ _
      rw [map_shuffleSum, map_mul]
      simp_rw [← map_apply]
      exact ht.shuffle u v
  have e : (Series.map (Polynomial.evalRingHom z) P).get =
      fun l => (Polynomial.evalRingHom z) (P l) :=
    funext (map_apply _ P)
  rw [e]
  exact hP.map _

theorem of_tendsto {T : Type*} {p : Filter T} [p.NeBot] {f : T → Words ℂ β} {g}
    (hf : Tendsto f p (𝓝 g)) (h : ∀ᶠ t in p, IsShuffle (f t)) :
    IsShuffle g := by
  have he := Series.tendsto_iff.mp hf
  refine ⟨tendsto_nhds_unique_of_eventuallyEq (he []) tendsto_const_nhds
    (h.mono (fun _ ht => ht.nil)), fun u v => ?_⟩
  have hs : Tendsto (fun t => shuffleSum (f t) u v) p (𝓝 (shuffleSum g u v)) := by
    unfold shuffleSum
    induction shuffles u v with
    | nil => exact tendsto_const_nhds
    | cons a _ ih =>
      simpa only [List.map_cons, List.sum_cons] using (he a).add ih
  exact tendsto_nhds_unique_of_eventuallyEq hs ((he u).mul (he v))
    (h.mono (fun _ ht => ht.shuffle u v))

end
end IsShuffle

namespace Series

theorem tendsto_inverse_of_aug_one {β R T : Type*} {b : Bound}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {p : Filter T} {f : T → Series R β b} {g}
    (hf : Tendsto f p (𝓝 g)) (ha : ∀ᶠ t in p, aug (f t) = 1) (hg : aug g = 1) :
    Tendsto (fun t => Ring.inverse (f t)) p (𝓝 (Ring.inverse g)) := by
  have hc : ContinuousOn (Ring.inverse : Series R β b → _) {v | aug v = 1} :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_inverse_of_aug_one continuous_subtype_val (fun v => v.prop))
  exact (hc g hg).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hf, ha⟩)

end Series

namespace IsTraverse

variable {p : α ↪ ℂ} {x y : Endpoint ℂ} {V : Words ℂ α}

theorem trim_shuffle (h : IsTraverse p x y V) (z v : ℂ)
    (hz : z ∈ slit p x.1) (hv : v ∈ slit p y.1)
    (hi : {w | z-x.1 = Complex.exp w * x.2 ∧ v-y.1 = Complex.exp w * y.2}.Infinite) :
    IsShuffle (gauge p y.1 v * V * Ring.inverse (gauge p x.1 z) : Words ℂ α) := by
  let P : Words (Polynomial ℂ) α :=
    Series.map Polynomial.C (gauge p y.1 v) * expPoly (residue p y.1) *
      Series.map Polynomial.C V * expPoly (-residue p x.1) *
      Series.map Polynomial.C (Ring.inverse (gauge p x.1 z))
  have hi' : {w | IsShuffle (Series.map (Polynomial.evalRingHom w) P)}.Infinite := by
    apply hi.mono
    rintro w ⟨hx, hy⟩
    obtain ⟨γ, e⟩ := h.at_anchors (.ofLog p x z w hz hx) (.ofLog p y v w hv hy)
    change frame p y.1 v w * V = _ * frame p x.1 z w at e
    have he : Series.map (Polynomial.evalRingHom w) P = poleHolonomy p .top γ := by
      simp only [P, map_mul, eval_map_C, eval_expPoly, smul_neg]
      unfold frame at e
      rw [e]
      have hu : IsUnit (Tangent.gauge p x.1 z) :=
        Series.isUnit_iff.mpr (by rw [aug_gauge p x.1 hz]; exact isUnit_one)
      rw [← mul_assoc _ _ (exp _), mul_assoc _ (exp _) (exp _),
        ← exp_add (Commute.refl (w • residue p x.1)).neg_right, add_neg_cancel, exp_zero, mul_one,
        mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    rw [mem_ofPred, he]
    exact holonomy_shuffle ..
  simpa [P, eval_map_C] using IsShuffle.of_poly hi' 0

theorem shuffle (h : IsTraverse p x y V) : IsShuffle V := by
  let L := 𝓝[≠] (0 : ℂ)
  let z (x : Endpoint ℂ) (t : ℂ) := x.1 + t * x.2
  let g (x : Endpoint ℂ) (t : ℂ) := Tangent.gauge p x.1 (z x t)
  have hz (x) : Tendsto (z x) L (𝓝 x.1) := by
    have hc : Continuous (z x) := by unfold z; fun_prop
    simpa [z] using (hc.tendsto 0).mono_left (show L ≤ _ from nhdsWithin_le_nhds)
  have hs (x) : ∀ᶠ t in L, z x t ∈ slit p x.1 :=
    (hz x).eventually ((isOpen_slit p _).eventually_mem (mem_slit p _))
  have hg (x) : Tendsto (g x) L (𝓝 1) := by
    rw [← gauge_center p x.1]
    exact Series.tendsto_iff.mpr fun l =>
      (analytic_gauge p _ l _ (mem_slit p _)).continuousAt.tendsto.comp (hz x)
  have hf : Tendsto (fun t => g y t * V * Ring.inverse (g x t)) L (𝓝 V) := by
    simpa using ((hg y).mul_const V).mul (tendsto_inverse_of_aug_one (hg x)
      ((hs x).mono fun _ => aug_gauge p x.1) (by simp))
  apply IsShuffle.of_tendsto hf
  have ht : ∀ᶠ t in L, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hs x, hs y, ht] with t hx hy h0
  apply trim_shuffle h (z x t) (z y t) hx hy
  let d (n : ℕ) := Complex.log t + n * tatePeriod
  have hd : Function.Injective d := fun _ _ he =>
    Nat.cast_injective (mul_right_cancel₀ tatePeriod_ne_zero (add_left_cancel he))
  apply (Set.infinite_range_of_injective hd).mono
  rintro _ ⟨n, rfl⟩
  have he : Complex.exp (d n) = t := by
    unfold d
    rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_nat_mul,
      tatePeriod, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  simp [z, he]

end IsTraverse

/-- The rational Betti structure on truncated dR words. -/
def PathRat (p : α ↪ ℂ) (x y : Endpoint ℂ) (n : ℕ) :
    Submodule ℚ (TWords ℂ α n) :=
  Submodule.span ℚ (trunc (Bound.le_top _) '' {V | IsTraverse p x y V})

open MixedTate

variable [DecidableEq α]

open Classical in
/-- Some triangular period matrix for the words. We prescribe the span,
not individual columns. Specification: `pathMatrix_spec`. -/
def pathMatrix (p : α ↪ ℂ) (x y : Endpoint ℂ) (n : ℕ) : TMatrix (Word α n) where
  deg w := w.val.length
  P := if h : ∃ P, IsWordMatrix (PathRat p x y n) P then h.choose.P
    else gradeUnit (fun w => w.val.length) tatePeriodUnit
  triangular := by
    split
    · next h =>
        rw [← funext h.choose_spec.deg]
        exact h.choose.triangular
    · exact TriDeg.grade tatePeriodUnit

@[simp] theorem pathMatrix_deg (p : α ↪ ℂ) (x y : Endpoint ℂ) (n) (w) :
    (pathMatrix p x y n).deg w = w.val.length := rfl

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Affine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine covariance

Apply `z ↦ c z + d` in tandem with forgetting some punctures.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Tangent Analytic Series

namespace Tangent

variable {α β : Type} {p : α ↪ ℂ} {q : β ↪ ℂ} {j : β → α} {c : ℂˣ} {d : ℂ}
  (h : ∀ i, q i = c * p (j i) + d)

include h

theorem affine_slit {x z} (hz : z ∈ slit p x) :
    (c : ℂ) * z + d ∈ slit q (c * x + d) := by
  intro i hi
  have hi' : x ≠ p (j i) := fun he => hi (by rw [he, h])
  rw [h, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub,
    mul_div_mul_left _ _ c.ne_zero]
  exact hz _ hi'

theorem affine_scaled (x z) :
    scaled q (c * x + d) (c * z + d) = relabel j (scaled p x z) := by
  rw [scaled, scaled, relabel_letters]
  congr 1
  funext i
  simp [h, c.ne_zero, ← mul_sub, mul_div_mul_left _ _ c.ne_zero]

theorem affine_residue (x) :
    residue q (c * x + d) = relabel j (residue p x) := affine_scaled h x x

variable [Finite α] [Finite β]

theorem affine_gauge {x z} (hz : z ∈ slit p x) :
    gauge q (c * x + d) (c * z + d) = relabel j (gauge p x z) := by
  let A z := relabel j (scaled p x z)
  have h₁ : IsLogGauge (slit p x) x A (fun z => relabel j (gauge p x z)) :=
    { analytic l := by simp_rw [relabel_apply]; exact analytic_gauge p x _
      center := by simp
      eqn z hz hn := by
        simpa [A] using ((gauge_spec p x).eqn z hz hn).relabel j }
  have h₂ : IsLogGauge (slit p x) x A
      (fun z => gauge q (c * x + d) (c * z + d)) := by
    constructor
    · exact fun l z hz =>
        (analytic_gauge q _ l _ (affine_slit h hz)).comp
          (f := fun z => c * z + d)
          ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
    · simp
    · intro z hz hn
      have he : (c : ℂ) * z + d ≠ c * x + d := by simp [c.ne_zero, hn]
      have ds : HasDerivAt (fun z => c * z + d) (c : ℂ) z := by
        simpa using ((hasDerivAt_id' z).const_mul (c:ℂ)).add_const d
      have g := ((gauge_spec q _).eqn _ (affine_slit h hz) he).comp
        (a := fun z => c * z + d) ds
      rw [add_sub_add_right_eq_sub, ← mul_sub, mul_inv, smul_smul, mul_inv_cancel_left₀ c.ne_zero,
        affine_scaled h, affine_scaled h] at g
      exact g
  exact h₂.unique (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => by simp [A]) h₁ hz

theorem affine_frame {x z} (hz : z ∈ slit p x) (w) :
    frame q (c * x + d) (c * z + d) w = relabel j (frame p x z w) := by
  simp [frame, affine_gauge h hz, affine_residue h]

end Tangent

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalRel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveAway _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurvePolynomial _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois action on paths

We work with complex automorphisms and allow the embedding to move;
this avoids choices of paths for comparisons across embeddings.
The relation `ProPath.GalRel σ p p'` tests, for all finite étale
covers over the source ring, that the profinite paths match by conjugation
on their fibers. We develop its naturality and basic properties.

`ProGalois` is our (to-be-proved) main existence and uniqueness
interface for smooth affine curves.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Function Filter Topology

namespace Curves

/-! ## Finite étale algebras -/

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y z : Sol ι A} {x' y' z' : Sol ι' A}

/-! ## Conjugate profinite paths -/

namespace ProPath

namespace GalRel

variable {p : ProPath x y} {p' : ProPath x' y'}

theorem trans {q : ProPath y z} {q' : ProPath y' z'}
    (h : GalRel σ p p') (h' : GalRel σ q q') :
    GalRel σ (p.trans q) (p'.trans q') := by
  refine ⟨h.source,h'.target,fun B u u' e => ?_⟩
  rw [FinEt.tr_trans, FinEt.tr_trans]
  exact h'.tr B (h.tr B e)

end GalRel

end ProPath

namespace ProPath
variable [ProGalois] [SmoothCurve k A]

variable (σ)

theorem galRel (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') (p : ProPath x y) :
    GalRel σ p (gal σ hx hy p) :=
  (ProGalois.exists_unique hx hy p).exists.choose_spec

theorem gal_trans (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hz : Sol.Conj σ z z') (p : ProPath x y) (q : ProPath y z) :
    gal σ hx hz (p.trans q) = (gal σ hx hy p).trans (gal σ hy hz q) :=
  (galRel ..).unique ((galRel ..).trans (galRel ..))

end ProPath

end Curves

/-! ## Algebraic endpoints -/

namespace Sol

section

variable {R A T : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing T]

theorem conj_extend (x : Sol (RingHom.id R) A) {σ : Gal(ℂ/ℚ)} {ι ι' : R →+* ℂ}
    (e : ∀ r, σ (ι r) = ι' r) : Conj σ (x.extend ι) (x.extend ι') :=
  fun a => e (x a)

end

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' : R →+* ℂ} {x : Sol ι A} {σ : Gal(ℂ/ℚ)}

theorem conj_extend_fixed
    {K : IntermediateField ℚ ℂ} [NumberField K] [Algebra K A]
    (x : Sol (RingHom.id K) A)
    (h : galRes σ ∈ GK K) :
    Conj σ (x.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) :=
  conj_extend x (fun a => (galRes_mem_GK K).mp h _ a.property)

end Sol
namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}

namespace ProPath

section
variable {K : IntermediateField ℚ ℂ} [NumberField K]
    {R : Type} [CommRing R] [Algebra K R]
    [ProGalois] [SmoothCurve K R]

local notation "ι₀" => algebraMap K ℂ

/-- Action for rational endpoints. -/
def galK (x y : Sol (RingHom.id K) R) (g : GK K) :
    ProPath (x.extend ι₀) (y.extend ι₀) ≃ₜ ProPath (x.extend ι₀) (y.extend ι₀) :=
  gal (liftGQ g)
    (x.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))
    (y.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))

end

end ProPath

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_ProBetti
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Truncated Betti coordinates of profinite paths

For coefficients in **any profinite commutative ring**, the class
of an ordinary path extends to profinite paths, continuously.
Any continuous map of profinite path groupoids (continuity on homs)
therefore induces linear maps on the truncated Betti modules.
This is the linear algebra we need to use Galois actions on paths.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Series Function Matrix

universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {w x y z : X}
section
variable {R S α β γ : Type u} {n : ℕ}
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [CompactSpace S] [TotallyDisconnectedSpace S]

/-! ## Maps between profinite path groupoids -/

variable {f : X → Y} {g : Y → Z}

namespace PathBasis

variable (b : PathBasis X α)

variable [Finite α]

section
variable (b' : PathBasis Y β) (F : ProPathMap f)

variable [Finite β]

theorem proPush_surjective (hs : Surjective (F.map (x := x) (y := y))) :
    Surjective (b.proPush R n b' F x y) := by
  intro v
  change v ∈ LinearMap.range _
  induction v using b'.betti_induction (f x) (f y) with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p =>
    obtain ⟨q,hq⟩ := hs (.of p)
    exact ⟨b.proBetti R n q, by rw [proPush_proBetti, hq, proBetti_of]⟩

end

theorem proPush_bijective (b' : PathBasis Y α) (F : ProPathMap f)
    (hs : Surjective (F.map (x := x) (y := y))) :
    Bijective (b.proPush R n b' F x y) :=
  OrzechProperty.bijective_of_surjective_of_injective .id _ injective_id
    (b.proPush_surjective b' F hs)

variable [DecidableEq α]

/-- Matrix of the induced map (when invertible). -/
def proPushGL (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ)
    (b' : PathBasis Y α) (F : ProPathMap f)
    (hs : Surjective (F.map (x := x) (y := y))) :
    GL (Word α n) R :=
  ((isUnit_toMatrix _).mpr (b.proPush_bijective b' F hs)).unit

/-! ## Continuity of matrix families -/

end PathBasis
end

/-! ## The image of paths -/

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalMatrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveAway _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurvePolynomial _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois matrices in path bases

Betti coordinates send conjugate paths into one another via matrices over
the profinite integers. We define them by this characterization, using
dummy values in the bad case so the definitions have no dependency on proofs.
All the results are genuine under `ProGalois` (an assembly node).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Set Function Filter Topology
open Series Matrix

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' ι'' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {α β : Type} [Finite α] [DecidableEq α]

def ProPathMap.gal [ProGalois] [SmoothCurve k A]
    (σ : Gal(ℂ/ℚ)) (e : ∀ a, σ (ι a) = ι' a) :
    ProPathMap (Sol.conj (A := A) σ e) where
  map {_ _} := ProPath.gal σ (.conj σ e _) (.conj σ e _)
  map_trans _ _ := ProPath.gal_trans ..
  continuous_map := (ProPath.gal ..).continuous

namespace PathBasis

variable (b : PathBasis (Sol ι A) α) (n : ℕ) (b' : PathBasis (Sol ι' A) α)
  (x y : Sol ι A) (x' y' : Sol ι' A)

variable {x y x' y'} [ProGalois] [SmoothCurve k A]

theorem gal_map_surjective (σ : Gal(ℂ/ℚ)) (e : ∀ a, σ (ι a) = ι' a) (x y : Sol ι A) :
    Surjective ((ProPathMap.gal σ e).map (x := x) (y := y)) :=
  (ProPath.gal ..).surjective

end PathBasis
end

/-! ## Absolute Galois action for rational endpoints -/

namespace PathBasis

variable {K : IntermediateField ℚ ℂ}
    {A : Type} [CommRing A] [Algebra K A]
    {α : Type} [Finite α] [DecidableEq α]

local notation "ι₀" => algebraMap K ℂ

variable (b : PathBasis (Sol (algebraMap K ℂ) A) α) (n : ℕ) (x y : Sol (RingHom.id K) A)

/-- Galois representation in path coordinates at rational endpoints.
For smooth affine curves over number fields, the guard succeeds and the
representation acts on actual paths as expected (`gal_proBetti`). -/
def gal (b : PathBasis (Sol (algebraMap K ℂ) A) α) (n : ℕ) (x y : Sol (RingHom.id K) A) :
    GK K →* GL (Word α n) ZHat := by
  classical
  exact if h : ∃ g : GK K →* GL (Word α n) ZHat,
    ∀ (τ : GK K) (σ : Gal(ℂ/ℚ)), galRes σ = τ →
      g τ = b.galMatrix n b (x.extend ι₀) (y.extend ι₀) (x.extend ι₀) (y.extend ι₀) σ then
    h.choose else 1

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_RSys
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_one _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_zero _root_.OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist_unit _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.Groups.glReindex_apply_symm _root_.OAI.NumberTheory.Transcendence.Groups.glReindex_refl _root_.OAI.NumberTheory.Transcendence.Groups.glReindex_symm_apply _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison systems from vertices

`Vertex.sys` retains the comparison and uses the family of local Galois
actions at primes in a specified set. Uses the chosen p-adic embeddings
into the complex numbers throughout.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Vertex
open Groups Matrix Arith.Local

variable {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]

variable (V : Vertex K ι)

def sys (S : Set Nat.Primes) : RSys qbar (↥S × ↥(GK K)) ι where
  P := V.P
  T i := V.galC i.1 i.2

@[simp]
lemma sys_P (S : Set Nat.Primes) :
    (V.sys S).P = V.P := rfl

@[simp]
lemma sys_T (S : Set Nat.Primes) (i : ↥S × ↥(GK K)) :
    (V.sys S).T i = V.galC i.1 i.2 := rfl

@[simp]
lemma baseChange_galC (h : K ≤ L) (p : Nat.Primes) (σ : GK L) :
    (V.baseChange h).galC p σ = V.galC p (Subgroup.inclusion (GK_antitone h) σ) :=
  rfl

@[simp]
lemma reindex_galC (e : ι ≃ J) (p : Nat.Primes) (σ : GK K) :
    (V.reindex e).galC p σ = glReindex e (V.galC p σ) := rfl

end OAI.NumberTheory.Transcendence.Drive.Vertex
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Frame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Groups Matrix Drive

variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {A : Type} [CommRing A] [Algebra K A] {α : Type}

namespace PathFrame

variable (F : PathFrame K A α)

variable [Finite α] [DecidableEq α]

/-- Path vertex with comparison and integral Galois representation.
Use when K is a number field and A a smooth curve. -/
def vertex (j : ℕ) : Vertex K (Word α j) where
  P := F.b.compGL F.ω j F.xc F.yc
  gal := F.b.gal j F.x F.y

end PathFrame

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Assembly interface for path drive construction on finite covers. -/
class CoverReady (Q : Prop) : Prop where
  ready {K : IntermediateField ℚ ℂ} [NumberField K] (hK : Dense (K : Set ℂ))
    {L : Line K} (A : Cover L) {α : Type} [Finite α] [DecidableEq α]
    (F : PathFrame K A α) (j : ℕ) : (F.vertex j).Ready Q

abbrev CoverReadyQual := CoverReady False

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Straight
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The straight path

Assume no pole on the open segment from 0 to 1. The two frames (`forward`
and `backward`) are solutions normalized at the respective ends 0 and 1;
their transition `straight` is computed in the middle. We give the
log-poly expansion to order zero, in particular the regularized
coefficients and limits when defined.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Tangent

open Set Series Topology Filter

variable {α : Type} (p : α ↪ ℂ)

/-- The interior of the straight path is clear of poles. -/
def Clear : Prop := ∀ t : ℝ, t ∈ Ioo 0 1 → (t : ℂ) ∈ poleDomain p

section

variable {p} (hp : Clear p) {t : ℝ} (ht : t ∈ Ioo 0 1)
include hp ht

theorem Clear.slit (x : ℝ) (hx : x ∈ Icc 0 1) :
    (t : ℂ) ∈ Tangent.slit p x := by
  apply slit_of_segment
  intro i hi
  rw [segment_eq_image]
  rintro ⟨u, hu, e⟩
  have hu' : 0 < u := hu.1.lt_of_ne (by rintro rfl; exact hi (by simpa using e))
  have hs : (1-u)*x+u*t ∈ Ioo 0 1 :=
    ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) hx.1) (mul_pos hu' ht.1), by
      nlinarith [hx.2, hu.2, mul_pos hu' (sub_pos.mpr ht.2)]⟩
  exact hp _ hs ⟨i, by simpa [Complex.real_smul] using e.symm⟩

theorem Clear.slit_zero : (t : ℂ) ∈ Tangent.slit p 0 := by
  simpa using hp.slit ht 0 (by simp)
theorem Clear.slit_one : (t : ℂ) ∈ Tangent.slit p 1 := by
  simpa using hp.slit ht 1 (by simp)

end

variable [Finite α]

def forward (t : ℝ) : Words ℂ α :=
  frame p 0 t (Real.log t)

def backward (t : ℝ) : Words ℂ α :=
  frame p 1 t (Real.log (1-t))

def straight : Words ℂ α :=
  Ring.inverse (backward p (1/2)) * forward p (1/2)

variable {p} (hp : Clear p)

section
variable {t : ℝ} (ht : t ∈ Ioo 0 1)
include hp ht

theorem traverse_forward :
    IsTraverse p (0, 1) (t, 1) (forward p t) :=
  IsTraverse.anchor (.ofLog p (0, 1) _ (Real.log t) (hp.slit_zero ht) (by
    simp [← Complex.ofReal_exp, Real.exp_log ht.1])) rfl

theorem traverse_backward :
    IsTraverse p (1, -1) (t, 1) (backward p t) :=
  IsTraverse.anchor (.ofLog p (1, -1) _ (Real.log (1-t)) (hp.slit_one ht) (by
    simp [← Complex.ofReal_exp, Real.exp_log (sub_pos.mpr ht.2)])) rfl

theorem forward_deriv :
    HasCoeffDerivAt (forward p) (Tangent.coeff p t * forward p t) t := by
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  unfold forward
  simpa using deriv_frame p 0 (z := Complex.ofReal) (w := fun t => Real.log t)
    (hp.slit_zero ht) h0 ((hasDerivAt_id' t).ofReal_comp)
    (by simpa using (Real.hasDerivAt_log ht.1.ne').ofReal_comp)

theorem backward_deriv :
    HasCoeffDerivAt (backward p) (Tangent.coeff p t * backward p t) t := by
  have h1 : (t : ℂ) ≠ 1 := by exact_mod_cast ht.2.ne
  have hl := ((hasDerivAt_id' t).const_sub 1).log (sub_ne_zero.mpr ht.2.ne')
  unfold backward
  simpa using deriv_frame p 1 (z := Complex.ofReal) (w := fun t => Real.log (1-t))
    (hp.slit_one ht) h1 ((hasDerivAt_id' t).ofReal_comp)
    (by convert hl.ofReal_comp using 1; push_cast; rw [neg_div, ← div_neg, neg_sub])

theorem forward_deriv_cons (i l) :
    HasDerivAt (fun t => forward p t (i::l)) (forward p t l / (t - p i : ℂ)) t := by
  have h := forward_deriv hp ht (i::l)
  rw [Tangent.coeff, letters_mul _ _ _ _ (by simp)] at h
  simpa [div_eq_inv_mul] using h

end

include hp

theorem traverse_straight :
    IsTraverse p (0, 1) (1, -1) (straight p) :=
  (traverse_backward hp half_mem).inverse.mul (traverse_forward hp half_mem)

theorem connection {t : ℝ} (ht : t ∈ Ioo 0 1) :
    forward p t = backward p t * straight p := by
  refine ode_unique (g := fun t => backward p t * straight p)
    isOpen_Ioo isPreconnected_Ioo half_mem ?_ (fun t => Tangent.coeff p t)
    (fun _ _ => by simp) (fun t ht => forward_deriv hp ht) ?_ ht
  · rw [straight, ← mul_assoc, Ring.mul_inverse_cancel _ (traverse_backward hp half_mem).unit, one_mul]
  · intro t ht
    rw [← mul_assoc]
    exact (backward_deriv hp ht).mul_const _

theorem straight_letter (i) (hi : p i = 0 ∨ p i = 1) :
    straight p [i] = 0 := by
  have eq := congrArg (fun v : Words ℂ α => v [i]) (connection hp half_mem)
  simp only [Series.mul_singleton, (traverse_straight hp).aug,
    (traverse_backward hp half_mem).aug, mul_one, one_mul] at eq
  have he : forward p (1/2) [i] = backward p (1/2) [i] := by
    rw [forward, backward, frame_letter p 0 (hp.slit_zero half_mem),
      frame_letter p 1 (hp.slit_one half_mem)]
    rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num,
      Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 1/2)]
    rcases hi with h|h <;> rw [h] <;> norm_num
  rw [he] at eq
  exact (add_eq_right.mp eq.symm)

theorem half_symm (j : α → α) (h : ∀ i, p i = 1 - p (j i)) :
    relabel j (forward p (1/2)) = backward p (1/2) ∧
    relabel j (backward p (1/2)) = forward p (1/2) := by
  have ha : ∀ i, p i = ((-1 : ℂˣ) : ℂ) * p (j i) + 1 := by
    intro i; rw [h i]; simp [sub_eq_add_neg, add_comm]
  constructor
  · rw [forward, backward, ← affine_frame ha (hp.slit_zero half_mem)]
    norm_num
  · rw [forward, backward, ← affine_frame ha (hp.slit_one half_mem)]
    norm_num

theorem straight_dual (j : α → α) (h : ∀ i, p i = 1 - p (j i)) :
    straight p = antipode (relabel j (straight p)) := by
  obtain ⟨e, f⟩ := half_symm hp j h
  rw [straight, (traverse_backward hp half_mem).shuffle.inverse_eq_antipode,
    map_mul, relabel_antipode, e, f, antipode_mul, antipode_antipode]

omit hp

theorem frame_asymptotic (p : α ↪ ℂ) {x : ℂ} {r : ℝ → ℂ}
    (hr : r 0 = x) (hd : DifferentiableAt ℝ r 0) :
    Tendsto (fun t => frame p x (r t) (Real.log t) -
      exp ((Real.log t : ℂ) • residue p x)) (𝓝[>] 0) (𝓝 0) := by
  let g t := gauge p x (r t)
  let e t := exp ((Real.log t : ℂ) • residue p x)
  let d : Words ℂ α := of (fun l => deriv (fun t => g t l) 0)
  have g0 : g 0 = 1 := by simp [g, hr]
  have hg : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (g t - 1)) (𝓝[>] 0) (𝓝 d) := by
    rw [← g0]
    refine Series.tendsto_iff.mpr ?_
    intro l
    have df : DifferentiableAt ℝ (fun t => g t l) 0 :=
      (((analytic_gauge p x l) _ (show r 0 ∈ slit p x by
          rw [hr]; exact mem_slit p x)).differentiableAt.restrictScalars ℝ).comp _ hd
    simpa [Complex.real_smul, d] using df.hasDerivAt.tendsto_slope_zero_right
  have he : Tendsto (fun t : ℝ => (t : ℂ) • e t) (𝓝[>] 0) (𝓝 0) := by
    refine Series.tendsto_iff.mpr (fun l => ?_)
    simpa [e, eval_expPoly_apply, mul_comm] using tendsto_poly_log (expPoly (residue p x) l)
  have hm := hg.mul he
  rw [mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : (t : ℂ) ≠ 0 := by exact_mod_cast (show 0 < t from ht).ne'
  rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ h, sub_mul, one_mul]
  rfl

theorem forward_asymptotic_zero (p : α ↪ ℂ) :
    Tendsto (fun t => forward p t - exp ((Real.log t : ℂ) • residue p 0))
      (𝓝[>] 0) (𝓝 0) :=
  frame_asymptotic p Complex.ofReal_zero (by fun_prop)

include hp

theorem forward_asymptotic_one :
    Tendsto (fun t => forward p t -
      exp ((Real.log (1-t) : ℂ) • residue p 1) * straight p)
      (𝓝[<] 1) (𝓝 0) := by
  have h₁ : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((show Continuous (fun t : ℝ => 1-t) by fun_prop).tendsto 1
        |>.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr (show t < 1 from ht)

  have h := ((frame_asymptotic (x := 1) (r := fun t => ((1-t:ℝ) : ℂ))
    p (by simp) (by fun_prop)).comp h₁).mul_const (straight p)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [Function.comp_apply, sub_sub_cancel, sub_mul, connection hp ht]
  rfl

theorem forward_reg (l) :
    ∃ P : Polynomial ℂ, P.eval 0 = straight p l ∧
      Tendsto (fun t => forward p t l - P.eval (Real.log (1-t) : ℂ))
        (𝓝[<] 1) (𝓝 0) := by
  let Q := expPoly (residue p 1) * Series.map Polynomial.C (straight p)
  have he (w : ℂ) : (Q l).eval w = (exp (w • residue p 1) * straight p) l := by
    change (Polynomial.evalRingHom w) (Q l) = _
    unfold Q
    rw [← map_apply, map_mul, eval_expPoly, eval_map_C]
  refine ⟨Q l, by simp [he], ?_⟩
  simpa [he] using Series.tendsto_iff.mp (forward_asymptotic_one hp) l

omit hp

omit [Finite α] in
theorem exp_residue_vanish (p : α ↪ ℂ) (x w : ℂ) (l) (i) (hi : i ∈ l) (hne : p i ≠ x) :
    exp (w • residue p x) l = 0 := by
  classical
  by_cases h : x ∈ poleDomain p
  · rw [residue_eq_zero p x h, smul_zero, exp_zero, one_apply, ite_eq_right]
    rintro rfl
    simp at hi
  · obtain ⟨j, hj⟩ := (not_not.mp h : x ∈ Set.range p)
    rw [residue_eq_X p x j hj.symm, exp, univariate_smul_X_apply, ite_eq_right]
    rintro ⟨he, _⟩
    rw [← he] at hi
    exact hne ((List.mem_replicate.mp hi).2 ▸ hj)

theorem forward_tendsto_zero (p : α ↪ ℂ) (l) (i) (hi : i ∈ l) (hne : p i ≠ 0) :
    Tendsto (fun t => forward p t l) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Series.sub_apply, Series.zero_apply, sub_zero, fun w => exp_residue_vanish p _ w l i hi hne] using
    Series.tendsto_iff.mp (forward_asymptotic_zero p) l

end OAI.NumberTheory.Transcendence.Curves.Tangent

namespace OAI.NumberTheory.Transcendence.Curves

variable {k : Type} [Field k]

namespace Tangent

theorem liPole_clear (ξ : ℂˣ) (h : ‖(ξ : ℂ)‖ ≤ 1) : Clear (liPole ξ) := by
  intro t ht
  rw [mem_poleDomain]
  intro b
  cases b
  · rw [liPole_false]
    exact_mod_cast ht.1.ne'
  · rw [liPole_true]
    intro he
    have ht' : ‖(t : ℂ)‖ < 1 := by simpa [abs_of_pos ht.1] using ht.2
    rw [he, norm_inv] at ht'
    have := one_le_inv₀ (norm_pos_iff.mpr ξ.ne_zero)
    exact ht'.not_ge (this.mpr h)

end Tangent
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Restrict
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_one _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_zero _root_.OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist_unit _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.Groups.twist_symm_twist _root_.OAI.NumberTheory.Transcendence.Groups.twist_twist_symm _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restriction of slots, extension of fields

The functor `X.restrict L r` from systems over K with slots I to systems
over L with slots J, given K ≤ L and r : J → I. It preserves morphisms,
subobjects, tensor operations and subquotients; the group shrinks.
-/

section
noncomputable section

open Matrix
namespace OAI.NumberTheory.Transcendence.Groups

variable {K L : IntermediateField ℚ ℂ}

namespace RSys

variable {I J : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m}

section

variable (X Y L) (r : J → I)

@[simp]
lemma restrict_jump (σ : GalC) :
    (X.restrict L r).jump σ = X.jump σ := rfl

end

/-! Over ⊤ only the operators matter. -/

end RSys

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Reindex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_one _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_zero _root_.OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist_unit _root_.OAI.NumberTheory.Transcendence.Groups.RSys.restrict_jump _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reindexing and tensor isomorphisms

`RSys.reindex` API, including canonical reindexings for tensor operations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

/-! ## Reindexing and tensor operations -/

variable {n m k n' m' : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I k)
variable (e : n ≃ n') (f : m ≃ m')

@[simp] lemma reindex_refl : X.reindex (.refl _) = X := rfl

@[simp] lemma reindex_trivialSys :
    (trivialSys K I n).reindex e = trivialSys K I n' := by
  simp [RSys.ext_iff, funext_iff]

@[simp] lemma dual_dual : X.dual.dual = X := rfl

@[simp] lemma dual_unit : (unit K I).dual = unit K I := by
  simp [RSys.ext_iff, funext_iff]

@[simp] lemma dual_trivialSys :
    (trivialSys K I n).dual = trivialSys K I n := by
  simp [RSys.ext_iff, funext_iff]

/-! ## The reindexing morphism -/

open MatrixApprox

end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Systems
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers_1 _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path systems

Path comparisons commute with restriction and algebraic pushforward;
they assemble into systems generated by the special case of covers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Matrix Groups Drive

variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {ι : Type} [DecidableEq ι] [Fintype ι] {A : Type} [CommRing A] [Algebra K A] {α : Type}

namespace PathFrame

open scoped TensorProduct
open KaehlerDifferential

def baseChange (F : PathFrame K A α) (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    PathFrame L (L ⊗[K] A) α :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { x := Sol.extendTensor (σ := .id L) (F.x.extend (algebraMap K L))
    y := Sol.extendTensor (σ := .id L) (F.y.extend (algebraMap K L))
    b := F.b.comapHomeo (Sol.tensorHomeomorph (σ := algebraMap L ℂ) (R := K) (A := A))
    ω := _
    basis := F.basis.tensor L }

open Series

end PathFrame

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_CarrierSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polygonal paths and carriers

`Link` presents polygonal paths (at the level of path classes) with
constraints on interior vertices and edges. One may also use
`polygon` applied to a vector of vertices.

`Carrier` is an alphabet of generators for the fundamental group
of a punctured line, with cardinality estimate, convex radius
property (every edge, using fixed spokes, closes up to an element
of the alphabet), and simple polygonal representatives.

`CarrierClaim` states existence; proof in `Localization.Carrier`.
Includes corollaries for short paths, finite and with cardinality bound.
-/

noncomputable section

open Set Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ}
variable {x y z : U A} {p : πpath x y} {n m : ℕ}

/-- Polygon (`direct` paths) with an edge condition `E` and an
interior vertex condition `V`. -/
inductive Link (V : U A → Prop) (E : U A → U A → Prop) {x : U A} :
    ℕ → {y : U A} → πpath x y → Prop where
| refl : Link V E 0 (.refl x)
| step {n : ℕ} {y z : U A} {p : πpath x y} (hp : Link V E n p)
    (hy : 0 < n → V y) (e : E y z) :
    Link V E (n + 1) (p.trans (direct y z))

/-! ## Words -/

/-! ## Rebasing -/

/-! ## Carrier -/

/-- Vertex is either the designated basepoint or a grid point. -/
def Vertex (R : ℝ) (b x : U A) : Prop :=
  x = b ∨ GridPoint ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊ x

/-- Bounded alphabet and choice of spokes. -/
structure Carrier (R : ℝ) (b : U A) where
  geometry : Geometry A R
  base : InCore R b
  letters : Finset (πpath b b)
  card_letters : (letters.card : ℝ) ≤ R ^ 2000
  letter_grid {p : πpath b b} : p ∈ letters → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ p
  symm_mem {p : πpath b b} : p ∈ letters → p.symm ∈ letters
  spoke : ∀ y, πpath b y
  spoke_grid {y : U A} : InCore R y → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ (spoke y)
  spoke_base : spoke b = .refl b
  edge {S : ℝ} {x y : U A} : Edge S x y → rebase spoke (direct x y) ∈ letters

/-- Existence of carriers for geometry parameters `R` and basepoints
in the core. -/
class CarrierClaim : Prop where
  carrier {A : Finset ℂ} {R : ℝ} {b : U A} :
    Geometry A R → InCore R b → Nonempty (Carrier R b)

variable {R S : ℝ}

namespace Carrier

variable {b : U A} (C : Carrier R b)

@[simp] lemma rebase_loop (p : πpath b b) : rebase C.spoke p = p := by
  simp [rebase, C.spoke_base]

end Carrier

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Weight
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holomorphic weights for localization

* The base is an open Ω in the punctured plane, containing the core
  with a little margin. We also omit two auxiliary points.
* Construct a holomorphic weight on the projecting disc, delta on the
  fibre of x. Key factors are the inverse derivative and the slope
  based at the origin.
* The weight is summable over fibres, even with an exponential cost
  in disc distance. We give estimates showing polynomial growth and
  decay near punctures (assuming enough room in Ω).

This construction is for all three modes (trimmed quantitative
localization, moderate variant, and sheet separation).
-/

open Filter Metric Set
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare

open Disc

variable {A : Finset ℂ} {R : ℝ}

/-! ## Auxiliary punctures -/

/-! ## Setup -/

/-- Region suitable for the weights. -/
structure Region (A : Finset ℂ) (R : ℝ) (Ω : Set ℂ) : Prop where
  geo : Geometry A R
  open_target : IsOpen Ω
  sub : Ω ⊆ U (holes A R)
  margin {y : U A} : InCore R y → ball (y : ℂ) (1 / R^2) ⊆ Ω

variable {Ω : Set ℂ}

lemma Region.subU (h : Region A R Ω) : Ω ⊆ U A :=
  fun _ hz ha => h.sub hz (holes_sub _ _ ha)

/-- A choice of projecting disc. -/
structure Model (Ω : Set ℂ) (R : ℝ) (h : ℕ) (x : U A) where
  region : Region A R Ω
  four : 4 ≤ h
  core_x : InCore R x
  f : ℂ → ℂ
  cov : _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.Cover Ω x D f

variable {x : U A} {h : ℕ}

/-! ## Scale factors -/

variable {y : ℂ} {Z δ : ℝ}

/-! ## Weights -/

namespace Model

variable (m : Model Ω R h x)

/-- Holomorphic weight on the disc. -/
@[expose] def weight (z : ℂ) : ℂ :=
  (ratio A R x (m.f z) ^ 20 * dslope m.f 0 z / deriv m.f z) ^ h

variable {z : ℂ}

/-! ## Mass estimates -/

/-- Absolute weight with room to charge a growth factor. -/
@[expose] def mass (z : ℂ) : ℝ :=
  ‖m.weight z‖ * Real.exp (depth z * h / 2)

variable {ρ : ℝ}

@[expose] def total (y : ℂ) : ℝ :=
  ∑' i : Fiber m.f y, m.mass i.z

lemma fiber_empty (hy : y ∉ Ω) : IsEmpty (Fiber m.f y) :=
  ⟨fun i => hy (i.over ▸ m.cov.maps i.mem)⟩

/-! ## Near-diagonal dominance -/

variable {s : ℂ → ℂ}

/-! ## Finite cutoff -/

lemma finite_cut (y : ℂ) (T : ℝ) :
    {i : Fiber m.f y | depth i.z ≤ T}.Finite := by
  by_cases hy : y ∈ Ω
  case neg =>
    have := m.fiber_empty hy
    exact toFinite _
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
  have sub' : closedBall 0 (1 - Real.exp (-T)) ⊆ D :=
    closedBall_subset_ball (by linarith [Real.exp_pos (-T)])
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    ((m.cov.diff.deriv open_D).continuousOn.mono sub')
  have summ := summable_of_sum_le (fun i => by positivity) (m.cov.packing hr sub)
  have ev : ∀ᶠ i : Fiber m.f y in cofinite, ¬ depth i.z ≤ T := by
    filter_upwards [summ.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by positivity : 0 < (r / max 1 C / 40)^2))]
      with i hi he
    have b := hC i.z (mem_closedBall_zero_iff.mpr (by
      linarith [exp_depth i.mem, Real.exp_le_exp.mpr (neg_le_neg he)]))
    have := norm_pos_iff.mpr (m.cov.deriv_ne_zero i.mem)
    apply not_le_of_gt hi
    gcongr
    exact b.trans (le_max_right ..)
  exact (mem_cofinite.mp ev).subset fun _ he hn => hn he

def cut (y : ℂ) (T : ℝ) : Finset (Fiber m.f y) :=
  (m.finite_cut y T).toFinset

end Model

end OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Trace
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Analyticity of the trace

For suitable continuations, evaluate them along the paths provided by
the projecting disc and sum with the localization weights. We give
growth and holomorphy statements for this pushforward. This already
gives two of the main claims: moderate localization and sheet separation.
-/

noncomputable section

open Set Filter Metric Path.Homotopic.Quotient
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model

open Disc

variable {A : Finset ℂ} {R : ℝ} {Ω : Set ℂ} {x : U A} {h : ℕ}
  (m : Model Ω R h x)

/-! ## Paths -/

abbrev pt {y : U A} (i : Fiber m.f y) : D := ⟨i.z, i.mem⟩

def discMap : C(D, U A) where
  toFun z := ⟨m.f z, m.region.subU (m.cov.maps z.prop)⟩
  continuous_toFun := m.cov.diff.continuousOn.domRestrict.subtype_mk _

variable {y w v : U A}

lemma pt_eq (i : Fiber m.f y) : y = m.discMap (m.pt i) := Subtype.ext i.over.symm

def link (i : Fiber m.f y) (j : Fiber m.f w) : πpath y w :=
  ((segPath (m.pt i) (m.pt j) (convex_D.segment_subset i.mem j.mem)).map
    m.discMap).cast (m.pt_eq i) (m.pt_eq j)

@[expose] def origin : Fiber m.f x :=
  ⟨0, zero_D, m.cov.base⟩

def path (i : Fiber m.f y) : πpath x y :=
  m.link m.origin i

/-! ## Fibre sum and bounds -/

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]

/-- Single term at a point above y. -/
@[expose] def term (q : πpath x y → M) (i : Fiber m.f y) : M :=
  m.weight i.z • q (m.path i)

/-- Trace with given data on a single fibre. -/
@[expose] def fiberSum (q : πpath x y → M) : M :=
  ∑' i, m.term q i

variable {q : πpath x y → M} {C : ℝ}

/-- Growth for convergence of the fibre sum. -/
@[expose] def Growth (q : πpath x y → M) (C : ℝ) : Prop :=
  ∀ i, ‖q (m.path i)‖ ≤ Real.exp (depth i.z * h / 2) * C

/-! ## Analytic trace -/

open Classical in
/-- Trace, extended by zero to the punctures. -/
def push (q : ∀ y, πpath x y → M) (z : ℂ) : M :=
  if h : z ∈ U A then m.fiberSum (q ⟨z,h⟩) else 0

variable {u : ∀ y, πpath x y → M}

/-- Analytic continuation on the set V. -/
@[expose] def Continues (u : ∀ y, πpath x y → M) (V : Set ℂ) : Prop :=
  ∀ (y : U A), (y : ℂ) ∈ V → ∀ p : πpath x y,
    AnalyticAt ℂ (fun z => u _ (p.trans (direct y (toU A z)))) (y : ℂ)

/-! ## Untrimmed region -/

end OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Patching
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Patching curves by a pair of projections

A pair of principal opens covering the curve can be chosen via projections,
i.e., each is given as a cover of a punctured line. We give an explicit
equalizer diagram for functions and forms and package overlap algebras for
convenient use avoiding instance diamonds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

namespace Projection

open TensorProduct

namespace Pair

variable (T : Pair k A)

instance instSmoothCurveR : SmoothCurve k T.R := by
  have : Algebra.Etale T.P.B T.R :=
    .of_isLocalizationAway (algebraMap A T.P.B T.Q.s)
  exact SmoothCurve.of_etale k T.P.B _

open Submonoid

end Pair
end Projection

open TensorProduct

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalExists
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Existence of matched paths

Profinite path transport constraints into finite fibers are clopen.
By compactness, to find a profinite path satisfying a tensor-stable
family of constraints, it suffices to check that each pair of points
to match is joined. For curves (`CurveComponents`) this in turn can
be tested on geometric idempotents.

In particular we prove existence of Galois conjugate profinite paths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct Set Filter Topology

/-! ## Points on tensor products -/

namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}

namespace FinEt

instance instSmoothCurveCarrier [SmoothCurve k A] (B : FinEt k A) : SmoothCurve k B :=
  SmoothCurve.of_etale k A B

end FinEt

/-! ## Testing components -/

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Et_EtO
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Schemes, charts and the structure sheaf on the étale site

* Morphisms from the strict localizations glue uniquely to a morphism
  of schemes provided they are étale locally represented by such.
* Charts on the small étale site are sheaves (subcanonicity).
* Ring sheaf `EtO X` with stalks the strict henselizations
  and sections identified with the usual global sections functor.
-/

section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open OverPoint

variable {X Y Z : Scheme.{0}}

namespace EtO

@[reducible] instance instModuleOStalk (M : ModSh (EtO X)) (x : X.GeomPt) : Module x.O (M x) := M.instModule x

instance instHasSMulOStalkEtOSheetsSheets (M : ModSh (EtO X)) : (EtOSheets X).HasSMul M.sheets := ⟨fun _ _ _ => M.good_smul⟩

instance instHasSMulOEtOSheets : (EtOSheets X).HasSMul (EtOSheets X) := ⟨fun _ _ _ => (EtO X).good_mul⟩

end EtO

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_FiniteLabels
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic covers attached to finite path labels

Realize two fiber systems via arithmetic monodromy, extending labels
to all points and embeddings. This part does not require degree estimates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.FiniteLabels

open Set Function Topology Matrix
open ArithmeticBridge Series

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {ι ι' ι'' : k →+* ℂ}

structure Arrow (x : Sol ι A) (y : Sol ι' A) where
  σ : Gal(ℂ/ℚ)
  mid : Sol ι' A
  conj : Sol.Conj σ x mid
  p : ProPath mid y

variable {x : Sol ι A} {y : Sol ι' A} {z : Sol ι'' A}

def Arrow.act (f : Arrow x y) (B : FinEt k A) : B.Fiber x ≃ B.Fiber y :=
  (Sol.conj f.σ f.conj).trans (B.tr f.p)

variable {α : Type} [Finite α] [DecidableEq α]

abbrev GroupMat (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) :=
  GL (Word α n) (ZMod m)

variable (a : Sol (RingHom.id k) A) (n m : ℕ) [NeZero m]
    (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol ι' A) α)
    (b'' : PathBasis (Sol ι'' A) α)

def mat (f : Arrow x y) : GroupMat α n m :=
  labelGL (b'.proLabel (ZMod m) n f.p) *
    GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) x (a.extend ι') f.mid f.σ)

variable [SmoothCurve k A] [ProGalois]

def thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) : Arrow x z :=
  ⟨_, w, f.conj.trans hw, (ProPath.gal g.σ hw g.conj f.p).trans g.p⟩

variable [NumberField k]

def loop (g : Pair x) : Arrow x x := ⟨g.σ, x, g.fix, g.p⟩

variable [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]

variable {X J : Type}

def Stable (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X) : Prop :=
  ∀ {ι ι'} (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol ι' A) α)
    {x : Sol ι A} {y : Sol ι' A} (f : Arrow x y) (j : J),
    r (mat a n m b b' f) (i j) ∈ range i

structure FrameTag (a : Sol (RingHom.id k) A)
    (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] (B : FinEt k A) where
  label {s} (c : PathBasis (Sol s A) α) (x : Sol s A) : B.Fiber x ≃ GroupMat α n m
  rule {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
      {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u) :
    label b' y (f.act B u) = mat a n m b b' f * label b x u

omit [NumberField k] [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]

-- In particular recover both requested transport rules separately.

namespace FrameTag

variable {a n m} {B : FinEt k A}
    (T : FrameTag a α n m B)

def tag (u : Sol ι B) : GroupMat α n m :=
  T.label b (B.proj ι u) (B.fiberEquiv _ ⟨u, rfl⟩)

end FrameTag

end OAI.NumberTheory.Transcendence.Curves.FiniteLabels
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_TopRealize
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOStalkEtOSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realizing path actions on good spaces

* `FrameAtlas` constructs local systems by frames with compatible transitions.
  Also useful as a way to construct path actions (e.g., freely assigning
  transitions on overlap bands for a bipartite nerve).
* For strongly locally contractible spaces, all path actions are realized
  by covering spaces and sheaves.
* The path groupoid of the site of a space. Image of ordinary paths dense
  (locally path connected), and identification with profinite completed paths
  (strongly locally contractible).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function Set

namespace Curves

universe u

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X} {F : X → Type u} {F' : X → Type*}

namespace PathAction

def iso_ofSheaf {f : TopSheets F} (h : f.IsLocal) :
    (ofSheaf h).Iso (Covering.action h.covering) where
  e := Sheets.Total.fiberEquiv f
  commutes p a := (h.tr_eq p a).symm

end PathAction

namespace FrameAtlas

variable {I : Type*} (A : FrameAtlas F I)

def basis : Sheets.Basis (S := TopSite X) F where
  Basic {U} s := ∃ (i : I) (v : A.label i) (h : U ≤ A.patchOpen i),
    s = fun x hx => A.val i x (h hx.down) v
  res f := by
    rintro _ ⟨i, v, h, rfl⟩
    exact ⟨i, v, f.le.trans h, rfl⟩
  exists_basic {x} f := by
    obtain ⟨i, h⟩ := A.covers x
    obtain ⟨v, rfl⟩ := (A.val i x h).surjective f
    exact ⟨A.patchOpen i, ⟨h⟩, _, ⟨i, v, le_rfl, rfl⟩, rfl⟩
  local_eq {U} := by
    rintro _ _ ⟨i, v, h, rfl⟩ ⟨j, w, k, rfl⟩ x hx e
    obtain ⟨V, hV, p⟩ := TopSite.exists_open_forall (A.compat i j v w x _ _ e)
    exact ⟨U ⊓ V, ⟨hx.down, hV⟩, inf_le_left.hom, rfl,
      fun y hy => p y hy.down.2 _ _⟩

/-- Local system given by compatible frames. -/
def sheaf : TopSheets F := A.basis.generate

def frame (i : I) : A.sheaf.Frame (A.patchOpen i) (A.label i) where
  equiv x h := A.val i x h.down
  good v := A.basis.good ⟨i, v, le_rfl, rfl⟩

theorem isLocal : A.sheaf.IsLocal := .of_frames (fun x => by
  obtain ⟨i, h⟩ := A.covers x
  exact ⟨A.patchOpen i, ⟨h⟩, _, ⟨A.frame i⟩⟩)

def action : PathAction F := .ofSheaf A.isLocal

end FrameAtlas

namespace PathAction
variable (T : PathAction F)

def Trivializes (s : Set X) (x : X) (e : ∀ y ∈ s, F x ≃ F y) : Prop :=
  ∀ y z (p : Path y z) (hp : range p ⊆ s) a,
    T.act (.mk p) (e y (hp p.source_mem_range) a) = e z (hp p.target_mem_range) a

def LocallyTrivial : Prop :=
  ∀ x, ∃ s, IsOpen s ∧ x ∈ s ∧ ∃ e, T.Trivializes s x e

end PathAction

/-! ## Profinite paths -/

end Curves

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Riemann
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Riemann existence on smooth affine curves

Over algebraically closed k with an embedding in ℂ. The input here is
Riemann existence on punctured lines. We descend from principal opens
finite étale over punctured lines. For essential surjectivity we form
the ring of global functions on the topological space with algebraic
charts, checking localization using full faithfulness.
-/

section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {s : k →+* ℂ}
  {L : Line k}

variable {Y : Type} [TopologicalSpace Y]

namespace Riemann

def locus (p : Y → Sol s A) (a : A) := {y | p y a ≠ 0}

/-- Algebraization on a principal open. -/
structure Chart (p : Y → Sol s A) where
  P : Projection k A
  E : FinEt k P.B
  e : Sol s E ≃ₜ locus p P.s
  comm (x : Sol s E) : p (e x) = (E.proj s x).restrict A

variable {p : Y → Sol s A}

namespace Chart

variable (C D : Chart p)

abbrev pullA : A →+* C.E :=
  (algebraMap C.P.B C.E).comp (algebraMap A C.P.B)

omit [TopologicalSpace Y] in
def base (p : Y → Sol s A) : A →+* (Y → ℂ) :=
  RingHom.pi (fun y => (p y).toRingHom)

def reg : Subring (Y → ℂ) where
  carrier := {u | ∃ b, ∀ x, u (C.e x) = x b}
  zero_mem' := ⟨0, fun x => (map_zero x).symm⟩
  one_mem' := ⟨1, fun x => (map_one x).symm⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b, fun x => by rw [Pi.add_apply, h, h', map_add]⟩
  neg_mem' := fun ⟨a, h⟩ => ⟨-a, fun x => by rw [Pi.neg_apply, h, map_neg]⟩
  mul_mem' := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a * b, fun x => by rw [Pi.mul_apply, h, h', map_mul]⟩

variable {R : Type} [CommRing R] [Algebra A R] [Algebra k R]

/-- A global algebra of functions and its evaluation. -/
structure Model (q : Y → Sol s R) : Prop where
  comm (y a) : q y (algebraMap A R a) = p y a
  sep {r r'} : (∀ y, q y r = q y r') → r = r'
  funs : range (fun r y => q y r) = ((C.reg ⊓ D.reg : Subring (Y → ℂ)) : Set (Y → ℂ))

end Chart
end Riemann

open Riemann

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_SplitDiagonal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Split covers and sections on the diagonal

* `Cover.Splits.of_fiber`: testing splitting at one fiber.
* `Cover.Splits.casimir`: the family is orthogonal in trace coordinates.
* `RCost.Short.diag`: diagonal pullback on the tensor product of sections.
* The diagonal image contains all multiples of the puncture polynomial of
  a given growth (using bounds on the dual frame).

The exactness in term two of the resulting piece of Koszul complex
will instead follow from bounded division later.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Module Function
open scoped TensorProduct

variable {k : Type} [Field k] {L : Line k} {A T : Cover L}

namespace RCost.Short
open Polynomial

/-!
## Twist conventions

D = total puncture degree counting multiplicity (+1 infinity).
B = 2D is stable even after subtracting that degree.
-/

abbrev D (L : Line k) : ℕ := L.d.natDegree + 1
abbrev B (L : Line k) : ℕ := D L + D L
abbrev pred (L : Line k) : ℕ := D L + L.d.natDegree
abbrev top (L : Line k) : ℕ := B L + B L
abbrev mid (L : Line k) : ℕ := B L + D L

abbrev TW (A T : Cover L) (b : ℕ) := A.W b ⊗[k] T.W b

section Mult
variable (A) {m n : ℕ}

def mulPunct (h : m + D L ≤ n) : A.W m →ₗ[k] A.W n :=
  (LinearMap.mulLeft k (punct A)).restrict fun _ hx =>
    A.W_mono (show (D L : ℤ) + (m : ℤ) ≤ n by omega)
      (Cover.mul_mem_W (A.polynomial_mem_W (by intro; dsimp [D]; omega)) hx)

@[simp] theorem mulPunct_apply (h : m + D L ≤ n) (x : A.W m) :
    (mulPunct A h x).val = punct A * x.val := rfl

abbrev mulLow : A.W (D L) →ₗ[k] A.W (B L) := mulPunct A le_rfl

abbrev mulHigh : A.W (mid L) →ₗ[k] A.W (top L) :=
  mulPunct A (by unfold mid top B; omega)

abbrev H := (A.W (B L)) ⧸ LinearMap.range (mulLow A)
abbrev toH : A.W (B L) →ₗ[k] H A := Submodule.mkQ _

/-- Centered variable. -/
abbrev centered (c : k) : A := A.t - algebraMap k A c

theorem centered_mem (c : k) : centered A c ∈ A.W 1 :=
  (A.W _).sub_mem A.t_mem_W (by
    simpa [Algebra.smul_def] using (A.W 1).smul_mem c
      (A.W_mono (show (0:ℤ) ≤ 1 by decide) A.one_mem_W))

theorem centered_pow_mem (c : k) (j : ℕ) : centered A c ^ j ∈ A.W j := by
  induction j with
  | zero => simpa using A.one_mem_W
  | succ _ ih => simpa [pow_succ] using Cover.mul_mem_W ih (centered_mem A c)

def shift (c : k) (j : ℕ) (h : m + j ≤ n) : A.W m →ₗ[k] A.W n :=
  (LinearMap.mulLeft k (centered A c ^ j)).restrict fun _ hx =>
    A.W_mono (show (j:ℤ) + m ≤ n by omega) (Cover.mul_mem_W (centered_pow_mem ..) hx)

@[simp] theorem shift_apply (c : k) (j : ℕ) (h : m + j ≤ n) (x : A.W m) :
    (shift A c j h x).val = centered A c ^ j * x.val := rfl

abbrev raise (c : k) (b : ℕ) : A.W b →ₗ[k] A.W (b+1 : ℕ) :=
  shift A c 1 le_rfl

abbrev up (b : ℕ) : A.W b →ₗ[k] A.W (b+1 : ℕ) :=
  Submodule.inclusion (A.W_mono (by omega))

@[simp] theorem up_apply (b : ℕ) (x : A.W b) : (up A b x).val = x.val := rfl

variable (T)

-- Synthesizing additive groups of linear maps of tensors of submodules
set_option maxSynthPendingDepth 4

/-- Multiplication by the difference s−t. -/
def diff (c : k) (b : ℕ) : TW A T b →ₗ[k] TW A T (b+1) :=
  TensorProduct.map (raise A c b) (up T b) - TensorProduct.map (up A b) (raise T c b)

end Mult

section Diagonal
variable {I : Type} (f : I → A →ₐ[L.R] T)

def diag (b : ℕ) : TW A T b →ₗ[k] (I → T.W (b+b : ℕ)) :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun x y i => ⟨f i x * y, by
      rw [Nat.cast_add]
      exact Cover.mul_mem_W (Cover.map_mem_W (f i) x.property) y.property⟩)
    (by intros; ext; simp [add_mul])
    (fun r x y => funext fun i => Subtype.ext <| by
      change f i (r • x.val) * y.val = r • _
      rw [show f i (r • x.val) = _ from map_smul ((f i).restrictScalars k) r x.val]
      exact smul_mul_assoc ..)
    (by intros; ext; simp [mul_add])
    (fun r x y => funext fun i => Subtype.ext <| mul_smul_comm ..))

abbrev Image := LinearMap.range (diag f (B L))
abbrev onto : TW A T (B L) →ₗ[k] Image f := LinearMap.rangeRestrict _

/-- The two local-algebra bounds on an adapted frame used in the height argument. -/
structure GoodFrame {S : Type} (F : A.Frame S) : Prop where
  weight (s) : F.wt s ≤ D L
  dual (s) : punct A * A.traceDual F.toBasis s ∈ A.W ((D L:ℤ) - F.wt s)

def Contains : Prop := ∀ y : I → T.W (mid L), (fun i => mulHigh T (y i)) ∈ Image f

set_option maxSynthPendingDepth 6

namespace Contains
variable {f} (hc : Contains f)

def bulk : (I → T.W (mid L)) →ₗ[k] Image f :=
  (LinearMap.pi fun i => (mulHigh T).comp (LinearMap.proj i)).codRestrict _ hc

abbrev Edge := Image f ⧸ LinearMap.range hc.bulk
abbrev toEdge : Image f →ₗ[k] hc.Edge := Submodule.mkQ _

end Contains
end Diagonal

/-! ## Dimension bounds -/

/-- Prop wrapper used to get finite dimensionality automatically. -/
class Frameable (A : Cover L) : Prop where
  exists_good : ∃ F : A.Frame (Fin A.deg), GoodFrame F

abbrev twistCap (L : Line k) := 8 * D L
abbrev cap (A : Cover L) := twistCap L * A.deg

end RCost.Short
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_SheetBounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic splitting bounds for finite sheets

The arithmetic action on one fiber suffices to produce a splitting cover.
For frames its order is bounded by a wreath product; for path vectors by
the order of a general linear group.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.FiniteLabels

open ArithmeticBridge Function Series

variable {k : Type} [Field k] {ι : k →+* ℂ} {L : Line k}

def coverOf (B : FinEt k L.R) : Cover L := by
  letI := Algebra.compHom B (algebraMap (Polynomial k) L.R)
  exact { carrier := B, towerPoly := .of_algebraMap_eq fun _ => rfl }

section Split

variable (x : Sol ι L.R)

abbrev F (E : Cover L) := E.asFinEt.Fiber x

local instance finiteF (E : Cover L) : Finite (F x E) :=
  Finite.of_equiv _ (E.fiberOfSol x).symm

abbrev action (E : Cover L) : Γ x →* Equiv.Perm (F x E) :=
  perm x E.asFinEt

end Split

attribute [local instance] finiteF

end OAI.NumberTheory.Transcendence.Curves.FiniteLabels
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_DetCost
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Arith

/-- Absolute jet window height. `n+1 ≤ l` jets of sections of twist n. -/
def jetCost {L : Line qbar} (A : Cover L) (c : qbar) (n l : ℕ) : ℝ :=
  Gauge.cost (P := Emb qbar) (fun v (x : A.W n) => Gauge.sup v (A.jets c l x))

class DetCost : Prop where
  spec (L : Line qbar) (c : qbar) (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ A T : Cover L, A.SplitBy T → T.Regular →
    ∀ n : ℕ, L.d.natDegree + 1 ≤ n → n ≤ 4 * (L.d.natDegree + 1) →
    ∀ l : ℕ, n + 1 ≤ l → l ≤ 4 * (L.d.natDegree + 1) + 2 →
    jetCost A c n l ≤ C * A.deg * Real.log (A.deg + T.deg + 2)

end RCost
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_LocalJet
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Annihilator of a window of section jets

The annihilator of the window W_{m−1}, jets through m, under the
"residue pairing" (coefficient of degree m) can be described explicitly.
It consists of jets of sections of the dual normalization of twist 0,
identified by trace. These dual sections need not lie in the normalization,
but after multiplication by the boundary polynomial they do.

As a consequence, given f in W_{m+j−1}, its jet tail (j through j+m),
modulo that window, can be expressed from its first j jets using
the above dual sections.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover PowerSeries
open scoped Polynomial

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}

abbrev D (L : Line k) := L.d.natDegree + 1
abbrev Sheet (A : Cover L) (c : k) := A.Fiber (.id k) c
abbrev J (A : Cover L) (c : k) (l : ℕ) := Sheet A c × Fin l
abbrev Ordinary (A : Cover L) (c : k) :=
  A.IsSplitting (fun p : Sheet A c => p)

/-- Frame bounds, including location of the dual. -/
def Framed (A : Cover L) : Prop :=
  ∃ F : A.Frame (Fin A.deg), (∀ i, F.wt i ≤ D L) ∧
    ∀ i, L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i : ℤ))


def jet (p : Sheet A c) (i : ℕ) : A →ₗ[k] k where
  toFun f := coeff i (A.taylor p.val f)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [taylor_smul]

def tail (c : k) (l j : ℕ) (f : A) : J A c l → k :=
  fun i => jet i.1 (j + i.2.val) f

/-- Dual-normalization sections, with the clearing property isolated. -/
structure Witness (g : A) : Prop where
  clear : L.d • g ∈ A.W (D L)
  test {f : A} {n : ℤ} (hf : f ∈ A.W n) :
    Algebra.trace L.R A (f * g) ∈ L.Bdd n

/-- The reversed jet row, acting on the window. -/
def row (c : k) (m : ℕ) (g : A) : J A c (m+1) → k :=
  fun i => jet i.1 (m-i.2.val) g

end RCost
end OAI.NumberTheory.Transcendence.Curves

/-!
## A local loss budget and growth of a dual jet window
-/

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost

open Cover PowerSeries

variable {k : Type} [Field k]

variable {α : AbsoluteValue k ℝ} {N : ℕ} {r M : ℝ}

variable {l : ℕ}

variable {L : Line k} {A : Cover L} {c : k} {f : A}

def ShortJet (α : AbsoluteValue k ℝ) (c : k) (l : ℕ) (f : A) (M : ℝ) : Prop :=
  ∀ p : Sheet A c, ∀ i, i < l → α (jet p i f) ≤ M

/-- Normalized Taylor series at c of the boundary polynomial. -/
def boundary (L : Line k) (c a : k) : k⟦X⟧ :=
  C a * (Polynomial.taylor c L.d : k⟦X⟧)

structure Boundary (α : AbsoluteValue k ℝ) (L : Line k) (c a : k) (l : ℕ)
    (r : ℝ) : Prop where
  unit : IsUnit (boundary L c a)
  short : ShortPS α l (boundary L c a) r
  inv : ShortPS α l (boundary L c a)⁻¹ r

/-- Hypotheses for the local jet arguments to length l. -/
structure Local (α : AbsoluteValue k ℝ) (A : Cover L) (c : k)
    (l : ℕ) (r : ℝ) : Prop where
  ord : Ordinary A c
  frame : Framed A
  carry : Carry α (l*(A.deg+1)) r
  boundary : ∃ a, Boundary α L c a l r
  grow {n : ℕ} (hn : n < l) {f : A} (hf : f ∈ A.W n) {M : ℝ}
    (hM : 0 ≤ M) (hs : ShortJet α c (n+1) f M) :
    ShortJet α c l f (r*M)

end RCost
end OAI.NumberTheory.Transcendence.Curves

/-!
## Boundary Taylor bounds on puncture-free disks
-/

/-!
## Retractions and lifts
-/

namespace OAI.NumberTheory.Transcendence.Curves.RCost

open Cover
open scoped Classical

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}

/-- Window map. -/
abbrev window (A : Cover L) (c : k) (m : ℕ) :
    A.W (m-1 : ℤ) →ₗ[k] (J A c (m+1) → k) :=
  A.Wjets (m-1 : ℤ) c (m+1)

end OAI.NumberTheory.Transcendence.Curves.RCost
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_Division
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Division estimate on the diagonal

Take a tensor of sections (twist m in each variable) with small diagonal.
The jets z(i,j) then have small anti-diagonal sums.
Formally dividing by s−t in opposite directions gives candidate quotient jets;
these differ by the small diagonal. Moreover the columns of the first candidate
are close to the (m−1)-window in the column variable by the tail estimate;
dually for rows of the second. Using bounded projections, the candidate jets are
thus close to jets of a genuine tensor of lower twist.

No multiplication of losses per sheet. This local bounded-division lemma
will be used for strictness in a determinant calculation.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace RCost.Short

open Cover
open scoped TensorProduct

-- For linear maps out of tensor products of submodules.
set_option maxSynthPendingDepth 6

variable {k : Type} [Field k] {L : Line k} {A T : Cover L} {c : k} {b : ℕ}

/-- Column contraction at a fixed jet on T. -/
def column (A : Cover L) (b : ℕ) (q : Sheet T c) (j : ℕ) :
    TW A T b →ₗ[k] A.W b :=
  (TensorProduct.rid k _).toLinearMap.comp <|
    TensorProduct.map LinearMap.id ((jet q j).comp (T.W b).subtype)

/-- The (i,j) jet. -/
def bi (p : Sheet A c) (q : Sheet T c) (i j : ℕ) :
    TW A T b →ₗ[k] k :=
  (jet p i).comp ((A.W b).subtype.comp (column A b q j))


section

variable (p : Sheet A c) (q : Sheet T c)

def flip (z : TW A T b) : TW T A b :=
  TensorProduct.comm k _ _ z

/-- Diagonal jet. -/
def db (z : TW A T b) (n : ℕ) : k :=
  ∑ j ∈ Finset.range (n+1), bi p q (n-j) j z

/-- Partial anti-diagonal sum; the would-be quotient jet. -/
def part (z : TW A T b) (i j : ℕ) : k :=
  ∑ v ∈ Finset.range (j+1), bi p q (i+j+1-v) v z

/-- A column-combination with enough vanishing (or smallness). -/
def stack (z : TW A T b) (j : ℕ) : A :=
  ∑ v ∈ Finset.range (j+1), centered A c ^ v * (column A b q v z : A)

end

section Diagonal
variable {I : Type} (f : I → A →ₐ[L.R] T)

variable {f} {α : AbsoluteValue k ℝ} {l : ℕ} {M : ℝ}

def DiagSmall (α : AbsoluteValue k ℝ) (c : k) (l : ℕ) (z : TW A T b) (M : ℝ) : Prop :=
  ∀ (p : Sheet A c) (q : Sheet T c) n, n < l → α (db p q z n) ≤ M

end Diagonal

abbrev testLow (A : Cover L) (c : k) (b : ℕ) :=
  A.Wjets b c (b+1+1)

section Estimate
variable {α : AbsoluteValue k ℝ} {l : ℕ} {r M : ℝ}

def table (z : TW A T b) (p : J A c (b+1)) (q : J T c (b+1)) :=
  part p.1 q.1 z p.2 q.2

open scoped Classical

def byRows (p : Retraction α (testLow A c b)) (x : J A c (b+1+1) → T.W b) : TW A T b :=
  letI : DecidableEq (J A c (b+1+1)) := fun _ _ => Classical.propDecidable _
  ∑ i, p.back (Pi.single i 1) ⊗ₜ x i

end Estimate

/-!
## Local gauges

Three exact sequences will be used:
* evaluation to jets; the kernel is a shifted lower twist;
* division by the puncture polynomial, giving the boundary space H;
* the diagonal sequence itself.
The following lemmas give all local bounds on these sequences.
All losses are expressed as powers of a common r.
-/

open Arith.Gauge

variable {P : Type} [System P k]

/-- Window length needed locally. -/
abbrev len (L : Line k) := top L + 2

/-- Local conditions at a place, with enough budget to absorb dimensions. -/
structure Station (v : P) (A : Cover L) (c : k) (r : ℝ) : Prop
    extends Local (abv v) A c (len L) r where
  bdry : Boundary (abv v) L c 1 (len L) r
  size : ∀ m : ℕ, m ≤ twistCap L * (A.deg + 1) →
    Real.exp (arch v (Real.log m)) ≤ r

def jetGauge (A : Cover L) (c : k) (n l : ℕ) (v : P) : A.W n → ℝ :=
  test v (A.Wjets n c l)

abbrev gw (A : Cover L) (c : k) (n : ℕ) (v : P) :=
  jetGauge A c n (n+1) v

abbrev gtw (A T : Cover L) (c : k) (n : ℕ) (v : P) : TW A T n → ℝ :=
  tensor v (gw A c n v) (gw T c n v)

abbrev gh (A : Cover L) (c : k) (v : P) : H A → ℝ :=
  quotient (gw A c (B L) v) (toH A)

variable {I : Type}

def gi (f : I → A →ₐ[L.R] T) (c : k) (v : P) (z : Image f) : ℝ :=
  copies (gw T c (top L) v) z.val

variable {f : I → A →ₐ[L.R] T}

abbrev Contains.ge (hc : Contains f) (c : k) (v : P) : hc.Edge → ℝ :=
  quotient (gi f c v) hc.toEdge

end RCost.Short
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_QC_BaseChange
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semilinear scalar extension

`OAI.NumberTheory.Transcendence.IsBC σ f`: the module map `f` (even just given as a function)
exhibits base change along the ring hom `σ`.

This is a thin wrapper around the usual `IsBaseChange` condition, to ease
work with *varying* ring maps (e.g., to target stalks, different embeddings
of a number field, etc.). There is no need for an `Algebra` instance, nor
an action of the smaller ring on the target. Compositions, extensionality,
lifts, etc., work without mentioning tensor products or restricted scalars.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct

universe u v w

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]

namespace IsBC

variable {σ : R →+* S} {f : M → N}

theorem tensor (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] :
    IsBC (algebraMap R S) (TensorProduct.mk R S M 1) :=
  (TensorProduct.isBaseChange R M S).isBC

end IsBC

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_Height
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo _root_.OAI.NumberTheory.Transcendence.apply_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short-twist height estimate

Proof of `DetCost` from `Cover.WindowKit`. Also assembly step for `Cover.LiftKit`
from `Cover.SpectralKit`, now that we have global frames.

This is an alternate implementation of Paper 1's adelic covolume-difference
argument (§R). It needs only elementary exact-sequence bounds for gauges,
and windows of fixed length depending on the puncture polynomial (not on the
cover). See `Division` etc for the local estimates. Proof sketch (ignoring errors):

* A a cover, T a regular splitting cover; W = spaces of sections,
  D = deg(d) + 1, B = 2D. Cost on W(n) is computed with n+1 jets.
  For short twists n ≥ D, cost on W(n) of A is independent of n,
  by adding these jets through the ordinary evaluation sequence.
  Call this cost a. Similarly t for T.
* W(B) modulo d·W(D), for A or T, is the boundary space H. It has cost ≤0 by
  the resulting exact sequence. Also it satisfies detection (so all subspaces have
  nonnegative cost): use leading Puiseux coefficients.
* Now pull W(B) ⊗ W(B) (for A, T respectively) back along the diagonal on the
  line. Target is deg(A) copies of W(2B) for T. Image contains the bulk subspace
  of multiples of d, of total cost deg(A)·t. The leftover edge space has cost ≤0
  by descent to a quotient of H ⊗ H (using detection). Thus the image's cost
  is at most deg(A)·t.
* By bounded division, the difference of costs of W(B)⊗W(B) and W(B−1)⊗W(B−1)
  is bounded above by the cost of that image. But by tensor product formulas
  this difference is deg(A)·t + deg(T)·a. This implies a ≤ 0.
* Put back the errors: final upper bound O(deg(A) log(2+deg(A)+deg(T))).
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace RCost
open Cover

/-! ## Branch detection -/

namespace Short

open LaurentSeries Arith Arith.Gauge

variable {L : Line qbar} {A : Cover L} {c : qbar}

def threshold (L : Line qbar) (e : ℕ+) : Option qbar → ℤ
  | none => -(pred L : ℤ) * e
  | some z => Polynomial.rootMultiplicity z L.d * (e : ℤ)

variable {z : Option qbar} {e : ℕ+} {j : ℤ}

theorem order_mulLow (x : A.W (D L)) (p : A.Branch (.id _) z e) :
    HasOrder (p.val (mulLow A x)) (threshold L e z) := by
  rw [mulLow, mulPunct_apply]
  cases z with
  | none =>
    apply p.hasOrder_none
    refine A.W_mono (show (L.d.natDegree : ℤ) + D L ≤ pred L by unfold pred; omega)
      (mul_mem_W (A.polynomial_mem_W fun _ => le_rfl) x.property)
  | some z =>
    rw [map_mul, punct, IsScalarTower.algebraMap_apply (Polynomial qbar) L.R A,
      p.algebraMap_apply]
    simpa [threshold, Line.order_subst_some] using
      (hasOrder_order (L.subst (.id _) (some z) e (algebraMap _ L.R L.d))).mul
        (p.hasOrder_some x.property.1)

def testH (hj : j < threshold L e z) (p : A.Branch (.id _) z e) :
    H A →ₗ[qbar] qbar :=
  Submodule.liftQ _
    { toFun := fun x => (p.val x).coeff j
      map_add' := by intro x y; rw [Submodule.coe_add, map_add, HahnSeries.coeff_add]
      map_smul' := by
        intro r x
        rw [Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul, p.val.commutes]
        change (algebraMap _ _ r * p.val x).coeff j = _
        rw [← Algebra.smul_def, HahnSeries.coeff_smul, RingHom.id_apply] }
    (by
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (hasOrder_iff.mp (order_mulLow x p) j hj))

abbrev Place := Emb qbar

open Real

/-! ## Dimension and loss budgets -/

abbrev wide (A : Cover L) := twistCap L * (A.deg+1)

/-- The budget E can absorb arch losses up to dimension n. -/
structure Book (E : Place → ℝ) (n : ℕ) : Prop where
  light : Light E
  arch_le (v) : arch v (log (n+1)) ≤ E v

variable {E : Place → ℝ} {n : ℕ}

structure Deck (A : Cover L) (c : qbar) (E : Place → ℝ) : Prop
    extends Book E (cap A) where
  ord : Ordinary A c
  station (v) : Station v A c (exp (E v))
  detect : Detect (gh A c) E

/-- Joint budget of losses for two covers on the same line. -/
structure Joint (A T : Cover L) (c : qbar) (E : Place → ℝ) : Prop
    extends Book E (cap A * cap T) where
  lhs : Deck A c E
  rhs : Deck T c E

/-! ## Cost manipulation -/

open Module Function
open scoped TensorProduct

-- synthesis for tensor products of quotients etc.
set_option maxSynthPendingDepth 8

def err (E : Place → ℝ) (n : ℕ) := n * mean E

abbrev costOf {V : Type} [AddCommGroup V] [Module qbar V]
    (v : Place → V → ℝ) := cost v

/-! ## Cost transport in the twist, by ordinary evaluation -/

abbrev wc (A : Cover L) (c : qbar) (n : ℕ) := costOf (gw A c n)
abbrev base (A : Cover L) (c : qbar) := wc A c (D L)

/-! ## The boundary costs -/

namespace Joint

variable {T : Cover L} {f : Fin A.deg → A →ₐ[L.R] T}
variable (b : Joint A T c E)
include b

/-! ## The diagonal sequence and conclusion -/

def term (A T : Cover L) (c : qbar) (n : ℕ) :=
  rankOf (T.W n) * base A c + rankOf (A.W n) * base T c

end Joint

end Short
end RCost
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Height
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height calculus for arithmetic matrices

The logarithmic affine height of *all* entries in a family, characterized
as the minimum budget cost for adelic entry bounds.
All logs are natural logs.

* `MatHeight a A` for a family of matrices, `SmallHeight` for one.
* `matHeight_iff`, `smallHeight_iff` via `affineHeight`.
* `MatHeight.mul`, `.list_prod`, `.msteps`, `.restrict` etc.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Real (exp log)
open Matrix Arith Emb
open scoped Kronecker

variable {K X Y m n p q ι : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

variable {a b : ℝ}

theorem MatHeight.affineHeight_le {A : X → Matrix m n K} (h : MatHeight a A) :
    affineHeight (fun z : X × m × n => A z.1 z.2.1 z.2.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v z.1 z.2.1 z.2.2)

namespace MatHeight

variable {A B : X → Matrix m n K}

theorem mono (h : MatHeight a A) (hab : a ≤ b) : MatHeight b A :=
  let ⟨_, hf, h⟩ := h
  ⟨_, hf.mono hab, h⟩

theorem one [DecidableEq m] : MatHeight 0 (fun _ : X => (1 : Matrix m m K)) := by
  refine ⟨_, Budget.zero, fun v _ i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem mul [Fintype n] {B : X → Matrix n p K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log (Fintype.card n)) (fun x => A x * B x) := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, h'⟩ := h'
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_natCast_nonneg _)).add (hf.add hg), fun v x i j => ?_⟩
  exact v.abv_sum_le (fun k _ => v.abv_mul_le (h v x i k) (h' v x k j))

end MatHeight

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Engine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The path-drive engine

Small calculus to compose drive gates, allowing different stations en route.
We charge one fee per atom and per composition; a subroutine of total fee
`l` thus uses at most `l` precision units from the precision reserve.

Conventions: matrices act on columns; parameters in row/column order (in
particular, for two stations `y x`, the direction is from `x` to `y`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox Mobile.Layout

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n m p A : ℕ} {J : Type} [DecidableEq J] [Fintype J]
    (D : Deck K ι n)

variable {D}
    (ρ : AGL ι ℂ →* Matrix J J ℂ) (z y x : Station D) (V : Vertex K ι)

variable {ρ z y x V} {B : ℕ}

namespace Engine

variable {H : ℝ} (e : Engine V D ρ p A m H)

/-- A run pays `l` precision units. Joint arithmetic height over all inputs. -/
def Run (_e : Engine V D ρ p A m H) (l : ℕ) (y x : Station D) (w : Cube ι A → Cmd D) : Prop :=
  ∃ M : Cube ι A → Matrix (D.State m J) (D.State m J) qbar,
    (∀ a, Covariant y x (M a)) ∧
    MatHeight (l * H) M ∧
    (∀ a, MatSmall ((l : ℝ) * m) ((M a).map qbar.val)) ∧
    (∀ a, Near 0 ((l : ℝ) * m - (p : ℝ) * m)
      ((M a).map qbar.val) (aimed ρ y x m (w a))) ∧
    ∀ a {B : ℕ}, 2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
      ∃ L, Localized ρ y x B L ∧
        Near ((l : ℝ) * Fintype.card (D.State m J) / ((p : ℝ) * B))
          ((l : ℝ) * m - (p : ℝ) * B * m) ((M a).map qbar.val) L

lemma idle (x : Station D) : e.Run 0 x x (fun _ => 1) := by
  refine ⟨fun _ => 1, fun _ => .one _, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Nat.cast_zero, zero_mul]
  · exact MatHeight.one
  all_goals intro a; rw [Matrix.map_one _ (map_zero _) (map_one _)]
  · exact MatSmall.one
  · rw [aimed_one]
    exact Near.refl _ _
  · intro B _ _ _
    rw [zero_div]
    exact ⟨_, .one _ _ _, Near.refl _ _⟩

variable {e} {l r : ℕ}

lemma Run.mul {w v : Cube ι A → Cmd D}
    (h : e.Run l z y w) (h' : e.Run r y x v) :
    e.Run (l + r + 1) z x (fun a => w a * v a) := by
  obtain ⟨M, cm, hm, sm, rm, lm⟩ := h
  obtain ⟨N, cn, hn, sn, rn, ln⟩ := h'
  refine ⟨fun a => M a * N a, fun a => (cm a).mul (cn a), ?_, ?_, ?_, ?_⟩
  · exact (hm.mul hn).mono (by push_cast; linarith only [e.cost, e.dim])
  all_goals intro a; rw [Matrix.map_mul]
  · exact ((sm a).mul (sn a)).mono (by push_cast; linarith only [e.dim])
  · rw [← aimed_mul ρ z y x]
    exact ((rm a).mul_precision (rn a) (sm a) (sn a) (by positivity)).mono
      (by simp) (by push_cast; linarith only [e.dim])
  · intro B hb hba ha
    obtain ⟨L, hL, hL'⟩ := lm a hb hba ha
    obtain ⟨R, hR, hR'⟩ := ln a hb hba ha
    refine ⟨_, hL.mul hR, (hL'.mul_precision hR' (sm a) (sn a) (by positivity)).mono ?_ ?_⟩
    · rw [← add_div, ← add_mul]
      push_cast
      gcongr 2
      exact le_add_of_nonneg_right zero_le_one
    · push_cast
      linarith only [e.dim]

/-- We can run the shift by `u a` on input `a`. -/
def Shifts (e : Engine V D ρ p A m H) (l : ℕ) (u : Cube ι A → ι → ℤ) : Prop :=
  e.Run l (D.terminal V) (D.terminal V) (fun a => D.shift (u a))

end Engine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Deploy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The affine-frame deck

Store full affine frames mod `N`, a multiple of the observable modulus `n`.
Locations are measured with tiles furnished by the unitriangular tiling lemma.
We choose a dyadic family so widths fit simultaneously in the modulus at
all scales, while keeping polynomial bounds.

`Deploy` means we can execute a particular subroutine on such decks with
arbitrary precision reserve, under some scale and tile requirements; for
example, we will deploy path moves this way. If arbitrary translations can
be deployed, the vertex is ready.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive
namespace Affine

open Matrix

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c d m : ℕ}

/-- We can deploy a family of moves.

* `l` is the fee, which can affect how large a reserve `p` we will need.
* `c` is the constant for scale and tile requirements, depending on reserve.
* `t` is an additional threshold, needed only for qualitative results.

This form makes it easy to combine subroutines; in particular the constants
for any fixed finite list of moves can always be handled simultaneously.
-/
def Deploy (b : ι → ℕ) (Q : Prop) (y x : Vertex K ι) (w : Move ι) : Prop :=
  ∃ l : ℕ, ∀ p : ℕ, 1 ≤ p → ∃ c : ℕ, 2 ≤ c ∧
   ∀ {N A : ℕ} [NeZero N], 2 ≤ N → 2 ≤ A → ∃ t : ℕ, (Q → t = 0) ∧
    ∀ {J : Type} [DecidableEq J] [Fintype J] {ρ : AGL ι ℂ →* Matrix J J ℂ}
        {d m : ℕ} {H : ℝ},
      Scale N d A c m → t ≤ m → SmallRep d ρ → budget N d A c m ≤ H →
      ∀ {n : ℕ} (F : Plan K ι n N), Stable b p A c F.tiles →
      ∀ e : Engine F.base F.deck ρ p A m H,
        e.Run l (F.station y) (F.station x) (fun a => F.cmd (w a.1))

variable {b : ι → ℕ} {Q : Prop} {x y z : Vertex K ι}

lemma Deploy.one : Deploy b Q x x (fun _ => 1) := by
  refine ⟨0, fun p _ => ⟨2, le_rfl, ?_⟩⟩
  intro N A _ _ _
  refine ⟨0, fun _ => rfl, ?_⟩
  intro J _ _ ρ d m H _ _ _ _ n F _ e
  simpa only [map_one] using e.idle (F.station x)

lemma Deploy.mul {w v : Move ι}
    (hw : Deploy b Q z y w) (hv : Deploy b Q y x v) :
    Deploy b Q z x (fun a => w a * v a) := by
  obtain ⟨l, hl⟩ := hw
  obtain ⟨r, hr⟩ := hv
  refine ⟨l+r+1, fun p hp => ?_⟩
  obtain ⟨c, hc, h⟩ := hl p hp
  obtain ⟨c', hc', h'⟩ := hr p hp
  have he := le_max_left c c'
  have he' := le_max_right c c'
  refine ⟨_, hc.trans he, ?_⟩
  intro N A _ hN hA
  obtain ⟨t, ht, hw⟩ := h hN hA
  obtain ⟨t', ht', hv⟩ := h' hN hA
  refine ⟨max t t', (fun hQ => by rw [ht hQ, ht' hQ, max_self]), ?_⟩
  intro J _ _ ρ d m H s hm hρ hH n F hs e
  simp_rw [map_mul]
  exact Engine.Run.mul
    (hw (scale_mono s hc he) ((le_max_left ..).trans hm) hρ
      ((budget_mono s he).trans hH) F (hs.mono he) e)
    (hv (scale_mono s hc' he') ((le_max_right ..).trans hm) hρ
      ((budget_mono s he').trans hH) F (hs.mono he') e)

end Affine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Fixed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From path generators to translations

If the vertex has a fixed integral direction, we can translate along it:
the ideal gate is itself arithmetic. By transporting such directions
along paths and taking sums we can get all translations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Affine

open Matrix MatrixApprox

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c m : ℕ} [NeZero N] {J : Type} [DecidableEq J] [Fintype J]
    {b : ι → ℕ} {Q : Prop} {x y : Vertex K ι}

variable {v : ι → ℤ}

variable {d : ℕ} {ρ : AGL ι ℂ →* Matrix J J ℂ}

lemma Deploy.shift_add {w u : (ι → ℤ) → ι → ℤ}
    (hw : Deploy b Q x x (fun a => AGL.shift (w a)))
    (hu : Deploy b Q x x (fun a => AGL.shift (u a))) :
    Deploy b Q x x (fun a => AGL.shift (w a + u a)) := by
  simp_rw [AGL.shift_add]
  exact hw.mul hu

/-- Directions in which we can translate by variable amounts. -/
def directions (b : ι → ℕ) (Q : Prop) (x : Vertex K ι) : Submodule ℤ (ι → ℤ) where
  carrier := {v | ∀ (i : ι) (z : ℤ), Deploy b Q x x (fun a => AGL.shift (a i • z • v))}
  zero_mem' := by
    intro i z
    simp only [smul_zero, AGL.shift_zero]
    exact Deploy.one
  add_mem' := by
    intro v w hv hw i z
    simp_rw [smul_add]
    exact Deploy.shift_add (hv i z) (hw i z)
  smul_mem' := by
    intro c v hv i z
    simpa only [mul_smul] using hv i (z*c)

end OAI.NumberTheory.Transcendence.Drive.Affine
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Primitive
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Primitive readiness from arc packets

Main quantitative step: `Affine.Fits.deploy`. Given a path packet
(`Arc.Available`), the corresponding path move can be deployed. We
execute this move using the arc cut, with accuracy parameter widened
in order to pay for the norm of the jet translation and to be able to
also erase tile boundaries. Constants in the polynomial losses (on
space and jet length), budgets, and thresholds are all independent
of the growing representation.

Together with the direction transport argument this gives readiness
whenever the moves (and inverses) connect the vertex with one at which
there is a fixed direction, and the transports of that direction generate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox Arc

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {J : Type} [DecidableEq J] [Fintype J]
    {N A d m c C : ℕ} {t : Transition ι}

namespace Scale

variable (s : Scale N d A C m)
include s

omit s in
def arcFee (c : ℕ) (t : Transition ι) : ℝ :=
  2 * jetFee c + c + 3 + (1 + Arith.height t.delta)

end Scale

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Path
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The drive on path frames

We show that on covers, the concrete path vertices are ready. The
weak approximation needed to plan the chains uses only one place here,
so density of the number field suffices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Path

open Curves Arc Matrix

variable {K : IntermediateField ℚ ℂ} {L : Line K} {A : Cover L}
variable {α : Type} (F : PathFrame K A α)
variable (h : Dense (K : Set ℂ))

def family (h : Dense (K : Set ℂ)) : Family A α Unit where
  H := K
  f := RingHom.id _
  σ _ := algebraMap K ℂ
  ι _ := algebraMap K ℂ
  restrict _ _ := rfl
  dense :=
    (Homeomorph.funUnique Unit ℂ).symm.surjective.denseRange.comp
      h.denseRange_val (Homeomorph.funUnique Unit ℂ).symm.continuous
  ω := F.ω
  basis := F.basis
  b _ := F.b
  a := F.x

variable [Finite α] [DecidableEq α] (n : ℕ)

def vertex (z : Sol (RingHom.id K) A) := ({ F with y := z }).vertex n

def endpoint (z : Sol (RingHom.id K) A) : _root_.OAI.NumberTheory.Transcendence.Arc.Endpoint (Word α n) where
  period _ := (family F h).p n () z
  orient τ := (family F h).o n () () τ z

variable [NumberField K]

variable (x y : Sol (RingHom.id K) A)
variable (p : πpath (x.extend (algebraMap K ℂ)) (y.extend _))

def transition : Transition (Word α n) where
  K := K
  valid τ := τ ∈ GK K
  grade := revLen
  src := endpoint F h n x
  dst := endpoint F h n y
  delta := inclQbar K (A.z x) - inclQbar K (A.z y)
  target := (family F h).transport n () p
  moves _ := {g | g.val.BlockUnitriangular revLen}

def route : (family F h).Route (transition F h n x y p) where
  x := x
  y := y
  γ _ := p
  r := (inclQbar K).toRingHom
  mem e := (e : K).property
  delta := rfl
  grade := rfl
  low _ := ()
  commute hv e := congrArg Subtype.val ((mem_GK_iff_incl K).mp hv e)
  high := ()
  valid g := g.property
  low_gk _ := rfl
  src _ := ⟨rfl, fun _ _ => rfl⟩
  dst _ := ⟨rfl, fun _ _ => rfl⟩
  target := rfl
  moves _ q := (family F h).transport_tri q n

open Cover Continuation

end OAI.NumberTheory.Transcendence.Drive.Path
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_Topos_AssocCx
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaf complexes generated by presheaves

* `S.assocCx P`: Sheafified stalkwise complex.
* `S.cxGerm P x`: germ chain map into a stalk.
* `S.assocUnit P`: presheaf sections to sections.
* `S.liftArrow P f k`: map out over a geometric map f. Its effect on germs is by definition
  evaluation of the corresponding presheaf map.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

universe u

@[implicit_reducible]
def Cx.atDegree (i : ℤ) : Cx.{u} ⥤ AddCommGrpCat.{u} where
  obj X := X.E i
  map f := AddCommGrpCat.ofHom (f.f i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Defeq the composite with `atDegree`, with better reducibility. -/
@[implicit_reducible]
def Cx.familyAt {I : Type*} [Category* I] (P : I ⥤ Cx) (i : ℤ) : I ⥤ AddCommGrpCat where
  obj U := (P.obj U).E i
  map f := (P ⋙ Cx.atDegree i).map f
  map_id U := (P ⋙ Cx.atDegree i).map_id U
  map_comp f g := (P ⋙ Cx.atDegree i).map_comp f g

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Actor_Reflection
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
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

namespace Curves

abbrev barGal : Gal(ℂ/ℚ) := Complex.conjAe.restrictScalars ℚ

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {ι κ : k →+* ℂ} (e : ∀ a, conj (ι a) = κ a)

def reflectSol (e : ∀ a, conj (ι a) = κ a) : C(Sol ι A, Sol κ A) :=
  ⟨Sol.conj barGal e, (Sol.continuous_iff _).mpr fun a =>
    Complex.continuous_conj.comp (Sol.continuous_apply a)⟩

@[simp] theorem reflectSol_apply (x : Sol ι A) (a) :
    reflectSol e x a = conj (x a) := rfl

open Analytic KaehlerDifferential

end

open KaehlerDifferential Matrix Series

attribute [local instance] analyticCurve

end Curves

namespace MixedTate.Hoffman.Arithmetic

open Curves Drive Matrix

abbrev Q : IntermediateField ℚ ℂ := ⊥

open Arith.Local

abbrev Gamma := ↥(GK Q)

def gamma (s : GQ) : Gamma := ⟨s, by simp [Q, GK_bot]⟩

def bar : Gamma := gamma (galRes barGal)

def two : Nat.Primes := ⟨2, Nat.prime_two⟩

def emb : ℤ_[2] →+* ℂ := stdEmbInt two

variable {K : IntermediateField ℚ ℂ}
variable {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']

/-- All joint periods specialize by right Galois action. -/
def Arrows (V : Vertex K ι) (s : GK K) (G : Graph) : Prop :=
  ∀ i j, G.edge (V.P.val i j) ((V.P * V.galC two s).val i j)

def Reflects (V : Vertex Q ι) : Prop :=
  Arrows V bar Graph.starGraph ∧
    ∀ i j, ∃ z : ℤ, (V.galC two bar).val i j = z

/-- Rational specialization input. Allow acquiring readiness only
after complexification of the rational base. -/
structure Primed (V : Vertex Q ι) : Prop where
  reflection : Reflects V
  cont : Continuous V.gal
  dense_ready (K : IntermediateField ℚ ℂ) [NumberField K] (hK : Dense (K : Set ℂ)) :
    (V.baseChange (show Q ≤ K from bot_le)).Ready False

/-- Cyclotomic and graph data available uniformly for transfer. -/
structure Scaling where
  char : Gamma →* ℤ_[2]
  cont : Continuous char
  neg : char bar = -1
  five : ∃ s, char s = 5
  transfer {ι : Type} [DecidableEq ι] [Fintype ι] (V : Vertex Q ι)
      (h : Primed V) (s : Gamma) :
      ∃ G, Arrows V s G ∧ G.edge period (emb (char s) * period) ∧
        (s = bar → G.Conjugates)

end MixedTate.Hoffman.Arithmetic

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_KZPath
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.dual_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The straight path in the thrice punctured line
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open Curves Curves.Tangent

def associator : Words ℂ Bool :=
  straight (liPole 1)

theorem clear_one : Clear (liPole 1) := liPole_clear _ (by simp)

theorem associator_traverse : IsTraverse (liPole 1) (0, 1) (1, -1) associator :=
  traverse_straight clear_one

theorem associator_kz : IsKZ associator := by
  let p := liPole (1 : ℂˣ)
  refine ⟨associator_traverse.shuffle,
    fun b => straight_letter clear_one b (by cases b <;> simp), ?_,
    ?_⟩
  · intro w
    change straight p w = (-1)^_ * straight p _
    have h : ∀ i, p i = 1 - p (!i) := by intro i; cases i <;> simp [p]
    calc
      _ = (Series.antipode (Series.relabel Bool.not (straight p))) w := by rw [← straight_dual clear_one _ h]
      _ = _ := by simp [dual]
  · refine ⟨fun w t => forward p t w,
      (fun ht => (traverse_forward clear_one ht).aug), ?_, ?_, forward_reg clear_one⟩
    · intro b w t ht
      have : p b = if b then 1 else 0 := by cases b <;> simp [p]
      rw [← this]
      exact forward_deriv_cons clear_one ht b w
    · intro w hw
      exact forward_tendsto_zero p w true (by grind) (by simp [p])

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Actor_Proof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Construction of a Hoffman actor

Use the *ordinary* loop vertex at 1/2 on the projective line minus 0, 1, ∞.
Its loop magnus coordinates can be normalized on two analytic inertia loops.
The leading-term comparison guarantees this coordinate change is integral.
Apply joint specialization with cyclotomic character over the whole Galois
group, and the two-conjugator recovery.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Arithmetic

open Curves Series Function Matrix
attribute [local instance] analyticCurve

local notation "R" => ℤ_[2]

abbrev inc := algebraMap Q ℂ

structure Chart (A : Type) [CommRing A] [Algebra Q A] where
  point : Sol (RingHom.id Q) A
  b : PathBasis (Sol inc A) Bool
  ω : Bool → KaehlerDifferential Q A
  basis : IsFormBasis ω

namespace Chart

variable {A : Type} [CommRing A] [Algebra Q A] (F : Chart A)

abbrev o := F.point.extend inc

def frame : PathFrame Q A Bool := ⟨F.point, F.point, F.b, F.ω, F.basis⟩

abbrev Ω := ProPath F.o F.o

theorem bound {n : ℕ} : Bound.fin n ≤ Bound.top := by simp

def series (p : F.Ω) : PowS R := ofTrunc fun n _ => F.b.proBetti R n p

theorem trunc_series (n) (p : F.Ω) :
    trunc (bound (n := n)) (F.series p) = F.b.proBetti R n p :=
  trunc_ofTrunc _ (fun _ _ _ _ => F.b.trunc_proBetti ..) _ _

def mag : F.Ω →* U R :=
  MonoidHom.mk' (fun p => ⟨F.series p, by
    change aug _ = 1
    rw [← aug_trunc (bound (n := 0)), trunc_series, PathBasis.aug_proBetti]⟩) fun p q =>
  Subtype.ext (show F.series (q.trans p) = _ * _ from trunc_ext fun n _ => by
    rw [map_mul, trunc_series, trunc_series, trunc_series, PathBasis.proBetti_trans])

/-! ## Normalization on two loops -/

variable [SmoothCurve Q A] [CurveTopo]

def hol (p : πpath F.o F.o) : U ℂ :=
  ⟨regularHolonomy F.ω .top p, by simp⟩

def C : Bool → U ℂ := fun i => F.hol (F.b.gen F.o i)

def realize (p : F.Ω) : U ℂ := runU F.C (carry emb (F.mag p))

/-! ## Specialization arrows and loop period vectors -/

variable [Curves.Perfect]

variable [ProGalois]

abbrev gal (s : Gamma) : F.Ω ≃ₜ F.Ω :=
  ProPath.galK F.point F.point s

open scoped ComplexConjugate
open Filter

end Chart

open Curves.Tangent

namespace Middle

open scoped ComplexConjugate

abbrev half : ℝ := 1/2

theorem hhalf : half ∈ Set.Ioo 0 1 := by norm_num [half, Set.mem_Ioo]

abbrev mid : poleDomain (liPole 1) := ⟨half, clear_one half hhalf⟩

theorem slit_mid (i) : (mid : ℂ) ∈ slit (liPole 1) (liPole 1 i) := by
  cases i
  · simpa [mid] using clear_one.slit_zero hhalf
  · simpa [mid] using clear_one.slit_one hhalf

def B (i : Bool) : U ℂ :=
  ⟨frame (liPole 1) (liPole 1 i) mid (Real.log half), aug_frame _ _ (slit_mid i) _⟩

theorem B_A : ((B true)⁻¹ * B false).val = associator := by
  rw [associator, straight, backward, show 1 - (1:ℝ)/2 = 1/2 by norm_num]
  simp [forward, B, half]

def model : LoopModel where
  t := period
  nz := tatePeriod_ne_zero
  L i := B i * circ period i * (B i)⁻¹
  B := B
  inter i := by rw [inv_mul_cancel_right]
  norm i j k := by
    have h : axis i ((B true)⁻¹ * B false) = axis i 1 := by
      apply axis_eq
      intro n
      cases n with
      | zero =>
        have nil (u : U ℂ) : u.val [] = 1 := u.property
        exact (nil _).trans (nil _).symm
      | succ n => rw [B_A, associator_kz.replicate i (by omega)]; simp [List.replicate_succ]
    rw [map_one, map_mul, map_inv, inv_mul_eq_one] at h
    cases j <;> cases k <;> simp [h]

def poles : Bool ↪ Q :=
  ⟨fun i => if i then 1 else 0, by intro i j; cases i <;> cases j <;> simp⟩

abbrev line := poleLine poles

end Middle
end Arithmetic

open Curves

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Kalman
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- Label game obstruction (to be proved by sensor arguments). -/
def Obstacle (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (B : ℝ) : Prop :=
  ∀ f e v, Test s p K P B f e v →
  ∀ d : ℕ, (d:ℝ) ≤ Real.exp ((s:ℝ)^2) →
  ∀ W, (∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) →
  ¬ Win s p K gal e d W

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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Kalman_Reach
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.zhatFact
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Kalman_Game
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-! ## A covering lemma -/

/-! ## Layers -/

namespace Plant

variable [DecidableEq ι] (V : Plant s p K ι)
local notation "R" => ZMod (primary s p)

variable (j : ℕ)

/-! ## Packets -/

def Good (d : ℕ) (L : Submodule R (ι → R)) : Prop :=
  Win s p K V.gal V.e d {x | proj x ∈ L}

end Plant

/-! ## Estimates -/

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_World
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- If a world has good behavior, there is a label game obstruction. -/
def WorldLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (B : ℝ) (K : IntermediateField ℚ ℂ) [NumberField K]
    (b : Type) [Fintype b] [DecidableEq b]
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (w : World b (cfg s p B) J)
    (gal : GK K →* GL b (ZMod (level s p))),
    WorldInputs w gal → w.Good → Obstacle s p K (w.P false) gal B

end OAI.NumberTheory.Transcendence.LoopD
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Engine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From path-drive gates to period rigidity

We build worlds on the contragredient affine representation (the polynomial
space): the two vertices are identical, comparisons and Galois action induced
by linear transformations. A translation followed by the constant-term
reading allows polynomial evaluation; this supplies enough probes by elementary
interpolation. A single gate for a moderate-complexity representation supplies
all the move matrices, simultaneously at two localization scales.

Combining with the world laws gives both rigidity in the label game and
measures (amplified case).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix MatrixApprox Mobile Arith PolyAction Drive MixedTate.Kalman Filter
open Real (exp log)
open Fintype (card)

namespace Engine

/-! ## Scalar bookkeeping -/

/-! ## Representation costs -/

variable {ι : Type} [Fintype ι] {d : ℕ} {H : ℝ}

variable [DecidableEq ι]

/-! ## Spanning probes by evaluating on a grid -/

/-! ## Building the world -/

variable {K : IntermediateField ℚ ℂ}

/-- Gates and probes for a specific choice of parameters. -/
structure Kit (V : Vertex K ι) (C c d s : ℕ) (p : Nat.Primes) (B : ℝ) where
  bounds : Bounds ι C c d s p B
  comparison : GLBound s (lin d V.P)
  x : Mon ι d → ι → ℤ
  hx : ∀ a i, (x a i).natAbs ≤ d
  unit : IsUnit (reads 0 (paths x)).det
  D : Deck K ι (level s p)
  good : D.Good V c (large s)
  gate : Gate V D (request d (cfg s p B)) 1 c (large s) (large s) (jets s B)

variable {V : Vertex K ι} {C c s : ℕ} {p : Nat.Primes} {B : ℝ}

namespace Kit
variable (t : Kit V C c d s p B)

local notation "b" => Mon ι d
local notation "q" => cfg s p B
local notation "m" => jets s B

abbrev Aux := t.D.H × Fin m

def y (v : Bool) (a : b) : ι → ℤ :=
  if v then -t.x a else t.x a

lemma y_bound (v a i) : (t.y v a i).natAbs ≤ d := by
  cases v <;> simpa [y] using t.hx a i

def cube (v : Bool) (a : b) : Cube ι (large s) :=
  ⟨t.y v a, fun i => ((t.y_bound v a i).trans t.bounds.lo_ge').trans t.bounds.hi_ge⟩

def w : World b q t.Aux where
  P _ := lin d V.P
  r := 0
  handle _ i := rep d (t.D.frame i.1)
  Param := Unit
  move v a := (t.gate.mat (t.cube v a)).map MvPolynomial.C
  H := hcap s B

def T (v : Bool) (a : b) := rep d (AGL.shift (t.y v a))

def perm (v : Bool) (a : b) : Equiv.Perm t.Aux :=
  (t.D.move (t.y v a)).prodCongr (Equiv.refl _)

/-! ### Localization -/

def frames (R : ℕ) (_v : Bool) (i : t.Aux) : GL b ℤ := rep d (t.D.tile R i.1)

end Kit

/-! ## Consequences -/

end Engine

open _root_.OAI.NumberTheory.Transcendence.LoopD.Engine

end OAI.NumberTheory.Transcendence.LoopD
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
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

@[reducible] noncomputable def ec99905_3645_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_2

@[reducible] noncomputable def ec99905_3645_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_23

@[reducible] noncomputable def ec99905_3645_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec99905_3645_1_7

@[reducible] noncomputable def ec99905_3645_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_31

@[reducible] noncomputable def ec99905_3645_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_44

@[reducible] noncomputable def ec99905_3645_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_41

@[reducible] noncomputable def ec99905_3645_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_34

@[reducible] noncomputable def ec99905_3645_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_39

@[reducible] noncomputable def ec99905_3645_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_87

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

@[reducible] noncomputable def ec99905_3645_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_141

@[reducible] noncomputable def ec99905_3645_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_3645_1_149

@[reducible] noncomputable def ec99905_3645_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_135

@[reducible] noncomputable def ec99905_3645_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_120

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

@[reducible] noncomputable def ec99905_3645_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_255

@[reducible] noncomputable def ec99905_3645_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_254

@[reducible] noncomputable def ec99905_3645_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_273

@[reducible] noncomputable def ec99905_3645_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_265

@[reducible] noncomputable def ec99905_3645_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_285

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

@[reducible] noncomputable def ec99905_5177_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_5177_1_5

@[reducible] noncomputable def ec99905_5177_1_42 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_4 e)

@[reducible] noncomputable def ec99905_5177_1_43 :
    (e : OAI.NumberTheory.Transcendence.Mobile.Layout) → Fintype (ZMod (OAI.NumberTheory.Transcendence.Mobile.Config.n (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @ZMod.fintype (OAI.NumberTheory.Transcendence.Mobile.Config.n (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN e)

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

@[reducible] noncomputable def ec99905_5177_1_68 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_48 e)

@[reducible] noncomputable def ec99905_5177_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_13 (ec99905_5177_1_35 e)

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

@[reducible] noncomputable def ec99905_5177_1_165 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_146 e)

@[reducible] noncomputable def ec99905_5177_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) ec99905_5177_1_152

@[reducible] noncomputable def ec99905_5177_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_145

@[reducible] noncomputable def ec99905_5177_1_172 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_13 (ec99905_5177_1_149 e)

@[reducible] noncomputable def ec99905_5177_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_162

@[reducible] noncomputable def ec99905_5177_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) ec99905_5177_1_168

@[reducible] noncomputable def ec99905_5177_1_180 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) ec99905_5177_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325200) ec99905_5177_1_19 ec99905_5177_1_45 (ec99905_5177_1_94 e)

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

@[reducible] noncomputable def ec99905_5177_1_189 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_132 e (ec99905_5177_1_70 e)

@[reducible] noncomputable def ec99905_5177_1_192 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_161 e ec99905_5177_1_30

@[reducible] noncomputable def ec99905_5177_1_194 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_53 ec99905_5177_1_63 (ec99905_5177_1_70 e)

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

/-- The price-demonstration log bound. -/
def quota : ℝ := (e.k:ℝ)^10 * e.ℓ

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

@[reducible] noncomputable def ec99905_5981_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_5981_1_1

@[reducible] noncomputable def ec99905_5981_1_21 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_3 e)

@[reducible] noncomputable def ec99905_5981_1_24 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_8 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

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

@[reducible] noncomputable def ec99905_5981_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_5981_1_13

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

@[reducible] noncomputable def ec99905_6225_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_3 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_6225_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_6 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_6225_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_6225_1_21

@[reducible] noncomputable def ec99905_6225_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec99905_6225_1_4

@[reducible] noncomputable def ec99905_6225_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) ec99905_6225_1_17

@[reducible] noncomputable def ec99905_6225_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_6225_1_11

@[reducible] noncomputable def ec99905_6225_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_2

@[reducible] noncomputable def ec99905_6225_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_18

@[reducible] noncomputable def ec99905_6225_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_6225_1_7

@[reducible] noncomputable def ec99905_6225_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_6225_1_12

@[reducible] noncomputable def ec99905_6225_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_6225_1_9

@[reducible] noncomputable def ec99905_6225_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_6225_1_20

@[reducible] noncomputable def ec99905_6225_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) ec99905_6225_1_14

@[reducible] noncomputable def ec99905_6225_1_42 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_3 e)

@[reducible] noncomputable def ec99905_6225_1_55 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_15 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_6225_1_57 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_15 (ec99905_6225_1_6 e)

@[reducible] noncomputable def ec99905_6225_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_6225_1_31

@[reducible] noncomputable def ec99905_6225_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_6225_1_38

@[reducible] noncomputable def ec99905_6225_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_6225_1_28

@[reducible] noncomputable def ec99905_6225_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_33

@[reducible] noncomputable def ec99905_6225_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_6225_1_37

@[reducible] noncomputable def ec99905_6225_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_32

@[reducible] noncomputable def ec99905_6225_1_75 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_55 e)

@[reducible] noncomputable def ec99905_6225_1_88 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_57 e)

@[reducible] noncomputable def ec99905_6225_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_6225_1_58

@[reducible] noncomputable def ec99905_6225_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_67

@[reducible] noncomputable def ec99905_6225_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_74

@[reducible] noncomputable def ec99905_6225_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_6225_1_65

@[reducible] noncomputable def ec99905_6225_1_116 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_6225_1_88 e)

@[reducible] noncomputable def ec99905_6225_1_117 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_75 e)

@[reducible] noncomputable def ec99905_6225_1_118 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_6225_1_75 e)

@[reducible] noncomputable def ec99905_6225_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_6225_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_6225_1_93

@[reducible] noncomputable def ec99905_6225_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032563224238113956823040))

@[reducible] noncomputable def ec99905_6225_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_96

@[reducible] noncomputable def ec99905_6225_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468))

@[reducible] noncomputable def ec99905_6225_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec99905_6225_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_108

@[reducible] noncomputable def ec99905_6225_1_132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec99905_6225_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_6225_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48356958923821895866628415680))

@[reducible] noncomputable def ec99905_6225_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_6225_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_130

@[reducible] noncomputable def ec99905_6225_1_150 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_88 e) ec99905_6225_1_26

@[reducible] noncomputable def ec99905_6225_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_6225_1_121

@[reducible] noncomputable def ec99905_6225_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_126

@[reducible] noncomputable def ec99905_6225_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_6225_1_153

@[reducible] noncomputable def ec99905_6225_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_156

@[reducible] noncomputable def ec99905_6225_1_167 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_6225_1_27 (ec99905_6225_1_6 e)

@[reducible] noncomputable def ec99905_6225_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_147

@[reducible] noncomputable def ec99905_6225_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_164

@[reducible] noncomputable def ec99905_6225_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_169

@[reducible] noncomputable def ec99905_6225_1_186 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_15 (ec99905_6225_1_167 e)

@[reducible] noncomputable def ec99905_6225_1_187 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_143 (ec99905_6225_1_55 e)

@[reducible] noncomputable def ec99905_6225_1_188 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_143 (ec99905_6225_1_57 e)

@[reducible] noncomputable def ec99905_6225_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_177

@[reducible] noncomputable def ec99905_6225_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_179

@[reducible] noncomputable def ec99905_6225_1_197 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_186 e)

@[reducible] noncomputable def ec99905_6225_1_202 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_63 (ec99905_6225_1_44 X ec_h1) (ec99905_6225_1_75 e)

@[reducible] noncomputable def ec99905_6225_1_205 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_63 ec99905_6225_1_81 (ec99905_6225_1_57 e)

@[reducible] noncomputable def ec99905_6225_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_189

@[reducible] noncomputable def ec99905_6225_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_196

@[reducible] noncomputable def ec99905_6225_1_210 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_187 e (ec99905_6225_1_0 X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_209

@[reducible] noncomputable def ec99905_6225_1_213 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_202 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_207

@[reducible] noncomputable def ec99905_6225_1_215 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_210 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_216 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_6225_1_202 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_221 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_205 e)

@[reducible] noncomputable def ec99905_6225_1_222 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_187 e ec99905_6225_1_35

@[reducible] noncomputable def ec99905_6225_1_224 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_188 e ec99905_6225_1_27

@[reducible] noncomputable def ec99905_6225_1_226 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_188 e ec99905_6225_1_34

@[reducible] noncomputable def ec99905_6225_1_227 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_6225_1_226 e)

@[reducible] noncomputable def ec99905_6225_1_229 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) ec99905_6225_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) ec99905_6225_1_17 (ec99905_6225_1_75 e) ec99905_6225_1_127

@[reducible] noncomputable def ec99905_6225_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_6225_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_6225_1_21 ec99905_6225_1_76 ec99905_6225_1_133

@[reducible] noncomputable def ec99905_6225_1_231 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_2 (ec99905_6225_1_75 e) ec99905_6225_1_135

@[reducible] noncomputable def ec99905_6225_1_232 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_6225_1_224 e)

@[reducible] noncomputable def ec99905_6225_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_212

@[reducible] noncomputable def ec99905_6225_1_237 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_222 e)

@[reducible] noncomputable def ec99905_6225_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_214

@[reducible] noncomputable def ec99905_6225_1_242 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_226 e)

@[reducible] noncomputable def ec99905_6225_1_243 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_224 e)

@[reducible] noncomputable def ec99905_6225_1_245 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_232 e)

@[reducible] noncomputable def ec99905_6225_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2644) (nat_lit 1) ec99905_6225_1_203 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2644))

@[reducible] noncomputable def ec99905_6225_1_248 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) (nat_lit 1) (ec99905_6225_1_202 e X ec_h1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56))

@[reducible] noncomputable def ec99905_6225_1_249 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_227 e)

@[reducible] noncomputable def ec99905_6225_1_251 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_6225_1_242 e)

@[reducible] noncomputable def ec99905_6225_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_235

@[reducible] noncomputable def ec99905_6225_1_257 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec99905_6225_1_221 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_6225_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_256

@[reducible] noncomputable def ec99905_6225_1_275 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_237 e) (ec99905_6225_1_42 e)

@[reducible] noncomputable def ec99905_6225_1_276 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec99905_6225_1_30 (ec99905_6225_1_229 e)

@[reducible] noncomputable def ec99905_6225_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_264

@[reducible] noncomputable def ec99905_6225_1_282 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_226 e) ec99905_6225_1_84

@[reducible] noncomputable def ec99905_6225_1_284 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_63 (ec99905_6225_1_222 e) (ec99905_6225_1_3 e)

@[reducible] noncomputable def ec99905_6225_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_277

@[reducible] noncomputable def ec99905_6225_1_292 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_6225_1_284 e)

@[reducible] noncomputable def ec99905_6225_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_286

@[reducible] noncomputable def ec99905_6225_1_295 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_284 e)

@[reducible] noncomputable def ec99905_6225_1_298 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_6225_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec99905_6225_1_7 ec99905_6225_1_192 ec99905_6225_1_129

@[reducible] noncomputable def ec99905_6225_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) ec99905_6225_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2644) ec99905_6225_1_14 ec99905_6225_1_26 ec99905_6225_1_246

@[reducible] noncomputable def ec99905_6225_1_304 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_292 e)

@[reducible] noncomputable def ec99905_6225_1_307 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_6225_1_12) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_6225_1_12 ec99905_6225_1_26 (ec99905_6225_1_257 e)

@[reducible] noncomputable def ec99905_6225_1_309 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec99905_6225_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec99905_6225_1_4 ec99905_6225_1_203 ec99905_6225_1_132

@[reducible] noncomputable def ec99905_6225_1_310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_6225_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_6225_1_20 ec99905_6225_1_203 ec99905_6225_1_139

@[reducible] noncomputable def ec99905_6225_1_314 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_32 ec99905_6225_1_76 (ec99905_6225_1_231 e)

@[reducible] noncomputable def ec99905_6225_1_324 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) ec99905_6225_1_18 (ec99905_6225_1_226 e) ec99905_6225_1_122

@[reducible] noncomputable def ec99905_6225_1_333 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_6225_1_9) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_6225_1_9 (ec99905_6225_1_242 e) ec99905_6225_1_120

@[reducible] noncomputable def ec99905_6225_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_6225_1_36 ec99905_6225_1_298

@[reducible] noncomputable def ec99905_6225_1_342 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2644) ec99905_6225_1_41 ec99905_6225_1_301

@[reducible] noncomputable def ec99905_6225_1_356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_6225_1_40 ec99905_6225_1_310

@[reducible] noncomputable def ec99905_6225_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec99905_6225_1_29 ec99905_6225_1_309

@[reducible] noncomputable def ec99905_6225_1_377 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_213 e X ec_h1) ec99905_6225_1_223

@[reducible] noncomputable def ec99905_6225_1_390 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_63 (ec99905_6225_1_232 e) (ec99905_6225_1_210 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_6225_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_6225_1_28 ec99905_6225_1_203 ec99905_6225_1_230

@[reducible] noncomputable def ec99905_6225_1_394 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_6225_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_6225_1_37 (ec99905_6225_1_88 e) (ec99905_6225_1_307 e)

@[reducible] noncomputable def ec99905_6225_1_399 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_390 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_400 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_33) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) ec99905_6225_1_33 (ec99905_6225_1_75 e) (ec99905_6225_1_324 e)

@[reducible] noncomputable def ec99905_6225_1_404 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_6225_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_6225_1_38 (ec99905_6225_1_88 e) (ec99905_6225_1_333 e)

@[reducible] noncomputable def ec99905_6225_1_417 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e)

@[reducible] noncomputable def ec99905_6225_1_432 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e)

@[reducible] noncomputable def ec99905_6225_1_436 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_6225_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec99905_6225_1_11 (ec99905_6225_1_304 e) (ec99905_6225_1_248 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_443 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_67) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) ec99905_6225_1_67 ec99905_6225_1_76 (ec99905_6225_1_400 e)

@[reducible] noncomputable def ec99905_6225_1_444 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_74) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_74 (ec99905_6225_1_213 e X ec_h1) (ec99905_6225_1_314 e)

@[reducible] noncomputable def ec99905_6225_1_463 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_6225_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_6225_1_65 (ec99905_6225_1_242 e) ec99905_6225_1_391

@[reducible] noncomputable def ec99905_6225_1_470 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e)

@[reducible] noncomputable def ec99905_6225_1_488 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_108 ec99905_6225_1_203 (ec99905_6225_1_444 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_492 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_6225_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec99905_6225_1_31 (ec99905_6225_1_284 e) (ec99905_6225_1_436 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_494 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) ec99905_6225_1_96 (ec99905_6225_1_243 e) (ec99905_6225_1_443 e)

@[reducible] noncomputable def ec99905_6225_1_513 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_130) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_130 (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_488 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_524 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_126) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) ec99905_6225_1_126 ec99905_6225_1_203 (ec99905_6225_1_494 e)

@[reducible] noncomputable def ec99905_6225_1_526 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_147) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_147 (ec99905_6225_1_117 e) (ec99905_6225_1_513 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_533 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_6225_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec99905_6225_1_58 (ec99905_6225_1_399 e X ec_h1) (ec99905_6225_1_492 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_539 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_156) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) ec99905_6225_1_156 (ec99905_6225_1_242 e) (ec99905_6225_1_524 e)

@[reducible] noncomputable def ec99905_6225_1_542 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_169) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_169 (ec99905_6225_1_197 e) (ec99905_6225_1_526 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_544 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_164) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) ec99905_6225_1_164 (ec99905_6225_1_88 e) (ec99905_6225_1_539 e)

@[reducible] noncomputable def ec99905_6225_1_546 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_6225_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec99905_6225_1_93 (ec99905_6225_1_245 e) (ec99905_6225_1_533 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_549 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_179) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_179 (ec99905_6225_1_221 e) (ec99905_6225_1_542 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_552 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_6225_1_121) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec99905_6225_1_121 (ec99905_6225_1_215 e X ec_h1) (ec99905_6225_1_546 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_556 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_196) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_196 ec99905_6225_1_26 (ec99905_6225_1_549 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_557 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_177) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) ec99905_6225_1_177 (ec99905_6225_1_295 e) (ec99905_6225_1_544 e)

@[reducible] noncomputable def ec99905_6225_1_561 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_6225_1_153) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec99905_6225_1_153 (ec99905_6225_1_224 e) (ec99905_6225_1_552 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_563 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_573 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_209) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_209 (ec99905_6225_1_249 e) (ec99905_6225_1_556 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_574 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_189) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) ec99905_6225_1_189 (ec99905_6225_1_237 e) (ec99905_6225_1_557 e)

@[reducible] noncomputable def ec99905_6225_1_576 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_207) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) ec99905_6225_1_207 (ec99905_6225_1_42 e) (ec99905_6225_1_574 e)

@[reducible] noncomputable def ec99905_6225_1_577 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_212 (ec99905_6225_1_226 e) (ec99905_6225_1_573 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_580 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) ec99905_6225_1_214) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) ec99905_6225_1_214 (ec99905_6225_1_249 e) (ec99905_6225_1_576 e)

@[reducible] noncomputable def ec99905_6225_1_581 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_235) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_235 (ec99905_6225_1_242 e) (ec99905_6225_1_577 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_583 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e)

@[reducible] noncomputable def ec99905_6225_1_599 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_256) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_256 (ec99905_6225_1_88 e) (ec99905_6225_1_581 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_603 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_264) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_264 (ec99905_6225_1_295 e) (ec99905_6225_1_599 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_605 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_277) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_277 (ec99905_6225_1_237 e) (ec99905_6225_1_603 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_606 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_286) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) ec99905_6225_1_286 (ec99905_6225_1_42 e) (ec99905_6225_1_605 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_607 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_851 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_6225_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_492 e X ec_h1

@[reducible] noncomputable def ec99905_6225_1_852 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_215 e X ec_h1

@[reducible] noncomputable def ec99905_6225_1_855 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_390 e X ec_h1

@[reducible] noncomputable def ec99905_6225_1_858 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_399 e X ec_h1

@[reducible] noncomputable def ec99905_6761_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)

@[reducible] noncomputable def ec99905_6761_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) (nat_lit 1)

@[reducible] noncomputable def ec99905_6761_1_3 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_6761_1_8 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_6761_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_6761_1_0

@[reducible] noncomputable def ec99905_6761_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_2

@[reducible] noncomputable def ec99905_6761_1_16 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_5 (ec99905_6761_1_3 e)

@[reducible] noncomputable def ec99905_6761_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_12

@[reducible] noncomputable def ec99905_6761_1_27 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_5 (ec99905_6761_1_8 e)

@[reducible] noncomputable def ec99905_6761_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_20

@[reducible] noncomputable def ec99905_6761_1_35 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec99905_6761_1_27 e)

@[reducible] noncomputable def ec99905_6761_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_34

@[reducible] noncomputable def ec99905_6761_1_38 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_21 (ec99905_6761_1_16 e)

@[reducible] noncomputable def ec99905_6761_1_40 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) (nat_lit 1) (ec99905_6761_1_27 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84))

@[reducible] noncomputable def ec99905_6761_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_36

@[reducible] noncomputable def ec99905_6761_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_41

@[reducible] noncomputable def ec99905_6761_1_43 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_18 ec99905_6761_1_7 (ec99905_6761_1_8 e)

@[reducible] noncomputable def ec99905_6761_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_42

@[reducible] noncomputable def ec99905_6761_1_45 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_6761_1_8 e) (ec99905_6761_1_8 e)

@[reducible] noncomputable def ec99905_6761_1_51 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_38 e ec99905_6761_1_14

@[reducible] noncomputable def ec99905_6761_1_52 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_5 (ec99905_6761_1_45 e)

@[reducible] noncomputable def ec99905_6761_1_53 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_5 (ec99905_6761_1_43 e)

@[reducible] noncomputable def ec99905_6761_1_57 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_38 e (ec99905_6761_1_27 e)

@[reducible] noncomputable def ec99905_6761_1_59 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6761_1_5 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))

@[reducible] noncomputable def ec99905_6761_1_62 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec99905_6761_1_57 e)

@[reducible] noncomputable def ec99905_6761_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_21 ec99905_6761_1_28 (ec99905_6761_1_27 e)

@[reducible] noncomputable def ec99905_6761_1_68 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_18 (ec99905_6761_1_43 e) (ec99905_6761_1_3 e)

@[reducible] noncomputable def ec99905_6761_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_21 (ec99905_6761_1_53 e)

@[reducible] noncomputable def ec99905_6761_1_71 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_18 ec99905_6761_1_11 (ec99905_6761_1_45 e)

@[reducible] noncomputable def ec99905_6761_1_75 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_5 (ec99905_6761_1_68 e)

@[reducible] noncomputable def ec99905_6761_1_78 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_5 (ec99905_6761_1_71 e)

@[reducible] noncomputable def ec99905_6761_1_80 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_70 e (ec99905_6761_1_16 e)

@[reducible] noncomputable def ec99905_6761_1_81 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_38 e (ec99905_6761_1_52 e)

@[reducible] noncomputable def ec99905_6761_1_82 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_70 e ec99905_6761_1_14

@[reducible] noncomputable def ec99905_6761_1_87 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_21 ec99905_6761_1_30 (ec99905_6761_1_52 e)

@[reducible] noncomputable def ec99905_6761_1_88 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_6761_1_81 e)

@[reducible] noncomputable def ec99905_6761_1_89 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_38 e (ec99905_6761_1_63 e)

@[reducible] noncomputable def ec99905_6761_1_92 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_18 (ec99905_6761_1_71 e) (ec99905_6761_1_3 e)

@[reducible] noncomputable def ec99905_6761_1_93 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_21 (ec99905_6761_1_78 e)

@[reducible] noncomputable def ec99905_6761_1_94 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_6761_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec99905_6761_1_0 (ec99905_6761_1_63 e) (ec99905_6761_1_40 e)

@[reducible] noncomputable def ec99905_6761_1_95 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_5 (ec99905_6761_1_92 e)

@[reducible] noncomputable def ec99905_6761_1_96 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6761_1_57 e) (ec99905_6761_1_57 e)

@[reducible] noncomputable def ec99905_6761_1_97 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_93 e ec99905_6761_1_14

@[reducible] noncomputable def ec99905_6761_1_98 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_93 e (ec99905_6761_1_16 e)

@[reducible] noncomputable def ec99905_6761_1_100 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_38 e (ec99905_6761_1_82 e)

@[reducible] noncomputable def ec99905_6761_1_104 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_38 e (ec99905_6761_1_87 e)

@[reducible] noncomputable def ec99905_6761_1_106 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e)

@[reducible] noncomputable def ec99905_6761_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) (nat_lit 1) (ec99905_6761_1_104 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 360))

@[reducible] noncomputable def ec99905_6761_1_116 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_38 e (ec99905_6761_1_97 e)

@[reducible] noncomputable def ec99905_6761_1_127 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) ec99905_6761_1_2 (ec99905_6761_1_80 e) (ec99905_6761_1_112 e)

@[reducible] noncomputable def ec99905_6761_1_130 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_12) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) ec99905_6761_1_12 (ec99905_6761_1_57 e) (ec99905_6761_1_127 e)

@[reducible] noncomputable def ec99905_6761_1_134 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) ec99905_6761_1_20 (ec99905_6761_1_98 e) (ec99905_6761_1_130 e)

@[reducible] noncomputable def ec99905_6761_1_135 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) ec99905_6761_1_34 (ec99905_6761_1_81 e) (ec99905_6761_1_134 e)

@[reducible] noncomputable def ec99905_6761_1_137 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) ec99905_6761_1_36 (ec99905_6761_1_75 e) (ec99905_6761_1_135 e)

@[reducible] noncomputable def ec99905_6761_1_139 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) ec99905_6761_1_41 (ec99905_6761_1_95 e) (ec99905_6761_1_137 e)

@[reducible] noncomputable def ec99905_6761_1_140 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) ec99905_6761_1_42 (ec99905_6761_1_89 e) (ec99905_6761_1_139 e)

@[reducible] noncomputable def ec99905_6761_1_145 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)

@[reducible] noncomputable def ec99905_7019_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_3 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_7019_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_7019_1_4

@[reducible] noncomputable def ec99905_7019_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_7019_1_11

@[reducible] noncomputable def ec99905_7019_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_7019_1_1

@[reducible] noncomputable def ec99905_7019_1_21 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)

@[reducible] noncomputable def ec99905_7019_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_7019_1_5

@[reducible] noncomputable def ec99905_7019_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_8

@[reducible] noncomputable def ec99905_7019_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_7019_1_6

@[reducible] noncomputable def ec99905_7019_1_30 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_2 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_7019_1_31 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_2 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_7019_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_24

@[reducible] noncomputable def ec99905_7019_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_7019_1_22

@[reducible] noncomputable def ec99905_7019_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_7019_1_25

@[reducible] noncomputable def ec99905_7019_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_7019_1_17

@[reducible] noncomputable def ec99905_7019_1_50 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_30 e)

@[reducible] noncomputable def ec99905_7019_1_51 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_31 e)

@[reducible] noncomputable def ec99905_7019_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_37

@[reducible] noncomputable def ec99905_7019_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_7019_1_41

@[reducible] noncomputable def ec99905_7019_1_71 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_7019_1_50 e)

@[reducible] noncomputable def ec99905_7019_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835680921004699472739696640))

@[reducible] noncomputable def ec99905_7019_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_7019_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_7019_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_7019_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_61

@[reducible] noncomputable def ec99905_7019_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_83

@[reducible] noncomputable def ec99905_7019_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_93

@[reducible] noncomputable def ec99905_7019_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_99

@[reducible] noncomputable def ec99905_7019_1_113 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_87 (ec99905_7019_1_31 e)

@[reducible] noncomputable def ec99905_7019_1_115 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_87 (ec99905_7019_1_30 e)

@[reducible] noncomputable def ec99905_7019_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_109

@[reducible] noncomputable def ec99905_7019_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_117

@[reducible] noncomputable def ec99905_7019_1_127 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_113 e ec99905_7019_1_15

@[reducible] noncomputable def ec99905_7019_1_128 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_115 e ec99905_7019_1_27

@[reducible] noncomputable def ec99905_7019_1_129 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_115 e ec99905_7019_1_18

@[reducible] noncomputable def ec99905_7019_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_125

@[reducible] noncomputable def ec99905_7019_1_133 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_113 e ec99905_7019_1_26

@[reducible] noncomputable def ec99905_7019_1_137 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_7019_1_129 e)

@[reducible] noncomputable def ec99905_7019_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_7019_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_7019_1_11 ec99905_7019_1_47 ec99905_7019_1_78

@[reducible] noncomputable def ec99905_7019_1_140 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_128 e)

@[reducible] noncomputable def ec99905_7019_1_142 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_133 e)

@[reducible] noncomputable def ec99905_7019_1_144 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_127 e)

@[reducible] noncomputable def ec99905_7019_1_145 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_129 e)

@[reducible] noncomputable def ec99905_7019_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_131

@[reducible] noncomputable def ec99905_7019_1_147 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_137 e)

@[reducible] noncomputable def ec99905_7019_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_146

@[reducible] noncomputable def ec99905_7019_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_150

@[reducible] noncomputable def ec99905_7019_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_154

@[reducible] noncomputable def ec99905_7019_1_162 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_36 (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)

@[reducible] noncomputable def ec99905_7019_1_163 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_36 (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)

@[reducible] noncomputable def ec99905_7019_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_157

@[reducible] noncomputable def ec99905_7019_1_170 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_163 e)

@[reducible] noncomputable def ec99905_7019_1_172 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_162 e)

@[reducible] noncomputable def ec99905_7019_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_7019_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_7019_1_4 ec99905_7019_1_124 ec99905_7019_1_77

@[reducible] noncomputable def ec99905_7019_1_184 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_87 (ec99905_7019_1_128 e) ec99905_7019_1_26

@[reducible] noncomputable def ec99905_7019_1_187 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_7019_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_7019_1_6 (ec99905_7019_1_145 e) ec99905_7019_1_82

@[reducible] noncomputable def ec99905_7019_1_188 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_184 e)

@[reducible] noncomputable def ec99905_7019_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177

@[reducible] noncomputable def ec99905_7019_1_207 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_8 (ec99905_7019_1_170 e) ec99905_7019_1_74

@[reducible] noncomputable def ec99905_7019_1_209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_7019_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_7019_1_17 ec99905_7019_1_124 ec99905_7019_1_138

@[reducible] noncomputable def ec99905_7019_1_215 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_7019_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_7019_1_25 (ec99905_7019_1_50 e) (ec99905_7019_1_187 e)

@[reducible] noncomputable def ec99905_7019_1_216 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_87 (ec99905_7019_1_184 e) ec99905_7019_1_23

@[reducible] noncomputable def ec99905_7019_1_220 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_216 e)

@[reducible] noncomputable def ec99905_7019_1_233 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_36 (ec99905_7019_1_216 e)

@[reducible] noncomputable def ec99905_7019_1_236 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e)

@[reducible] noncomputable def ec99905_7019_1_245 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_163 e) (ec99905_7019_1_163 e)

@[reducible] noncomputable def ec99905_7019_1_246 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_7019_1_163 e) (ec99905_7019_1_163 e)

@[reducible] noncomputable def ec99905_7019_1_247 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec99905_7019_1_246 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_7019_1_249 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_24 (ec99905_7019_1_142 e) (ec99905_7019_1_207 e)

@[reducible] noncomputable def ec99905_7019_1_253 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_7019_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_7019_1_41 (ec99905_7019_1_145 e) ec99905_7019_1_209

@[reducible] noncomputable def ec99905_7019_1_261 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_233 e (ec99905_7019_1_163 e)

@[reducible] noncomputable def ec99905_7019_1_263 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)

@[reducible] noncomputable def ec99905_7019_1_274 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_261 e)

@[reducible] noncomputable def ec99905_7019_1_275 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec99905_7019_1_261 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_7019_1_281 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_37 ec99905_7019_1_124 (ec99905_7019_1_249 e)

@[reducible] noncomputable def ec99905_7019_1_283 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_7019_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_7019_1_1 (ec99905_7019_1_163 e) (ec99905_7019_1_247 e)

@[reducible] noncomputable def ec99905_7019_1_292 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e)

@[reducible] noncomputable def ec99905_7019_1_304 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_233 e (ec99905_7019_1_246 e)

@[reducible] noncomputable def ec99905_7019_1_308 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_7019_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_7019_1_5 (ec99905_7019_1_162 e) (ec99905_7019_1_275 e)

@[reducible] noncomputable def ec99905_7019_1_315 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_261 e) (ec99905_7019_1_261 e)

@[reducible] noncomputable def ec99905_7019_1_318 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_61 (ec99905_7019_1_274 e) (ec99905_7019_1_281 e)

@[reducible] noncomputable def ec99905_7019_1_321 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_83 (ec99905_7019_1_147 e) (ec99905_7019_1_318 e)

@[reducible] noncomputable def ec99905_7019_1_325 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_7019_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_7019_1_22 (ec99905_7019_1_304 e) (ec99905_7019_1_308 e)

@[reducible] noncomputable def ec99905_7019_1_327 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)

@[reducible] noncomputable def ec99905_7019_1_332 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_93 (ec99905_7019_1_129 e) (ec99905_7019_1_321 e)

@[reducible] noncomputable def ec99905_7019_1_335 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_99) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_99 (ec99905_7019_1_172 e) (ec99905_7019_1_332 e)

@[reducible] noncomputable def ec99905_7019_1_338 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_109) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_109 (ec99905_7019_1_144 e) (ec99905_7019_1_335 e)

@[reducible] noncomputable def ec99905_7019_1_339 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_117) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_117 (ec99905_7019_1_21 e) (ec99905_7019_1_338 e)

@[reducible] noncomputable def ec99905_7019_1_341 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_125 (ec99905_7019_1_220 e) (ec99905_7019_1_339 e)

@[reducible] noncomputable def ec99905_7019_1_346 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_131) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_131 (ec99905_7019_1_145 e) (ec99905_7019_1_341 e)

@[reducible] noncomputable def ec99905_7019_1_347 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_146) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_146 (ec99905_7019_1_50 e) (ec99905_7019_1_346 e)

@[reducible] noncomputable def ec99905_7019_1_348 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_150) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_150 (ec99905_7019_1_51 e) (ec99905_7019_1_347 e)

@[reducible] noncomputable def ec99905_7019_1_350 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_154) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_154 (ec99905_7019_1_188 e) (ec99905_7019_1_348 e)

@[reducible] noncomputable def ec99905_7019_1_352 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_157) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) ec99905_7019_1_157 (ec99905_7019_1_140 e) (ec99905_7019_1_350 e)

@[reducible] noncomputable def ec99905_7019_1_354 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)

/-! ## Rank losses -/

@[reducible] noncomputable def ec99905_8209_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_3 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_29 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_8209_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_37 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_38 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) ec99905_8209_1_6

@[reducible] noncomputable def ec99905_8209_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_43

@[reducible] noncomputable def ec99905_8209_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec99905_8209_1_18

@[reducible] noncomputable def ec99905_8209_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec99905_8209_1_4

@[reducible] noncomputable def ec99905_8209_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_22

@[reducible] noncomputable def ec99905_8209_1_57 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_8209_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec99905_8209_1_27

@[reducible] noncomputable def ec99905_8209_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_42

@[reducible] noncomputable def ec99905_8209_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_8209_1_17

@[reducible] noncomputable def ec99905_8209_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_8209_1_64 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_8209_1_22

@[reducible] noncomputable def ec99905_8209_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_16

@[reducible] noncomputable def ec99905_8209_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec99905_8209_1_7

@[reducible] noncomputable def ec99905_8209_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_0

@[reducible] noncomputable def ec99905_8209_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_8209_1_27

@[reducible] noncomputable def ec99905_8209_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_33

@[reducible] noncomputable def ec99905_8209_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_8209_1_31

@[reducible] noncomputable def ec99905_8209_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_19

@[reducible] noncomputable def ec99905_8209_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_8209_1_45

@[reducible] noncomputable def ec99905_8209_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_41

@[reducible] noncomputable def ec99905_8209_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_8209_1_40

@[reducible] noncomputable def ec99905_8209_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_8209_1_10

@[reducible] noncomputable def ec99905_8209_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) ec99905_8209_1_36

@[reducible] noncomputable def ec99905_8209_1_80 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec99905_8209_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec99905_8209_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec99905_8209_1_18

@[reducible] noncomputable def ec99905_8209_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_34

@[reducible] noncomputable def ec99905_8209_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) ec99905_8209_1_5

@[reducible] noncomputable def ec99905_8209_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) ec99905_8209_1_12

@[reducible] noncomputable def ec99905_8209_1_98 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_20 (ec99905_8209_1_29 e)

@[reducible] noncomputable def ec99905_8209_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_8209_1_71

@[reducible] noncomputable def ec99905_8209_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_8209_1_76

@[reducible] noncomputable def ec99905_8209_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_61

@[reducible] noncomputable def ec99905_8209_1_114 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69

@[reducible] noncomputable def ec99905_8209_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec99905_8209_1_55

@[reducible] noncomputable def ec99905_8209_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_65

@[reducible] noncomputable def ec99905_8209_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_8209_1_62

@[reducible] noncomputable def ec99905_8209_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_67

@[reducible] noncomputable def ec99905_8209_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_53

@[reducible] noncomputable def ec99905_8209_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56

@[reducible] noncomputable def ec99905_8209_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec99905_8209_1_66

@[reducible] noncomputable def ec99905_8209_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) ec99905_8209_1_52

@[reducible] noncomputable def ec99905_8209_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_73

@[reducible] noncomputable def ec99905_8209_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_81

@[reducible] noncomputable def ec99905_8209_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) ec99905_8209_1_83

@[reducible] noncomputable def ec99905_8209_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec99905_8209_1_54

@[reducible] noncomputable def ec99905_8209_1_138 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_8209_1_56

@[reducible] noncomputable def ec99905_8209_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_70

@[reducible] noncomputable def ec99905_8209_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_56

@[reducible] noncomputable def ec99905_8209_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_75

@[reducible] noncomputable def ec99905_8209_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) ec99905_8209_1_84

@[reducible] noncomputable def ec99905_8209_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) ec99905_8209_1_79

@[reducible] noncomputable def ec99905_8209_1_152 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)

@[reducible] noncomputable def ec99905_8209_1_171 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_20 (ec99905_8209_1_63 e)

@[reducible] noncomputable def ec99905_8209_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec99905_8209_1_136

@[reducible] noncomputable def ec99905_8209_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_139

@[reducible] noncomputable def ec99905_8209_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_8209_1_118

@[reducible] noncomputable def ec99905_8209_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_133

@[reducible] noncomputable def ec99905_8209_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_117

@[reducible] noncomputable def ec99905_8209_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec99905_8209_1_116

@[reducible] noncomputable def ec99905_8209_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_130

@[reducible] noncomputable def ec99905_8209_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_119

@[reducible] noncomputable def ec99905_8209_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_109

@[reducible] noncomputable def ec99905_8209_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140

@[reducible] noncomputable def ec99905_8209_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_141

@[reducible] noncomputable def ec99905_8209_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_121

@[reducible] noncomputable def ec99905_8209_1_232 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_171 e)

@[reducible] noncomputable def ec99905_8209_1_233 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8209_1_152 e)

@[reducible] noncomputable def ec99905_8209_1_239 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec99905_8209_1_171 e)

@[reducible] noncomputable def ec99905_8209_1_240 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec99905_8209_1_152 e)

@[reducible] noncomputable def ec99905_8209_1_241 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8209_1_152 e)

@[reducible] noncomputable def ec99905_8209_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96469004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96469004) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96469004))

@[reducible] noncomputable def ec99905_8209_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 485000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 485000) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 485000))

@[reducible] noncomputable def ec99905_8209_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_8209_1_251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216))

@[reducible] noncomputable def ec99905_8209_1_253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_229

@[reducible] noncomputable def ec99905_8209_1_254 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52690948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52690948) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52690948))

@[reducible] noncomputable def ec99905_8209_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_220

@[reducible] noncomputable def ec99905_8209_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_226

@[reducible] noncomputable def ec99905_8209_1_259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_188

@[reducible] noncomputable def ec99905_8209_1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec99905_8209_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033398698040))

@[reducible] noncomputable def ec99905_8209_1_268 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68))

@[reducible] noncomputable def ec99905_8209_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  ec99905_8209_1_3 ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec99905_8209_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_215

@[reducible] noncomputable def ec99905_8209_1_280 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322187665416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322187665416) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6322187665416))

@[reducible] noncomputable def ec99905_8209_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_204

@[reducible] noncomputable def ec99905_8209_1_282 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640))

@[reducible] noncomputable def ec99905_8209_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_219

@[reducible] noncomputable def ec99905_8209_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_201

@[reducible] noncomputable def ec99905_8209_1_288 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99905_8209_1_38 ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_8209_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  ec99905_8209_1_37 ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec99905_8209_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598000) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 598000))

@[reducible] noncomputable def ec99905_8209_1_295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322192121860) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322192121860) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6322192121860))

@[reducible] noncomputable def ec99905_8209_1_296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23611832414348226074400))

@[reducible] noncomputable def ec99905_8209_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_259

@[reducible] noncomputable def ec99905_8209_1_310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_281

@[reducible] noncomputable def ec99905_8209_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_284

@[reducible] noncomputable def ec99905_8209_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_277

@[reducible] noncomputable def ec99905_8209_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_257

@[reducible] noncomputable def ec99905_8209_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_258

@[reducible] noncomputable def ec99905_8209_1_329 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_285

@[reducible] noncomputable def ec99905_8209_1_333 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_37 (ec99905_8209_1_171 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec99905_8209_1_339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_253

@[reducible] noncomputable def ec99905_8209_1_348 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_329

@[reducible] noncomputable def ec99905_8209_1_354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_307

@[reducible] noncomputable def ec99905_8209_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_339

@[reducible] noncomputable def ec99905_8209_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_320

@[reducible] noncomputable def ec99905_8209_1_360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_314

@[reducible] noncomputable def ec99905_8209_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_322

@[reducible] noncomputable def ec99905_8209_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_310

@[reducible] noncomputable def ec99905_8209_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_354

@[reducible] noncomputable def ec99905_8209_1_384 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_358

@[reducible] noncomputable def ec99905_8209_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_348

@[reducible] noncomputable def ec99905_8209_1_389 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_8209_1_78 (ec99905_8209_1_63 e)

@[reducible] noncomputable def ec99905_8209_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_355

@[reducible] noncomputable def ec99905_8209_1_405 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_302 (ec99905_8209_1_98 e)

@[reducible] noncomputable def ec99905_8209_1_420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_384

@[reducible] noncomputable def ec99905_8209_1_437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_399

@[reducible] noncomputable def ec99905_8209_1_442 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_20 (ec99905_8209_1_389 e)

@[reducible] noncomputable def ec99905_8209_1_449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_420

@[reducible] noncomputable def ec99905_8209_1_472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_437

@[reducible] noncomputable def ec99905_8209_1_480 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_405 e ec99905_8209_1_58

@[reducible] noncomputable def ec99905_8209_1_481 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_111 ec99905_8209_1_148 (ec99905_8209_1_171 e)

@[reducible] noncomputable def ec99905_8209_1_489 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_405 e ec99905_8209_1_60

@[reducible] noncomputable def ec99905_8209_1_495 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_405 e ec99905_8209_1_59

@[reducible] noncomputable def ec99905_8209_1_499 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_449

@[reducible] noncomputable def ec99905_8209_1_511 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_472

@[reducible] noncomputable def ec99905_8209_1_520 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Prop :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_489 e)

@[reducible] noncomputable def ec99905_8209_1_522 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598000) ec99905_8209_1_34 (ec99905_8209_1_152 e) ec99905_8209_1_292

@[reducible] noncomputable def ec99905_8209_1_523 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_489 e)

@[reducible] noncomputable def ec99905_8209_1_527 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_8209_1_40) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) ec99905_8209_1_40 (ec99905_8209_1_152 e) ec99905_8209_1_251

@[reducible] noncomputable def ec99905_8209_1_528 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 485000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 485000) ec99905_8209_1_0 (ec99905_8209_1_152 e) ec99905_8209_1_245

@[reducible] noncomputable def ec99905_8209_1_529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_8209_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_8209_1_17 ec99905_8209_1_151 ec99905_8209_1_282

@[reducible] noncomputable def ec99905_8209_1_530 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_8209_1_27) :=
  ec99905_8209_1_57 ec99905_8209_1_145 ec99905_8209_1_269

@[reducible] noncomputable def ec99905_8209_1_531 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_22) :=
  ec99905_8209_1_64 ec99905_8209_1_411

@[reducible] noncomputable def ec99905_8209_1_534 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8209_1_480 e)

@[reducible] noncomputable def ec99905_8209_1_537 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec99905_8209_1_480 e)

@[reducible] noncomputable def ec99905_8209_1_543 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8209_1_481 e)

@[reducible] noncomputable def ec99905_8209_1_546 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_480 e)

@[reducible] noncomputable def ec99905_8209_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_499

@[reducible] noncomputable def ec99905_8209_1_552 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_481 e)

@[reducible] noncomputable def ec99905_8209_1_556 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_489 e)

@[reducible] noncomputable def ec99905_8209_1_559 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_38 (ec99905_8209_1_442 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_8209_1_562 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_511

@[reducible] noncomputable def ec99905_8209_1_563 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_495 e)

@[reducible] noncomputable def ec99905_8209_1_566 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8209_1_495 e)

@[reducible] noncomputable def ec99905_8209_1_573 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_563 e)

@[reducible] noncomputable def ec99905_8209_1_575 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_14 (ec99905_8209_1_489 e)

@[reducible] noncomputable def ec99905_8209_1_577 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_562

@[reducible] noncomputable def ec99905_8209_1_581 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_8209_1_575 e)

@[reducible] noncomputable def ec99905_8209_1_582 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_551

@[reducible] noncomputable def ec99905_8209_1_589 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (ec99905_8209_1_546 e)

@[reducible] noncomputable def ec99905_8209_1_598 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_38 (ec99905_8209_1_481 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_8209_1_602 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_582

@[reducible] noncomputable def ec99905_8209_1_603 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_442 e) ec99905_8209_1_145

@[reducible] noncomputable def ec99905_8209_1_604 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_581 e)

@[reducible] noncomputable def ec99905_8209_1_606 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_577

@[reducible] noncomputable def ec99905_8209_1_617 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980400) (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1980400))

@[reducible] noncomputable def ec99905_8209_1_619 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 495200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 495200) (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 495200))

@[reducible] noncomputable def ec99905_8209_1_620 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812))

@[reducible] noncomputable def ec99905_8209_1_622 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640))

@[reducible] noncomputable def ec99905_8209_1_623 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) (nat_lit 1) (ec99905_8209_1_552 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 348170606534222684459880447200))

@[reducible] noncomputable def ec99905_8209_1_631 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_602

@[reducible] noncomputable def ec99905_8209_1_632 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_8209_1_114 ec99905_8209_1_530

@[reducible] noncomputable def ec99905_8209_1_634 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_606

@[reducible] noncomputable def ec99905_8209_1_639 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_20 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_8209_1_389 e) ec99905_8209_1_68)

@[reducible] noncomputable def ec99905_8209_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_634

@[reducible] noncomputable def ec99905_8209_1_647 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_631

@[reducible] noncomputable def ec99905_8209_1_650 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_639 e)

@[reducible] noncomputable def ec99905_8209_1_652 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_647

@[reducible] noncomputable def ec99905_8209_1_653 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322187665416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) ec99905_8209_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322187665416) ec99905_8209_1_36 ec99905_8209_1_411 ec99905_8209_1_280

@[reducible] noncomputable def ec99905_8209_1_654 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_643

@[reducible] noncomputable def ec99905_8209_1_659 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_8209_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec99905_8209_1_10 ec99905_8209_1_424 ec99905_8209_1_262

@[reducible] noncomputable def ec99905_8209_1_662 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_22) :=
  ec99905_8209_1_531 ec99905_8209_1_288

@[reducible] noncomputable def ec99905_8209_1_663 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec99905_8209_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_80 (ec99905_8209_1_442 e) ec99905_8209_1_289

@[reducible] noncomputable def ec99905_8209_1_664 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec99905_8209_1_19 (ec99905_8209_1_442 e) ec99905_8209_1_268

@[reducible] noncomputable def ec99905_8209_1_665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_654

@[reducible] noncomputable def ec99905_8209_1_667 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_652

@[reducible] noncomputable def ec99905_8209_1_670 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_8209_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_8209_1_45 ec99905_8209_1_446 ec99905_8209_1_250

@[reducible] noncomputable def ec99905_8209_1_672 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_64 ec99905_8209_1_145 (ec99905_8209_1_559 e)

@[reducible] noncomputable def ec99905_8209_1_673 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_111 ec99905_8209_1_149 (ec99905_8209_1_495 e)

@[reducible] noncomputable def ec99905_8209_1_677 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_665

@[reducible] noncomputable def ec99905_8209_1_678 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_8209_1_673 e)

@[reducible] noncomputable def ec99905_8209_1_680 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_667

@[reducible] noncomputable def ec99905_8209_1_683 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_302 (ec99905_8209_1_480 e) ec99905_8209_1_82

@[reducible] noncomputable def ec99905_8209_1_686 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_678 e)

@[reducible] noncomputable def ec99905_8209_1_687 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 495200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 495200) ec99905_8209_1_16 ec99905_8209_1_86 (ec99905_8209_1_619 e)

@[reducible] noncomputable def ec99905_8209_1_689 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec99905_8209_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) ec99905_8209_1_7 ec99905_8209_1_86 (ec99905_8209_1_620 e)

@[reducible] noncomputable def ec99905_8209_1_691 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_42 ec99905_8209_1_86 (ec99905_8209_1_623 e)

@[reducible] noncomputable def ec99905_8209_1_692 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_677

@[reducible] noncomputable def ec99905_8209_1_693 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec99905_8209_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec99905_8209_1_4 ec99905_8209_1_86 (ec99905_8209_1_622 e)

@[reducible] noncomputable def ec99905_8209_1_694 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_678 e)

@[reducible] noncomputable def ec99905_8209_1_696 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec99905_8209_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_80 (ec99905_8209_1_481 e) (ec99905_8209_1_333 e)

@[reducible] noncomputable def ec99905_8209_1_697 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52690948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) ec99905_8209_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52690948) ec99905_8209_1_5 (ec99905_8209_1_563 e) ec99905_8209_1_254

@[reducible] noncomputable def ec99905_8209_1_699 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980400) ec99905_8209_1_41 ec99905_8209_1_86 (ec99905_8209_1_617 e)

@[reducible] noncomputable def ec99905_8209_1_700 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_680

@[reducible] noncomputable def ec99905_8209_1_701 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_683 e)

@[reducible] noncomputable def ec99905_8209_1_702 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_43) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_43 (ec99905_8209_1_575 e) ec99905_8209_1_296

@[reducible] noncomputable def ec99905_8209_1_703 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_683 e)

@[reducible] noncomputable def ec99905_8209_1_704 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8209_1_683 e)

@[reducible] noncomputable def ec99905_8209_1_706 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_8209_1_77 ec99905_8209_1_659

@[reducible] noncomputable def ec99905_8209_1_707 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_8209_1_122 ec99905_8209_1_662

@[reducible] noncomputable def ec99905_8209_1_713 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_700

@[reducible] noncomputable def ec99905_8209_1_714 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_692

@[reducible] noncomputable def ec99905_8209_1_715 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8209_1_694 e)

@[reducible] noncomputable def ec99905_8209_1_716 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_14 (ec99905_8209_1_683 e)

@[reducible] noncomputable def ec99905_8209_1_722 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670

@[reducible] noncomputable def ec99905_8209_1_727 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_8209_1_716 e)

@[reducible] noncomputable def ec99905_8209_1_733 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_713

@[reducible] noncomputable def ec99905_8209_1_734 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_714

@[reducible] noncomputable def ec99905_8209_1_737 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_727 e)

@[reducible] noncomputable def ec99905_8209_1_738 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_734

@[reducible] noncomputable def ec99905_8209_1_739 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_733

@[reducible] noncomputable def ec99905_8209_1_750 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e)

@[reducible] noncomputable def ec99905_8209_1_756 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_686 e ec99905_8209_1_160

@[reducible] noncomputable def ec99905_8209_1_762 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_111 ec99905_8209_1_411 (ec99905_8209_1_480 e)

@[reducible] noncomputable def ec99905_8209_1_765 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_546 e) ec99905_8209_1_513

@[reducible] noncomputable def ec99905_8209_1_772 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_739

@[reducible] noncomputable def ec99905_8209_1_773 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_8209_1_762 e)

@[reducible] noncomputable def ec99905_8209_1_780 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec99905_8209_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec99905_8209_1_54 ec99905_8209_1_145 (ec99905_8209_1_663 e)

@[reducible] noncomputable def ec99905_8209_1_784 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_73) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec99905_8209_1_73 ec99905_8209_1_145 (ec99905_8209_1_664 e)

@[reducible] noncomputable def ec99905_8209_1_789 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_772

@[reducible] noncomputable def ec99905_8209_1_798 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_81) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598000) ec99905_8209_1_81 ec99905_8209_1_446 (ec99905_8209_1_522 e)

@[reducible] noncomputable def ec99905_8209_1_799 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 485000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_67) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 485000) ec99905_8209_1_67 ec99905_8209_1_446 (ec99905_8209_1_528 e)

@[reducible] noncomputable def ec99905_8209_1_801 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_8209_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_8209_1_62 ec99905_8209_1_446 ec99905_8209_1_529

@[reducible] noncomputable def ec99905_8209_1_803 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_773 e)

@[reducible] noncomputable def ec99905_8209_1_809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_789

@[reducible] noncomputable def ec99905_8209_1_811 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96469004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) ec99905_8209_1_12) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96469004) ec99905_8209_1_12 (ec99905_8209_1_673 e) ec99905_8209_1_244

@[reducible] noncomputable def ec99905_8209_1_819 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_809

@[reducible] noncomputable def ec99905_8209_1_822 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322192121860) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) ec99905_8209_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322192121860) ec99905_8209_1_6 (ec99905_8209_1_678 e) ec99905_8209_1_295

@[reducible] noncomputable def ec99905_8209_1_824 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec99905_8209_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec99905_8209_1_55 ec99905_8209_1_151 (ec99905_8209_1_693 e)

@[reducible] noncomputable def ec99905_8209_1_826 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980400) ec99905_8209_1_75 (ec99905_8209_1_152 e) (ec99905_8209_1_699 e)

@[reducible] noncomputable def ec99905_8209_1_827 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 495200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 495200) ec99905_8209_1_65 (ec99905_8209_1_152 e) (ec99905_8209_1_687 e)

@[reducible] noncomputable def ec99905_8209_1_828 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_8209_1_76) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) ec99905_8209_1_76 (ec99905_8209_1_546 e) (ec99905_8209_1_527 e)

@[reducible] noncomputable def ec99905_8209_1_830 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec99905_8209_1_66) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) ec99905_8209_1_66 (ec99905_8209_1_152 e) (ec99905_8209_1_689 e)

@[reducible] noncomputable def ec99905_8209_1_835 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_53 ec99905_8209_1_151 (ec99905_8209_1_702 e)

@[reducible] noncomputable def ec99905_8209_1_840 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_819

@[reducible] noncomputable def ec99905_8209_1_841 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_61 (ec99905_8209_1_232 e) (ec99905_8209_1_691 e)

@[reducible] noncomputable def ec99905_8209_1_850 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_686 e ec99905_8209_1_411

@[reducible] noncomputable def ec99905_8209_1_882 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_64 (ec99905_8209_1_639 e) (ec99905_8209_1_598 e)

@[reducible] noncomputable def ec99905_8209_1_883 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e)

@[reducible] noncomputable def ec99905_8209_1_885 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_8209_1_678 e) ec99905_8209_1_411

@[reducible] noncomputable def ec99905_8209_1_889 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)

@[reducible] noncomputable def ec99905_8209_1_895 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_703 e) ec99905_8209_1_487

@[reducible] noncomputable def ec99905_8209_1_898 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_8209_1_885 e)

@[reducible] noncomputable def ec99905_8209_1_903 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_885 e)

@[reducible] noncomputable def ec99905_8209_1_909 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_130) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec99905_8209_1_130 (ec99905_8209_1_171 e) (ec99905_8209_1_784 e)

@[reducible] noncomputable def ec99905_8209_1_918 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_8209_1_920 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_3 (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec99905_8209_1_921 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_38 (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_8209_1_923 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52690948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) ec99905_8209_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52690948) ec99905_8209_1_83 (ec99905_8209_1_495 e) (ec99905_8209_1_697 e)

@[reducible] noncomputable def ec99905_8209_1_931 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_122 (ec99905_8209_1_882 e)

@[reducible] noncomputable def ec99905_8209_1_952 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_138 (ec99905_8209_1_639 e) (ec99905_8209_1_672 e)

@[reducible] noncomputable def ec99905_8209_1_962 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)

@[reducible] noncomputable def ec99905_8209_1_965 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322187665416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) ec99905_8209_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322187665416) ec99905_8209_1_79 (ec99905_8209_1_678 e) ec99905_8209_1_653

@[reducible] noncomputable def ec99905_8209_1_967 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_33) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) ec99905_8209_1_33 (ec99905_8209_1_885 e) ec99905_8209_1_267

@[reducible] noncomputable def ec99905_8209_1_980 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96469004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) ec99905_8209_1_84) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96469004) ec99905_8209_1_84 (ec99905_8209_1_495 e) (ec99905_8209_1_811 e)

@[reducible] noncomputable def ec99905_8209_1_987 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec99905_8209_1_116) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec99905_8209_1_116 ec99905_8209_1_446 (ec99905_8209_1_824 e)

@[reducible] noncomputable def ec99905_8209_1_990 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_141) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980400) ec99905_8209_1_141 ec99905_8209_1_446 (ec99905_8209_1_826 e)

@[reducible] noncomputable def ec99905_8209_1_993 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_8209_1_118) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_8209_1_118 (ec99905_8209_1_546 e) ec99905_8209_1_801

@[reducible] noncomputable def ec99905_8209_1_994 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_224 (ec99905_8209_1_952 e)

@[reducible] noncomputable def ec99905_8209_1_995 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 495200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_117) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 495200) ec99905_8209_1_117 ec99905_8209_1_446 (ec99905_8209_1_827 e)

@[reducible] noncomputable def ec99905_8209_1_996 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 485000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_119) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 485000) ec99905_8209_1_119 (ec99905_8209_1_556 e) (ec99905_8209_1_799 e)

@[reducible] noncomputable def ec99905_8209_1_999 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_121) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_121 ec99905_8209_1_446 (ec99905_8209_1_835 e)

@[reducible] noncomputable def ec99905_8209_1_1005 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_109) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_109 ec99905_8209_1_446 (ec99905_8209_1_841 e)

@[reducible] noncomputable def ec99905_8209_1_1013 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)

@[reducible] noncomputable def ec99905_8209_1_1016 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_111 (ec99905_8209_1_885 e) ec99905_8209_1_427

@[reducible] noncomputable def ec99905_8209_1_1025 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec99905_8209_1_136) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec99905_8209_1_136 (ec99905_8209_1_639 e) (ec99905_8209_1_780 e)

@[reducible] noncomputable def ec99905_8209_1_1027 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e)

@[reducible] noncomputable def ec99905_8209_1_1033 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1016 e)

@[reducible] noncomputable def ec99905_8209_1_1036 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_8209_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_8209_1_31 ec99905_8209_1_411 (ec99905_8209_1_918 e)

@[reducible] noncomputable def ec99905_8209_1_1037 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1033 e)

@[reducible] noncomputable def ec99905_8209_1_1038 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_531 (ec99905_8209_1_921 e)

@[reducible] noncomputable def ec99905_8209_1_1046 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)

@[reducible] noncomputable def ec99905_8209_1_1056 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)

@[reducible] noncomputable def ec99905_8209_1_1077 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_215) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec99905_8209_1_215 (ec99905_8209_1_481 e) (ec99905_8209_1_909 e)

@[reducible] noncomputable def ec99905_8209_1_1081 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_220) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_220 ec99905_8209_1_48 (ec99905_8209_1_1005 e)

@[reducible] noncomputable def ec99905_8209_1_1083 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322192121860) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) ec99905_8209_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322192121860) ec99905_8209_1_52 (ec99905_8209_1_694 e) (ec99905_8209_1_822 e)

@[reducible] noncomputable def ec99905_8209_1_1084 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e)

@[reducible] noncomputable def ec99905_8209_1_1087 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_133) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598000) ec99905_8209_1_133 (ec99905_8209_1_703 e) (ec99905_8209_1_798 e)

@[reducible] noncomputable def ec99905_8209_1_1096 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) ec99905_8209_1_70 ec99905_8209_1_411 (ec99905_8209_1_967 e)

@[reducible] noncomputable def ec99905_8209_1_1116 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)

@[reducible] noncomputable def ec99905_8209_1_1132 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 485000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_219) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 485000) ec99905_8209_1_219 ec99905_8209_1_478 (ec99905_8209_1_996 e)

@[reducible] noncomputable def ec99905_8209_1_1133 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_257) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_257 ec99905_8209_1_46 (ec99905_8209_1_1081 e)

@[reducible] noncomputable def ec99905_8209_1_1135 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_226) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980400) ec99905_8209_1_226 (ec99905_8209_1_556 e) (ec99905_8209_1_990 e)

@[reducible] noncomputable def ec99905_8209_1_1136 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 495200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_204) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 495200) ec99905_8209_1_204 (ec99905_8209_1_556 e) (ec99905_8209_1_995 e)

@[reducible] noncomputable def ec99905_8209_1_1147 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1037 e (ec99905_8209_1_650 e)

@[reducible] noncomputable def ec99905_8209_1_1152 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_111 (ec99905_8209_1_1016 e) (ec99905_8209_1_639 e)

@[reducible] noncomputable def ec99905_8209_1_1157 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1152 e)

@[reducible] noncomputable def ec99905_8209_1_1165 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_201) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598000) ec99905_8209_1_201 (ec99905_8209_1_556 e) (ec99905_8209_1_1087 e)

@[reducible] noncomputable def ec99905_8209_1_1167 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_138 (ec99905_8209_1_678 e) (ec99905_8209_1_1038 e)

@[reducible] noncomputable def ec99905_8209_1_1170 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_8209_1_71) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_8209_1_71 (ec99905_8209_1_678 e) (ec99905_8209_1_1036 e)

@[reducible] noncomputable def ec99905_8209_1_1179 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_277) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec99905_8209_1_277 (ec99905_8209_1_639 e) (ec99905_8209_1_1077 e)

@[reducible] noncomputable def ec99905_8209_1_1185 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)

@[reducible] noncomputable def ec99905_8209_1_1194 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_224 (ec99905_8209_1_1167 e)

@[reducible] noncomputable def ec99905_8209_1_1199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 485000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_284) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 485000) ec99905_8209_1_284 ec99905_8209_1_424 (ec99905_8209_1_1132 e)

@[reducible] noncomputable def ec99905_8209_1_1203 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_139) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) ec99905_8209_1_139 (ec99905_8209_1_678 e) (ec99905_8209_1_1096 e)

@[reducible] noncomputable def ec99905_8209_1_1207 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 495200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_281) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 495200) ec99905_8209_1_281 ec99905_8209_1_478 (ec99905_8209_1_1136 e)

@[reducible] noncomputable def ec99905_8209_1_1209 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_258) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980400) ec99905_8209_1_258 ec99905_8209_1_478 (ec99905_8209_1_1135 e)

@[reducible] noncomputable def ec99905_8209_1_1215 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1157 e) (ec99905_8209_1_604 e)

@[reducible] noncomputable def ec99905_8209_1_1217 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)

@[reducible] noncomputable def ec99905_8209_1_1227 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_111 (ec99905_8209_1_1152 e) (ec99905_8209_1_581 e)

@[reducible] noncomputable def ec99905_8209_1_1228 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_229) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_229 (ec99905_8209_1_903 e) (ec99905_8209_1_999 e)

@[reducible] noncomputable def ec99905_8209_1_1229 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1227 e)

@[reducible] noncomputable def ec99905_8209_1_1230 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_8209_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_57 (ec99905_8209_1_1016 e) (ec99905_8209_1_920 e)

@[reducible] noncomputable def ec99905_8209_1_1238 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_114 (ec99905_8209_1_1230 e)

@[reducible] noncomputable def ec99905_8209_1_1244 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598000) ec99905_8209_1_285 ec99905_8209_1_478 (ec99905_8209_1_1165 e)

@[reducible] noncomputable def ec99905_8209_1_1250 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_320) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_320 (ec99905_8209_1_737 e) (ec99905_8209_1_1133 e)

@[reducible] noncomputable def ec99905_8209_1_1251 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_253) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_253 ec99905_8209_1_47 (ec99905_8209_1_1228 e)

@[reducible] noncomputable def ec99905_8209_1_1267 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 495200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_310) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 495200) ec99905_8209_1_310 ec99905_8209_1_424 (ec99905_8209_1_1207 e)

@[reducible] noncomputable def ec99905_8209_1_1268 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980400) ec99905_8209_1_322 ec99905_8209_1_424 (ec99905_8209_1_1209 e)

@[reducible] noncomputable def ec99905_8209_1_1270 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 485000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_314) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 485000) ec99905_8209_1_314 (ec99905_8209_1_546 e) (ec99905_8209_1_1199 e)

@[reducible] noncomputable def ec99905_8209_1_1287 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e)

@[reducible] noncomputable def ec99905_8209_1_1292 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e)

@[reducible] noncomputable def ec99905_8209_1_1293 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_329) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598000) ec99905_8209_1_329 ec99905_8209_1_424 (ec99905_8209_1_1244 e)

@[reducible] noncomputable def ec99905_8209_1_1301 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e)

@[reducible] noncomputable def ec99905_8209_1_1329 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1229 e) (ec99905_8209_1_803 e)

@[reducible] noncomputable def ec99905_8209_1_1330 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_339) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_339 (ec99905_8209_1_489 e) (ec99905_8209_1_1251 e)

@[reducible] noncomputable def ec99905_8209_1_1332 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_111 (ec99905_8209_1_1227 e) (ec99905_8209_1_773 e)

@[reducible] noncomputable def ec99905_8209_1_1333 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1332 e)

@[reducible] noncomputable def ec99905_8209_1_1349 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_358 (ec99905_8209_1_716 e) (ec99905_8209_1_1250 e)

@[reducible] noncomputable def ec99905_8209_1_1353 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_348) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598000) ec99905_8209_1_348 (ec99905_8209_1_546 e) (ec99905_8209_1_1293 e)

@[reducible] noncomputable def ec99905_8209_1_1358 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_188) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) ec99905_8209_1_188 (ec99905_8209_1_1016 e) (ec99905_8209_1_1203 e)

@[reducible] noncomputable def ec99905_8209_1_1363 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e)

@[reducible] noncomputable def ec99905_8209_1_1382 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_355) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_355 (ec99905_8209_1_737 e) (ec99905_8209_1_1330 e)

@[reducible] noncomputable def ec99905_8209_1_1393 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_259) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) ec99905_8209_1_259 (ec99905_8209_1_694 e) (ec99905_8209_1_1358 e)

@[reducible] noncomputable def ec99905_8209_1_1398 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_399) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_399 (ec99905_8209_1_716 e) (ec99905_8209_1_1382 e)

@[reducible] noncomputable def ec99905_8209_1_1402 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_307) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) ec99905_8209_1_307 (ec99905_8209_1_673 e) (ec99905_8209_1_1393 e)

@[reducible] noncomputable def ec99905_8209_1_1405 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_437) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_437 ec99905_8209_1_50 (ec99905_8209_1_1398 e)

@[reducible] noncomputable def ec99905_8209_1_1411 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_354) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) ec99905_8209_1_354 (ec99905_8209_1_495 e) (ec99905_8209_1_1402 e)

@[reducible] noncomputable def ec99905_8209_1_1418 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)

@[reducible] noncomputable def ec99905_8209_1_1430 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_472) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_472 (ec99905_8209_1_694 e) (ec99905_8209_1_1405 e)

@[reducible] noncomputable def ec99905_8209_1_1443 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_384) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_384 (ec99905_8209_1_1333 e) (ec99905_8209_1_1349 e)

@[reducible] noncomputable def ec99905_8209_1_1448 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_511) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_511 (ec99905_8209_1_673 e) (ec99905_8209_1_1430 e)

@[reducible] noncomputable def ec99905_8209_1_1467 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_420) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_420 (ec99905_8209_1_1229 e) (ec99905_8209_1_1443 e)

@[reducible] noncomputable def ec99905_8209_1_1473 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_449) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_449 (ec99905_8209_1_803 e) (ec99905_8209_1_1467 e)

@[reducible] noncomputable def ec99905_8209_1_1474 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_562) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_562 (ec99905_8209_1_1333 e) (ec99905_8209_1_1448 e)

@[reducible] noncomputable def ec99905_8209_1_1476 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_577) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_577 (ec99905_8209_1_495 e) (ec99905_8209_1_1474 e)

@[reducible] noncomputable def ec99905_8209_1_1477 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_499) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_499 (ec99905_8209_1_683 e) (ec99905_8209_1_1473 e)

@[reducible] noncomputable def ec99905_8209_1_1478 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_551) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_551 ec99905_8209_1_49 (ec99905_8209_1_1477 e)

@[reducible] noncomputable def ec99905_8209_1_1482 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_582) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_582 (ec99905_8209_1_703 e) (ec99905_8209_1_1478 e)

@[reducible] noncomputable def ec99905_8209_1_1490 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_606) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_606 (ec99905_8209_1_1229 e) (ec99905_8209_1_1476 e)

@[reducible] noncomputable def ec99905_8209_1_1492 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_602) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_602 (ec99905_8209_1_1157 e) (ec99905_8209_1_1482 e)

@[reducible] noncomputable def ec99905_8209_1_1493 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_634) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_634 (ec99905_8209_1_803 e) (ec99905_8209_1_1490 e)

@[reducible] noncomputable def ec99905_8209_1_1497 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_631) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_631 (ec99905_8209_1_604 e) (ec99905_8209_1_1492 e)

@[reducible] noncomputable def ec99905_8209_1_1498 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_643) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_643 (ec99905_8209_1_683 e) (ec99905_8209_1_1493 e)

@[reducible] noncomputable def ec99905_8209_1_1500 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_647) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_647 (ec99905_8209_1_762 e) (ec99905_8209_1_1497 e)

@[reducible] noncomputable def ec99905_8209_1_1503 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_652) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_652 (ec99905_8209_1_480 e) (ec99905_8209_1_1500 e)

@[reducible] noncomputable def ec99905_8209_1_1507 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_654) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_654 (ec99905_8209_1_1157 e) (ec99905_8209_1_1498 e)

@[reducible] noncomputable def ec99905_8209_1_1508 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_667) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_667 (ec99905_8209_1_546 e) (ec99905_8209_1_1503 e)

@[reducible] noncomputable def ec99905_8209_1_1510 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_665) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_665 (ec99905_8209_1_604 e) (ec99905_8209_1_1507 e)

@[reducible] noncomputable def ec99905_8209_1_1514 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_680) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_680 (ec99905_8209_1_1033 e) (ec99905_8209_1_1508 e)

@[reducible] noncomputable def ec99905_8209_1_1515 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_677) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_677 (ec99905_8209_1_762 e) (ec99905_8209_1_1510 e)

@[reducible] noncomputable def ec99905_8209_1_1518 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_692) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_692 (ec99905_8209_1_480 e) (ec99905_8209_1_1515 e)

@[reducible] noncomputable def ec99905_8209_1_1519 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_700) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_700 (ec99905_8209_1_650 e) (ec99905_8209_1_1514 e)

@[reducible] noncomputable def ec99905_8209_1_1524 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_713) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_713 (ec99905_8209_1_575 e) (ec99905_8209_1_1519 e)

@[reducible] noncomputable def ec99905_8209_1_1525 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_733) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_733 (ec99905_8209_1_152 e) (ec99905_8209_1_1524 e)

@[reducible] noncomputable def ec99905_8209_1_1526 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_714) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_714 (ec99905_8209_1_1033 e) (ec99905_8209_1_1518 e)

@[reducible] noncomputable def ec99905_8209_1_1528 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_739) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_739 (ec99905_8209_1_489 e) (ec99905_8209_1_1525 e)

@[reducible] noncomputable def ec99905_8209_1_1529 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_734) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) ec99905_8209_1_734 (ec99905_8209_1_650 e) (ec99905_8209_1_1526 e)

@[reducible] noncomputable def ec99905_8209_1_1530 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_772) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_772 ec99905_8209_1_50 (ec99905_8209_1_1528 e)

@[reducible] noncomputable def ec99905_8209_1_1532 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)

@[reducible] noncomputable def ec99905_8209_1_1551 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_789) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_789 (ec99905_8209_1_694 e) (ec99905_8209_1_1530 e)

@[reducible] noncomputable def ec99905_8209_1_1552 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_809) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_809 (ec99905_8209_1_673 e) (ec99905_8209_1_1551 e)

@[reducible] noncomputable def ec99905_8209_1_1557 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_819) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) ec99905_8209_1_819 (ec99905_8209_1_495 e) (ec99905_8209_1_1552 e)

@[reducible] noncomputable def ec99905_8209_1_1567 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

/-! ## Precision costs at the sample scale -/

@[reducible] noncomputable def ec99905_8566_1_1 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_8566_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) (nat_lit 1)

@[reducible] noncomputable def ec99905_8566_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_4

@[reducible] noncomputable def ec99905_8566_1_12 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_1 e)

@[reducible] noncomputable def ec99905_8566_1_13 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_5 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_8566_1_15 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_5 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_8566_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_11

@[reducible] noncomputable def ec99905_8566_1_19 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_15 e)

@[reducible] noncomputable def ec99905_8566_1_21 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_13 e)

@[reducible] noncomputable def ec99905_8566_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_17

@[reducible] noncomputable def ec99905_8566_1_23 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) (nat_lit 1) ec99905_8566_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 216008753276))

@[reducible] noncomputable def ec99905_8566_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_22

@[reducible] noncomputable def ec99905_8566_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_24

@[reducible] noncomputable def ec99905_8566_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_26

@[reducible] noncomputable def ec99905_8566_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_27

@[reducible] noncomputable def ec99905_8566_1_31 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_25 (ec99905_8566_1_15 e)

@[reducible] noncomputable def ec99905_8566_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_30

@[reducible] noncomputable def ec99905_8566_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_33

@[reducible] noncomputable def ec99905_8566_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_36

@[reducible] noncomputable def ec99905_8566_1_39 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_31 e ec99905_8566_1_8

@[reducible] noncomputable def ec99905_8566_1_40 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_31 e ec99905_8566_1_10

@[reducible] noncomputable def ec99905_8566_1_41 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_25 (ec99905_8566_1_13 e) ec99905_8566_1_9

@[reducible] noncomputable def ec99905_8566_1_43 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_8566_1_41 e)

@[reducible] noncomputable def ec99905_8566_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_38

@[reducible] noncomputable def ec99905_8566_1_46 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_41 e)

@[reducible] noncomputable def ec99905_8566_1_47 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_40 e)

@[reducible] noncomputable def ec99905_8566_1_48 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_39 e)

@[reducible] noncomputable def ec99905_8566_1_49 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_43 e)

@[reducible] noncomputable def ec99905_8566_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_45

@[reducible] noncomputable def ec99905_8566_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_16 (ec99905_8566_1_40 e) (ec99905_8566_1_1 e)

@[reducible] noncomputable def ec99905_8566_1_65 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_16 (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)

@[reducible] noncomputable def ec99905_8566_1_68 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_63 e)

@[reducible] noncomputable def ec99905_8566_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_65 e)

@[reducible] noncomputable def ec99905_8566_1_73 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_4 ec99905_8566_1_37 ec99905_8566_1_23

@[reducible] noncomputable def ec99905_8566_1_94 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_11 ec99905_8566_1_32 ec99905_8566_1_73

@[reducible] noncomputable def ec99905_8566_1_110 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_17 (ec99905_8566_1_49 e) ec99905_8566_1_94

@[reducible] noncomputable def ec99905_8566_1_119 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_22 (ec99905_8566_1_41 e) (ec99905_8566_1_110 e)

@[reducible] noncomputable def ec99905_8566_1_122 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_24 (ec99905_8566_1_70 e) (ec99905_8566_1_119 e)

@[reducible] noncomputable def ec99905_8566_1_126 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_26 (ec99905_8566_1_48 e) (ec99905_8566_1_122 e)

@[reducible] noncomputable def ec99905_8566_1_127 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_27 (ec99905_8566_1_12 e) (ec99905_8566_1_126 e)

@[reducible] noncomputable def ec99905_8566_1_131 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_30 (ec99905_8566_1_68 e) (ec99905_8566_1_127 e)

@[reducible] noncomputable def ec99905_8566_1_132 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_33) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_33 (ec99905_8566_1_47 e) (ec99905_8566_1_131 e)

@[reducible] noncomputable def ec99905_8566_1_133 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_36 (ec99905_8566_1_46 e) (ec99905_8566_1_132 e)

@[reducible] noncomputable def ec99905_8566_1_134 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_38 (ec99905_8566_1_21 e) (ec99905_8566_1_133 e)

@[reducible] noncomputable def ec99905_8566_1_136 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_45) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_45 (ec99905_8566_1_19 e) (ec99905_8566_1_134 e)

@[reducible] noncomputable def ec99905_8566_1_139 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)

@[reducible] noncomputable def ec99905_8828_1_1 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_8828_1_9 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_8828_1_13 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_8828_1_47 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)

@[reducible] noncomputable def ec99905_8828_1_54 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_8828_1_66 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_12 (ec99905_8828_1_1 e)

@[reducible] noncomputable def ec99905_8828_1_72 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_12 (ec99905_8828_1_9 e)

@[reducible] noncomputable def ec99905_8828_1_91 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_8828_1_66 e)

@[reducible] noncomputable def ec99905_8828_1_93 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_66 e)

@[reducible] noncomputable def ec99905_8828_1_99 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_12 (ec99905_8828_1_54 e)

@[reducible] noncomputable def ec99905_8828_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)

@[reducible] noncomputable def ec99905_8828_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec99905_8828_1_66 e)

@[reducible] noncomputable def ec99905_8828_1_130 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_8828_1_109 e)

@[reducible] noncomputable def ec99905_8828_1_132 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8828_1_99 e)

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end


