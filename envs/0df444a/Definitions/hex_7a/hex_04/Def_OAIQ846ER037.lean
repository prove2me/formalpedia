-- Prove2me | Definitions.hex_7a.hex_04.Def_OAIQ846ER037
-- name    : OAIQ846ER037
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T15:41:58.789037+00:00
-- url     : https://prove2.me/theorems/7a0495b0-4b29-5a33-87d3-be0daf035880
-- title:
--   Definitions bundle OAIQ846ER037 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1277 declarations of OpenAI's Lean: 1197 definitions, 10 inductive types or structures and 70 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_126`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_131`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_133`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_134`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_135`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_136`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_137`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_138`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_140`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_141`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_142`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_143`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_150`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_151`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_153`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_154`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_156`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_157`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_158`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_159`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_160`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_161`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_164`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_165`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_166`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_167`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_168`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_169`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_170`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_171`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_172`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_173`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_174`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_176`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_178`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_180`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_181`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_182`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_183`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_184` and 1167 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Activation_Transfer_Cell`, `ExtendedRiemannHypothesis_Activation_Transfer_Compactness`, `ExtendedRiemannHypothesis_Activation_Transfer_Gap`, `ExtendedRiemannHypothesis_Activation_Transfer_Main`, `ExtendedRiemannHypothesis_Activation_Transfer_Pools`, `ExtendedRiemannHypothesis_Activation_Transfer_Raw`, `ExtendedRiemannHypothesis_Activation_Transfer_Statement`, `ExtendedRiemannHypothesis_Activation_Transfer_Wall`, `ExtendedRiemannHypothesis_Clock_Bits_Result`, `ExtendedRiemannHypothesis_Resonance_Tangent_Grades`, `ExtendedRiemannHypothesis_Resonance_Tangent_Locate`, `ExtendedRiemannHypothesis_Resonance_Tangent_Multiply`, `ExtendedRiemannHypothesis_Resonance_Tangent_Split`, `ExtendedRiemannHypothesis_Resonance_Tangent_Zones`, `ExtendedRiemannHypothesis_SpectralPrice_Laws`, `ExtendedRiemannHypothesis_TensorRate_CopyLaw`, `ExtendedRiemannHypothesis_TensorRate_Patch`, `ExtendedRiemannHypothesis_TensorRate_Placement`, `ExtendedRiemannHypothesis_TensorRate_Space`.
--
--   **Imports.** It imports the bundles `OAIQ846ER026`, `OAIQ846ER027`, `OAIQ846ER029`, `OAIQ846ER030` and `OAIQ846ER031` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER041` and `OAIQ846ER042`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.law_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_819_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ctrl_add_buffer_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3743_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.goal_bound_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.zone_buffer_q846`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.law_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.mirrorBound_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.zone_buffer_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Definitions.hex_74.hex_16.Def_OAIQ846ER026
import Definitions.hex_86.hex_0c.Def_OAIQ846ER027
import Definitions.hex_55.hex_c3.Def_OAIQ846ER029
import Definitions.hex_9b.hex_67.Def_OAIQ846ER030
import Definitions.hex_cb.hex_f7.Def_OAIQ846ER031

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Raw
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.not_pass _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Passing from a spectral ring to a virtual spectral algebra

For the transfer argument, we'll obtain spectra initially on a ring. Their zero kernel
(the ideal of elements with empty last spectrum) need not be trivial. This file isolates
the quotient step. We'll apply it once, directly on a ring of suitable *sequences* of signals;
thus we don't have to form an explicit quotient at each ultraproduct index.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L B : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}

namespace Spectra

variable [CommRing B] (s : Spectra π L m B)

lemma spec_zero (i : ℕ) : s.spec i 0 = ∅ := by
  apply subset_empty_iff.mp
  rw [← map_zero s.label]
  exact (s.spec_subset_last i).trans (s.spec_kernel (by ext; simp)).subset

/-- The product axiom of r:axioms (failure direction). -/
def Product : Prop :=
  ∀ (i : ℕ) (x y : B) (P : Momentum), P ∈ s.spec i (x * y) →
    ∃ (X Y : Momentum) (a b : ℕ),
      X.SumsTo Y P ∧ X ∈ s.spec (a + 1) x ∧ Y ∈ s.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (X ≠ 0 ∨ Y ≠ 0 → a + b < i)

/-- Components across a cut. We require an additive, scalar-closed relation giving a splitting
of each ring element; we will get actual linear operators after quotienting. -/
structure Split (u : Plane) (b : ℝ) where
  rel : B → B → Prop
  add {x y x' y' : B} : rel x y → rel x' y' → rel (x + x') (y + y')
  scalar (c : R) {x y : B} :
    rel x y → rel (s.label (fun _ => c) * x) (s.label (fun _ => c) * y)
  total (x : B) : ∃ y z, rel y z ∧ y + z = x
  fst (i : ℕ) {x y : B} : rel x y →
    s.spec i x ⊆ s.spec i (x + y) ∩ {P | P.coord u ≤ b}
  snd (i : ℕ) {x y : B} : rel x y →
    s.spec i y ⊆ s.spec i (x + y) ∩ {P | (b : EReal) ≤ P.coord u}

variable {s} {u : Plane} {b : ℝ}

def Split.reverse (d : s.Split (-u) (-b)) : s.Split u b where
  rel x y := d.rel y x
  add h h' := d.add h h'
  scalar c _ _ h := d.scalar c h
  total x := by
    obtain ⟨y, z, h, e⟩ := d.total x
    exact ⟨z, y, h, (add_comm z y).trans e⟩
  fst i x y h := by
    rw [add_comm]
    simpa [Momentum.coord_neg] using! d.snd i h
  snd i x y h := by
    rw [add_comm]
    simpa [Momentum.coord_neg] using! d.fst i h

/-! ### Passing to the quotient

The product rule ensures we have a null ideal. We then get a label map from
`L → k` on the quotient, endowing it with a `k`-algebra structure. Spectra descend
using the addition rule. Any splitting descends too: the total additive relation
becomes single-valued on the quotient because a null input has null components
(by the subset hypotheses); the relation thus supplies linear maps. For most of
the argument we just assume a ring surjection with the given kernel.
-/

def nullIdeal (h : s.Product) : Ideal B where
  carrier := {x | s.spec m x = ∅}
  add_mem' {a b} ha hb := by
    refine subset_empty_iff.mp ((s.spec_add m a b).trans ?_)
    change s.spec m a = ∅ at ha
    change s.spec m b = ∅ at hb
    rw [ha, hb, union_empty]
  zero_mem' := s.spec_zero _
  smul_mem' c x hx := by
    apply subset_empty_iff.mp
    intro P hP
    obtain ⟨_, _, _, _, _, _, hy, _⟩ := h m c x P hP
    exact ((show s.spec m x = ∅ from hx).subset (s.spec_subset_last _ hy)).elim

end Spectra

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Compactness
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compactness argument for transfer from virtual spectral algebras

If the requested tag in Theorem r:interface can't be certified, after *any* inexpensive
program there is a failure. We will realize finite stages of an algebra by such programs,
then obtain a genuine virtual spectral algebra with a failing tag as their limit.

This file proves the passage to the limit. It is independent of programs, prices and tags
on Bose systems. It's a variant of §"A limiting algebra of counterexamples" in which
we develop finite pools of elements stage by stage, rather than working with term syntax.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}

variable {p : Problem R L}

namespace Net

variable (N : Net π m p)

/-! ### Obtaining spectral splittings -/

/-- Strict separation of spectra at almost all finite stages. -/
def Sides (c : N.I → Cut) (x y : N.ring) : Prop :=
  ∀ᶠ i in N.U, (N.st i).s.spec m (x.val i) ⊆ {X | X.coord (c i).u < (c i).b} ∧
    (N.st i).s.spec m (y.val i) ⊆ {X | (c i).b < X.coord (c i).u}

/-! ### Obtaining the product rule -/

end Net

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Gap
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.not_pass _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectra at a fixed gap

We use all signals for the ring of a stage. The properties needing a tap at the
origin (notably the ideal property) are only asserted on that subring; it will
contain the finitely many signals used at the stage.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Bose Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L X : Type} [CommRing R] [Field k] {π : R →+* k}
  {T : Bose R L X} {m : ℕ} {x y : Signal R L X} {i j : ℕ} {P : Momentum}

lemma eq_zero_of_bounded_coord {G : ℝ} (hg : 0 < G)
    (h : ∀ u, P.coord u ≤ G) : P = 0 := by
  have hnu (u : Plane) : P.coord u ≤ 0 := by
    by_contra! hp
    obtain ⟨a, ha, hlt⟩ := EReal.exists_between_coe_real hp
    have ha : 0 < a := EReal.coe_lt_coe_iff.mp ha
    let c := (G + 1) / a
    have hc : (0 : EReal) ≤ c := EReal.coe_le_coe_iff.mpr (by unfold c; positivity)
    have ge : (G + 1 : ℝ) ≤ G := by
      rw [← EReal.coe_le_coe_iff]
      refine le_trans ?_ (h (c • u))
      rw [Momentum.coord_smul, ← show c * a = G + 1 from div_mul_cancel₀ _ ha.ne', EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left hlt.le hc
    linarith
  ext u
  rw [Momentum.zero_coord]
  exact le_antisymm (hnu u) (by simpa [Momentum.coord_neg] using hnu (-u))

namespace Gap

variable (g : Gap π m T)

/-- Points at which no profile at the specified tag clears the gap. -/
def spec (i : ℕ) (x : Signal R L X) : Set Momentum :=
  {P | ∀ f, T.Tag g.p (min i m) x f → f.eval P ≤ g.G}

lemma spec_mono_tag (hij : min i m ≤ min j m) :
    g.spec i x ⊆ g.spec j x :=
  fun _ h f hf => h f (hf.lower hij)

lemma empty_of_const (c : ℝ) (hc : g.G < c) (h : T.Tag g.p (min i m) x (.const c)) :
    g.spec i x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  exact hc.not_ge (by simpa using hp _ h)

def spectra : Spectra π L m (Signal R L X) where
  label := Signal.C.toRingHom
  spec := g.spec
  spec_bot _ := g.empty_of_const (g.G + 1) (lt_add_one _) (by rw [Nat.zero_min]; exact .bottom)
  spec_mono hij _ := g.spec_mono_tag (by omega)
  spec_subset_last _ _ := g.spec_mono_tag (by omega)
  spec_one_subset := by
    intro P hp
    apply eq_zero_of_bounded_coord g.pos
    intro u
    have hu : T.Taps 1 ⟨u, 0⟩ := by
      rw [← map_one Signal.C]
      exact .has (fun _ _ _ => rfl)
    simpa using hp _ (.read (.tap hu))
  spec_add _ x y := by
    intro P hp
    by_contra h
    simp only [mem_union, not_or, spec, mem_ofPred_eq] at h
    push Not at h
    obtain ⟨⟨f, hf, hfx⟩, ⟨f', hf', hfy⟩⟩ := h
    exact (lt_min hfx hfy).not_ge (by simpa using hp _ (hf.add hf'))
  spec_scalar i c x := by
    change g.spec i (algebraMap _ _ c * x) ⊆ _
    rw [← Algebra.smul_def]
    exact fun _ hp f hf => hp f (hf.smul c)
  spec_kernel hk := g.empty_of_const (g.G + 1) (lt_add_one _) (.dvd (g.kernel_signal hk))

end Gap

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Cell
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Localizing in cut arrangements

Each signal of interest at a stage will be *resolved*: a sum of pieces localized to
cells of the given cut arrangement. Localization is witnessed by a high-sided convex
profile tapped on the piece.

We prove the approximate product axiom for resolved signals by picking a piece of
each factor, then

* counting tags at these two pieces, with extra control for a noncentral piece;
* locating these pieces along a momentum splitting, using the infimal convolution
  tapped on the product.

This is the finite part of §"Recovering multiplication at the same momenta".
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set Bose

variable {C : Finset Cut} {s t : Set C} {P Q : Momentum}

open scoped Classical in
/-- Strict membership in the sign cell, encoded by which cuts we're to the right of. -/
def Fits (s : Set C) (P : Momentum) : Prop :=
  ∀ c : C, if c ∈ s then c.val.b < P.coord c.val.u else P.coord c.val.u < c.val.b

variable {R k L X Y : Type} [CommRing R] [Field k] {π : R →+* k}
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {m i : ℕ}
  {g : Gap π m T} {H : ℝ}
  {x y : Signal R L X}

/-- Localized via a nonnegative, high-sided convex profile. Off center we also have
vanishing of the polynomial constant term, for using the two-tag product rule. -/
structure Localized (T : Bose R L X) (H : ℝ) (s : Set C) (x : Signal R L X) : Prop where
  witness : ∃ f, T.Tapped x f ∧ 0 ≤ f ∧ ∀ P, f.eval P ≤ H → Fits s P
  vanishes : s ≠ ∅ → ∀ l, MvPolynomial.constantCoeff (x l) = 0

/-- A decomposition into localized pieces. -/
structure Resolution (T : Bose R L X) (H : ℝ) (x : Signal R L X)
    (u : Set C → Signal R L X) : Prop where
  sum : ∑ s, u s = x
  loc (s : Set C) : Localized T H s (u s)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Wall
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Thin walls

For the split in r:cutmask, use masks whose clauses achieve walls around the sign
cells of the arrangement. At each point outside the cuts, as we steepen the walls
the minimum wall is eventually low. This gives low cost; instead of estimating
the rate as in the paper we simply apply dominated convergence for a measure
majorizing the Bose measures of all scales.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Filter Set Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

/-- A wall for each sign cell; a mask achieving those walls. Multiple clauses are
allowed on the same cell; we'll combine them after applying the mask. -/
structure WallMask (C : Finset Cut) (H : ℝ) where
  M : Mask
  assign : Option M.Y → Set C
  wall : Set C → PL
  convex (s) : (wall s).Cvx
  high (s) (P) : (wall s).eval P ≤ H → Fits s P
  nonneg {s} (hs : s ≠ ∅) : 0 ≤ wall s
  le_clause (c) : wall (assign c) ≤ M.clause c
  neg : M.profile 0 < 0

namespace WallMask

variable {C : Finset Cut}

open scoped Classical in
/-- Positive on the wrong side. -/
def residual (s : Set C) (c : C) : PL :=
  let q := (Pair.mk c.val.u (-c.val.b)).pl
  if c ∈ s then -q else q

variable [Nonempty C] {s : Set C}

/-- Max violation; negative in the desired strict cell. -/
def violation (s : Set C) : PL := finSup (residual s)

omit [Nonempty C] in
def sign (C : Finset Cut) (x : Plane) : Set C :=
  {c | c.val.b < ⟪c.val.u, x⟫}

def steep (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  (n : ℝ) • violation s + PL.const (H + 1)

open scoped Classical in
def target (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  if s = ∅ then steep H n s else steep H n s ⊔ 0

/-! ### Applying the mask -/

end WallMask

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Pools
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building pools of resolved signals

Starting from any finite set of signals tapped at the origin, we can build, to
any finite depth, increasing pools supporting basic ring operations and resolution
into prescribed cells. This is done by inexpensive mask additions.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Bose Set

variable {R L X Y : Type} [CommRing R] {T : Bose R L X}
  {C : Finset Cut} {H : ℝ}
  {S S' : Set (Signal R L X)}

/-- One step: the next pool supports ring operations and resolution (including all
partial sums) out of the current one. -/
structure Step (T : Bose R L X) (C : Finset Cut) (H : ℝ) (S S' : Set (Signal R L X)) : Prop where
  subset : S ⊆ S'
  operations (x : Signal R L X) (hx : x ∈ S) (y : Signal R L X) (hy : y ∈ S) :
    -x ∈ S' ∧ x + y ∈ S' ∧ x * y ∈ S'
  resolve (x : Signal R L X) (hx : x ∈ S) :
    ∃ u : Set C → Signal R L X,
      Resolution T H x u ∧ ∀ A : Finset (Set C), ∑ s ∈ A, u s ∈ S'

/-- Finiteness and origin taps. -/
structure Pool (T : Bose R L X) (S : Set (Signal R L X)) : Prop where
  finite : S.Finite
  taps : ∀ x ∈ S, T.Taps x 0

/-- Chain of pools to a specified depth. We only record the step properties;
the construction also ensures finiteness and origin taps at each step. -/
structure Chain (T : Bose R L X) (C : Finset Cut) (H : ℝ) (d : ℕ)
    (S : Set (Signal R L X)) where
  pool : ℕ → Set (Signal R L X)
  start : pool 0 = S
  mono : Monotone pool
  step : ∀ j < d, Step T C H (pool j) (pool (j + 1))

def Chain.cons {d : ℕ} (h : Step T C H S S') (c : Chain T C H d S') :
    Chain T C H (d + 1) S where
  pool j := Nat.casesOn j S c.pool
  start := rfl
  mono := by
    apply monotone_nat_of_le_succ
    rintro (_ | j)
    · exact h.subset.trans c.start.ge
    · exact c.mono (Nat.le_succ j)
  step := by
    rintro (_ | j) hj
    · change Step _ _ _ _ (c.pool 0)
      rw [c.start]
      exact h
    · exact c.step j (Nat.lt_of_succ_lt_succ hj)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Statement
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Statement: transfer from virtual spectral algebras
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

/-- Transfer theorem (r:interface, with our certificate rules).

Goal: certify the label signal `z` at tag `n` on a profile clearing `g` on
`D`, via arbitrarily cheap virtual programs.

Suffices to show, for each `P ∈ D`, that `z` passes tag `n` there in all virtual
spectral algebras over the residue field which respect the initial constraints:
with constant gap `g P`, each tag on a label signal passes wherever a corresponding
certified profile clears this gap.

`π` is reduction; we just need a surjection onto a field, such that elements
reducing to zero are multiples of p.
-/
def Theorem : Prop :=
  ∀ {R k L X : Type} [CommRing R] [Field k] [Finite X] (T : Bose R L X)
    (π : R →+* k) (_ : Function.Surjective π)
    {p m : ℕ} (_ : ∀ x : R, π x = 0 → (p : R) ∣ x)
    (z : L → R) {n : ℕ} (_ : n ≤ m)
    (D : Set Momentum) (_ : IsCompact D)
    (g : Momentum → ℝ) (_ : ContinuousOn g D) (_ : ∀ P ∈ D, 0 < g P),
    (∀ P ∈ D, ∀ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      (∀ y i f, T.Tag p i (Signal.C y) f →
        ∀ Q, (g P : EReal) < f.eval Q → A.Pass i (φ (π ∘ y)) Q) →
      A.Pass n (φ (π ∘ z)) P) →
    T.VTag p n z (fun f => ∀ P ∈ D, (g P : EReal) < f.eval P)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Main
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer theorem proof

Reduce failure to cheaply certify to failure in some virtual spectral algebra.
We build stages from the finite-depth pool construction, and apply compactness.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Bose Set

variable {R k L X : Type} [CommRing R] [Field k] {T : Bose R L X}
  {π : R →+* k} {p m : ℕ}
  {D : Set Momentum} {g : Momentum → ℝ}

/-- Ask for a failing momentum, subject to the constraint that every point
of a label spectrum should be low on each corresponding certificate. -/
def problem (T : Bose R L X) (p n : ℕ) (z : L → R)
    (hD : IsCompact D) (hg : ContinuousOn g D) : Problem R L where
  D := D
  closed := hD.isClosed
  z := z
  n := n
  constraint y i P Q := ∀ f, T.Tag p i (Signal.C y) f → P ∈ D ∧ f.eval Q ≤ g P
  closed_constraint y i := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun f => isClosed_iInter fun _ =>
      (hD.isClosed.preimage continuous_fst).isClosed_le
        (f.continuous_eval.comp continuous_snd).continuousOn
        (continuous_coe_real_ereal.comp_continuousOn
          (hg.comp continuousOn_fst (fun _ h => h)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Result
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low signals shared by the jobs

This is the bit decomposition, padding tensor extension and preparation of low
signals (including price and budget), as in the ERH manuscript. See also
`Statement`, `Expansion`, `Chunks` in this directory.

Our variant begins with the entries **already** localized; it is the seed
provider who has split at sector walls. Thus we arrange the wall here as a
pure overlap bound: regardless of momentum, at most two entries can have
small support in that direction.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open NumberField Filter OAI.NumberTheory.Transcendence.Tensor Primes
open scoped Classical

namespace Bits.Build

/-! ### Angular budget -/

@[reducible] noncomputable def ec8799_3341_1_25 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_5 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec8799_3341_1_26 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_5 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec8799_3341_1_29 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_5 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec8799_3341_1_44 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_37

@[reducible] noncomputable def ec8799_3341_1_61 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_25 p)

@[reducible] noncomputable def ec8799_3341_1_72 :
    Nat :=
  ec8799_3341_1_44 (nat_lit 1)

@[reducible] noncomputable def ec8799_3341_1_73 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_26 p)

@[reducible] noncomputable def ec8799_3341_1_74 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_29 p)

@[reducible] noncomputable def ec8799_3341_1_92 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec8799_3341_1_72

@[reducible] noncomputable def ec8799_3341_1_93 :
    Nat :=
  ec8799_3341_1_40 ec8799_3341_1_11

@[reducible] noncomputable def ec8799_3341_1_99 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec8799_3341_1_73 p)

@[reducible] noncomputable def ec8799_3341_1_126 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_70 (ec8799_3341_1_2 Bit ec_h1) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec8799_3341_1_131 :
    Nat :=
  ec8799_3341_1_79 ec8799_3341_1_30

@[reducible] noncomputable def ec8799_3341_1_133 :
    Nat :=
  ec8799_3341_1_77 ec8799_3341_1_30

@[reducible] noncomputable def ec8799_3341_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_109

@[reducible] noncomputable def ec8799_3341_1_135 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_58 (ec8799_3341_1_61 p)

@[reducible] noncomputable def ec8799_3341_1_136 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_121 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec8799_3341_1_137 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 499)) ec8799_3341_1_113

@[reducible] noncomputable def ec8799_3341_1_138 :
    Nat :=
  ec8799_3341_1_4 ec8799_3341_1_110

@[reducible] noncomputable def ec8799_3341_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_134

@[reducible] noncomputable def ec8799_3341_1_141 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_5 (ec8799_3341_1_126 Bit ec_h1 p)

@[reducible] noncomputable def ec8799_3341_1_142 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3341_1_121 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) C

@[reducible] noncomputable def ec8799_3341_1_143 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3341_1_133

@[reducible] noncomputable def ec8799_3341_1_150 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_123 (ec8799_3341_1_25 p)

@[reducible] noncomputable def ec8799_3341_1_151 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_141 Bit ec_h1 p)

@[reducible] noncomputable def ec8799_3341_1_153 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_123 (ec8799_3341_1_26 p)

@[reducible] noncomputable def ec8799_3341_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_140

@[reducible] noncomputable def ec8799_3341_1_156 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3341_1_150 p C

@[reducible] noncomputable def ec8799_3341_1_157 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_58 (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p)

@[reducible] noncomputable def ec8799_3341_1_158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec8799_3341_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec8799_3341_1_6 ec8799_3341_1_20 ec8799_3341_1_94

@[reducible] noncomputable def ec8799_3341_1_159 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3341_1_5 (ec8799_3341_1_142 p C)

@[reducible] noncomputable def ec8799_3341_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec8799_3341_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec8799_3341_1_11 ec8799_3341_1_19 ec8799_3341_1_101

@[reducible] noncomputable def ec8799_3341_1_161 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3341_1_120 C (ec8799_3341_1_61 p)

@[reducible] noncomputable def ec8799_3341_1_164 :
    Nat :=
  Nat.add ec8799_3341_1_105 ec8799_3341_1_93

@[reducible] noncomputable def ec8799_3341_1_165 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_136 p ec8799_3341_1_36

@[reducible] noncomputable def ec8799_3341_1_166 :
    Nat :=
  Nat.add ec8799_3341_1_112 ec8799_3341_1_63

@[reducible] noncomputable def ec8799_3341_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_154

@[reducible] noncomputable def ec8799_3341_1_168 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_136 p ec8799_3341_1_32

@[reducible] noncomputable def ec8799_3341_1_169 :
    Nat :=
  Nat.add ec8799_3341_1_92 ec8799_3341_1_106

@[reducible] noncomputable def ec8799_3341_1_170 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_135 p ec8799_3341_1_41

@[reducible] noncomputable def ec8799_3341_1_171 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_156 p C)

@[reducible] noncomputable def ec8799_3341_1_172 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_70 n (ec8799_3341_1_126 Bit ec_h1 p)

@[reducible] noncomputable def ec8799_3341_1_173 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_159 p C)

@[reducible] noncomputable def ec8799_3341_1_174 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_157 Bit ec_h1 p)

@[reducible] noncomputable def ec8799_3341_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_167

@[reducible] noncomputable def ec8799_3341_1_178 :
    Nat :=
  Nat.add ec8799_3341_1_100 ec8799_3341_1_119

@[reducible] noncomputable def ec8799_3341_1_180 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_5 (ec8799_3341_1_168 p)

@[reducible] noncomputable def ec8799_3341_1_181 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_153 p ec8799_3341_1_32

@[reducible] noncomputable def ec8799_3341_1_182 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_153 p ec8799_3341_1_36

@[reducible] noncomputable def ec8799_3341_1_183 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_5 (ec8799_3341_1_165 p)

@[reducible] noncomputable def ec8799_3341_1_184 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_135 p ec8799_3341_1_81

@[reducible] noncomputable def ec8799_3341_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_176

@[reducible] noncomputable def ec8799_3341_1_188 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_5 (ec8799_3341_1_172 Bit ec_h1 p n)

@[reducible] noncomputable def ec8799_3341_1_191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec8799_3341_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec8799_3341_1_8 ec8799_3341_1_82 ec8799_3341_1_117

@[reducible] noncomputable def ec8799_3341_1_192 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_181 p)

@[reducible] noncomputable def ec8799_3341_1_193 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_182 p)

@[reducible] noncomputable def ec8799_3341_1_195 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_183 p)

@[reducible] noncomputable def ec8799_3341_1_196 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_180 p)

@[reducible] noncomputable def ec8799_3341_1_200 :
    Nat :=
  Nat.add ec8799_3341_1_118 ec8799_3341_1_131

@[reducible] noncomputable def ec8799_3341_1_201 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_188 Bit ec_h1 p n)

@[reducible] noncomputable def ec8799_3341_1_202 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_3341_1_22 ec8799_3341_1_160

@[reducible] noncomputable def ec8799_3341_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_185

@[reducible] noncomputable def ec8799_3341_1_206 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_114 n (ec8799_3341_1_141 Bit ec_h1 p)

@[reducible] noncomputable def ec8799_3341_1_207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec8799_3341_1_179 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec8799_3341_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_203

@[reducible] noncomputable def ec8799_3341_1_209 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_206 Bit ec_h1 p n)

@[reducible] noncomputable def ec8799_3341_1_211 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_58 (ec8799_3341_1_141 Bit ec_h1 p) ec8799_3341_1_41

@[reducible] noncomputable def ec8799_3341_1_212 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) (nat_lit 1) (ec8799_3341_1_192 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2004))

@[reducible] noncomputable def ec8799_3341_1_213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec8799_3341_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec8799_3341_1_30 ec8799_3341_1_19 ec8799_3341_1_158

@[reducible] noncomputable def ec8799_3341_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_208

@[reducible] noncomputable def ec8799_3341_1_216 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3341_1_135 p (ec8799_3341_1_146 C)

@[reducible] noncomputable def ec8799_3341_1_219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_3341_1_37 ec8799_3341_1_191

@[reducible] noncomputable def ec8799_3341_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_214

@[reducible] noncomputable def ec8799_3341_1_225 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3341_1_120 C (ec8799_3341_1_170 p)

@[reducible] noncomputable def ec8799_3341_1_227 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec8799_3341_1_216 p C)

@[reducible] noncomputable def ec8799_3341_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_224

@[reducible] noncomputable def ec8799_3341_1_231 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_5 (ec8799_3341_1_70 (ec8799_3341_1_7 X ec_h0) (ec8799_3341_1_172 Bit ec_h1 p n))

@[reducible] noncomputable def ec8799_3341_1_233 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n)

@[reducible] noncomputable def ec8799_3341_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_230

@[reducible] noncomputable def ec8799_3341_1_236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec8799_3341_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec8799_3341_1_12 ec8799_3341_1_18 ec8799_3341_1_207

@[reducible] noncomputable def ec8799_3341_1_237 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_132 X ec_h0 (ec8799_3341_1_188 Bit ec_h1 p n)

@[reducible] noncomputable def ec8799_3341_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_235

@[reducible] noncomputable def ec8799_3341_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_14 ec8799_3341_1_179 ec8799_3341_1_116

@[reducible] noncomputable def ec8799_3341_1_240 :
    Nat :=
  Nat.add ec8799_3341_1_200 ec8799_3341_1_115

@[reducible] noncomputable def ec8799_3341_1_241 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_237 X Bit ec_h0 ec_h1 p n)

@[reducible] noncomputable def ec8799_3341_1_242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213

@[reducible] noncomputable def ec8799_3341_1_247 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_132 X ec_h0 (ec8799_3341_1_206 Bit ec_h1 p n)

@[reducible] noncomputable def ec8799_3341_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_238

@[reducible] noncomputable def ec8799_3341_1_251 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_114 n (ec8799_3341_1_211 Bit ec_h1 p)

@[reducible] noncomputable def ec8799_3341_1_253 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) ec8799_3341_1_10) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) ec8799_3341_1_10 (ec8799_3341_1_73 p) (ec8799_3341_1_212 p)

@[reducible] noncomputable def ec8799_3341_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_249

@[reducible] noncomputable def ec8799_3341_1_255 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_161 p C) (ec8799_3341_1_184 p)

@[reducible] noncomputable def ec8799_3341_1_256 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_194 X ec_h0 n (ec8799_3341_1_157 Bit ec_h1 p)

@[reducible] noncomputable def ec8799_3341_1_257 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3341_1_234 C (ec8799_3341_1_61 p)

@[reducible] noncomputable def ec8799_3341_1_258 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3341_1_150 p (ec8799_3341_1_197 C)

@[reducible] noncomputable def ec8799_3341_1_261 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec8799_3341_1_35 ec8799_3341_1_236

@[reducible] noncomputable def ec8799_3341_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_254

@[reducible] noncomputable def ec8799_3341_1_264 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_258 p C)

@[reducible] noncomputable def ec8799_3341_1_265 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3341_1_135 p (ec8799_3341_1_221 C)

@[reducible] noncomputable def ec8799_3341_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_263

@[reducible] noncomputable def ec8799_3341_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_266

@[reducible] noncomputable def ec8799_3341_1_269 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2004) ec8799_3341_1_33 (ec8799_3341_1_253 p)

@[reducible] noncomputable def ec8799_3341_1_274 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_31 ec8799_3341_1_16 ec8799_3341_1_239

@[reducible] noncomputable def ec8799_3341_1_275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_268

@[reducible] noncomputable def ec8799_3341_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_275

@[reducible] noncomputable def ec8799_3341_1_278 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_132 X ec_h0 (ec8799_3341_1_251 Bit ec_h1 p n)

@[reducible] noncomputable def ec8799_3341_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_277

@[reducible] noncomputable def ec8799_3341_1_280 :
    Nat :=
  Nat.add ec8799_3341_1_143 ec8799_3341_1_240

@[reducible] noncomputable def ec8799_3341_1_281 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_114 n (ec8799_3341_1_258 p C)

@[reducible] noncomputable def ec8799_3341_1_283 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_281 p C n)

@[reducible] noncomputable def ec8799_3341_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_279

@[reducible] noncomputable def ec8799_3341_1_285 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3341_1_234 C (ec8799_3341_1_170 p)

@[reducible] noncomputable def ec8799_3341_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_284

@[reducible] noncomputable def ec8799_3341_1_287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_286

@[reducible] noncomputable def ec8799_3341_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_287

@[reducible] noncomputable def ec8799_3341_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_66) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_66 ec8799_3341_1_18 ec8799_3341_1_274

@[reducible] noncomputable def ec8799_3341_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_288

@[reducible] noncomputable def ec8799_3341_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_290

@[reducible] noncomputable def ec8799_3341_1_292 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291

@[reducible] noncomputable def ec8799_3341_1_294 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291

@[reducible] noncomputable def ec8799_3341_1_295 :
    Nat :=
  ec8799_3341_1_292 (nat_lit 1)

@[reducible] noncomputable def ec8799_3341_1_296 :
    Nat :=
  ec8799_3341_1_294 (nat_lit 1)

@[reducible] noncomputable def ec8799_3341_1_297 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3341_1_295

@[reducible] noncomputable def ec8799_3341_1_298 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_14

@[reducible] noncomputable def ec8799_3341_1_299 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_14

@[reducible] noncomputable def ec8799_3341_1_300 :
    Nat :=
  Nat.mul (nat_lit 594) ec8799_3341_1_298

@[reducible] noncomputable def ec8799_3341_1_301 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_31

@[reducible] noncomputable def ec8799_3341_1_302 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_31

@[reducible] noncomputable def ec8799_3341_1_303 :
    Nat :=
  ec8799_3341_1_0 ec8799_3341_1_297

@[reducible] noncomputable def ec8799_3341_1_304 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_66

@[reducible] noncomputable def ec8799_3341_1_305 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_66

@[reducible] noncomputable def ec8799_3341_1_306 :
    Nat :=
  Nat.mul (nat_lit 6) ec8799_3341_1_301

@[reducible] noncomputable def ec8799_3341_1_307 :
    Nat :=
  Nat.mul (nat_lit 6) ec8799_3341_1_305

@[reducible] noncomputable def ec8799_3341_1_308 :
    Nat :=
  Nat.mul (nat_lit 256) ec8799_3341_1_304

@[reducible] noncomputable def ec8799_3341_1_309 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_96

@[reducible] noncomputable def ec8799_3341_1_310 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_96

@[reducible] noncomputable def ec8799_3341_1_311 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_109

@[reducible] noncomputable def ec8799_3341_1_312 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_109

@[reducible] noncomputable def ec8799_3341_1_313 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_134

@[reducible] noncomputable def ec8799_3341_1_314 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_134

@[reducible] noncomputable def ec8799_3341_1_315 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_140

@[reducible] noncomputable def ec8799_3341_1_316 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_140

@[reducible] noncomputable def ec8799_3341_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_96) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_96 ec8799_3341_1_107 ec8799_3341_1_289

@[reducible] noncomputable def ec8799_3341_1_318 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_154

@[reducible] noncomputable def ec8799_3341_1_319 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_154

@[reducible] noncomputable def ec8799_3341_1_321 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_167

@[reducible] noncomputable def ec8799_3341_1_322 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_167

@[reducible] noncomputable def ec8799_3341_1_323 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_176

@[reducible] noncomputable def ec8799_3341_1_324 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_176

@[reducible] noncomputable def ec8799_3341_1_325 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_185

@[reducible] noncomputable def ec8799_3341_1_326 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_185

@[reducible] noncomputable def ec8799_3341_1_328 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_203

@[reducible] noncomputable def ec8799_3341_1_329 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_203

@[reducible] noncomputable def ec8799_3341_1_330 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_208

@[reducible] noncomputable def ec8799_3341_1_331 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_208

@[reducible] noncomputable def ec8799_3341_1_332 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_214

@[reducible] noncomputable def ec8799_3341_1_333 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_214

@[reducible] noncomputable def ec8799_3341_1_335 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_224

@[reducible] noncomputable def ec8799_3341_1_336 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_224

@[reducible] noncomputable def ec8799_3341_1_337 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_230

@[reducible] noncomputable def ec8799_3341_1_338 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_230

@[reducible] noncomputable def ec8799_3341_1_339 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_235

@[reducible] noncomputable def ec8799_3341_1_340 :
    Nat :=
  Nat.mul (nat_lit 3) ec8799_3341_1_338

@[reducible] noncomputable def ec8799_3341_1_341 :
    Nat :=
  Nat.mul (nat_lit 500) ec8799_3341_1_337

@[reducible] noncomputable def ec8799_3341_1_342 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_235

@[reducible] noncomputable def ec8799_3341_1_343 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_109 (ec8799_3341_1_74 p) ec8799_3341_1_317

@[reducible] noncomputable def ec8799_3341_1_345 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_238

@[reducible] noncomputable def ec8799_3341_1_346 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_238

@[reducible] noncomputable def ec8799_3341_1_347 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_249

@[reducible] noncomputable def ec8799_3341_1_348 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_249

@[reducible] noncomputable def ec8799_3341_1_349 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3341_1_346

@[reducible] noncomputable def ec8799_3341_1_350 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_254

@[reducible] noncomputable def ec8799_3341_1_351 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_254

@[reducible] noncomputable def ec8799_3341_1_352 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3167)) ec8799_3341_1_349

@[reducible] noncomputable def ec8799_3341_1_353 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_263

@[reducible] noncomputable def ec8799_3341_1_354 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_263

@[reducible] noncomputable def ec8799_3341_1_355 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_266

@[reducible] noncomputable def ec8799_3341_1_356 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_266

@[reducible] noncomputable def ec8799_3341_1_357 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_268

@[reducible] noncomputable def ec8799_3341_1_358 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_268

@[reducible] noncomputable def ec8799_3341_1_359 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_275

@[reducible] noncomputable def ec8799_3341_1_360 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_275

@[reducible] noncomputable def ec8799_3341_1_361 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_277

@[reducible] noncomputable def ec8799_3341_1_363 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_277

@[reducible] noncomputable def ec8799_3341_1_364 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_279

@[reducible] noncomputable def ec8799_3341_1_365 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_279

@[reducible] noncomputable def ec8799_3341_1_366 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_284

@[reducible] noncomputable def ec8799_3341_1_367 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_284

@[reducible] noncomputable def ec8799_3341_1_368 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_286

@[reducible] noncomputable def ec8799_3341_1_369 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_286

@[reducible] noncomputable def ec8799_3341_1_370 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_287

@[reducible] noncomputable def ec8799_3341_1_371 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_287

@[reducible] noncomputable def ec8799_3341_1_372 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_288

@[reducible] noncomputable def ec8799_3341_1_373 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_288

@[reducible] noncomputable def ec8799_3341_1_374 :
    Nat :=
  ec8799_3341_1_292 ec8799_3341_1_290

@[reducible] noncomputable def ec8799_3341_1_375 :
    Nat :=
  Nat.mul (nat_lit 100) ec8799_3341_1_373

@[reducible] noncomputable def ec8799_3341_1_376 :
    Nat :=
  ec8799_3341_1_294 ec8799_3341_1_290

@[reducible] noncomputable def ec8799_3341_1_378 :
    Nat :=
  Nat.add ec8799_3341_1_296 ec8799_3341_1_299

@[reducible] noncomputable def ec8799_3341_1_379 :
    Nat :=
  ec8799_3341_1_0 ec8799_3341_1_378

@[reducible] noncomputable def ec8799_3341_1_380 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_134) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_134 (ec8799_3341_1_196 p) (ec8799_3341_1_343 p)

@[reducible] noncomputable def ec8799_3341_1_381 :
    Nat :=
  Nat.add ec8799_3341_1_298 ec8799_3341_1_302

@[reducible] noncomputable def ec8799_3341_1_382 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9599231)) ec8799_3341_1_381

@[reducible] noncomputable def ec8799_3341_1_383 :
    Nat :=
  Nat.add ec8799_3341_1_300 ec8799_3341_1_308

@[reducible] noncomputable def ec8799_3341_1_384 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 37496)) ec8799_3341_1_383

@[reducible] noncomputable def ec8799_3341_1_385 :
    Nat :=
  Nat.add ec8799_3341_1_310 ec8799_3341_1_311

@[reducible] noncomputable def ec8799_3341_1_386 :
    Nat :=
  ec8799_3341_1_3 ec8799_3341_1_385

@[reducible] noncomputable def ec8799_3341_1_388 :
    Nat :=
  Nat.add ec8799_3341_1_329 ec8799_3341_1_309

@[reducible] noncomputable def ec8799_3341_1_389 :
    Nat :=
  Nat.add ec8799_3341_1_306 ec8799_3341_1_333

@[reducible] noncomputable def ec8799_3341_1_390 :
    Nat :=
  ec8799_3341_1_3 ec8799_3341_1_388

@[reducible] noncomputable def ec8799_3341_1_391 :
    Nat :=
  Nat.add ec8799_3341_1_307 ec8799_3341_1_332

@[reducible] noncomputable def ec8799_3341_1_392 :
    Nat :=
  Nat.add ec8799_3341_1_324 ec8799_3341_1_322

@[reducible] noncomputable def ec8799_3341_1_393 :
    Nat :=
  ec8799_3341_1_3 ec8799_3341_1_391

@[reducible] noncomputable def ec8799_3341_1_394 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_392

@[reducible] noncomputable def ec8799_3341_1_395 :
    Nat :=
  Nat.add ec8799_3341_1_312 ec8799_3341_1_338

@[reducible] noncomputable def ec8799_3341_1_396 :
    Nat :=
  Nat.add ec8799_3341_1_336 ec8799_3341_1_314

@[reducible] noncomputable def ec8799_3341_1_397 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_140) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_140 (ec8799_3341_1_173 p C) (ec8799_3341_1_380 p)

@[reducible] noncomputable def ec8799_3341_1_398 :
    Nat :=
  ec8799_3341_1_3 ec8799_3341_1_395

@[reducible] noncomputable def ec8799_3341_1_399 :
    Nat :=
  ec8799_3341_1_9 ec8799_3341_1_396

@[reducible] noncomputable def ec8799_3341_1_400 :
    Nat :=
  Nat.add ec8799_3341_1_316 ec8799_3341_1_342

@[reducible] noncomputable def ec8799_3341_1_401 :
    Nat :=
  Nat.add ec8799_3341_1_325 ec8799_3341_1_330

@[reducible] noncomputable def ec8799_3341_1_402 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_400

@[reducible] noncomputable def ec8799_3341_1_403 :
    Nat :=
  Nat.add ec8799_3341_1_319 ec8799_3341_1_348

@[reducible] noncomputable def ec8799_3341_1_404 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_403

@[reducible] noncomputable def ec8799_3341_1_405 :
    Nat :=
  Nat.add ec8799_3341_1_355 ec8799_3341_1_315

@[reducible] noncomputable def ec8799_3341_1_406 :
    Nat :=
  Nat.add ec8799_3341_1_313 ec8799_3341_1_360

@[reducible] noncomputable def ec8799_3341_1_407 :
    Nat :=
  Nat.add ec8799_3341_1_321 ec8799_3341_1_353

@[reducible] noncomputable def ec8799_3341_1_408 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_405

@[reducible] noncomputable def ec8799_3341_1_409 :
    Nat :=
  ec8799_3341_1_9 ec8799_3341_1_406

@[reducible] noncomputable def ec8799_3341_1_410 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_407

@[reducible] noncomputable def ec8799_3341_1_411 :
    Nat :=
  Nat.add ec8799_3341_1_341 ec8799_3341_1_335

@[reducible] noncomputable def ec8799_3341_1_412 :
    Nat :=
  Nat.add ec8799_3341_1_350 ec8799_3341_1_331

@[reducible] noncomputable def ec8799_3341_1_413 :
    Nat :=
  ec8799_3341_1_9 ec8799_3341_1_411

@[reducible] noncomputable def ec8799_3341_1_414 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_412

@[reducible] noncomputable def ec8799_3341_1_415 :
    Nat :=
  Nat.add ec8799_3341_1_339 ec8799_3341_1_346

@[reducible] noncomputable def ec8799_3341_1_416 :
    Nat :=
  Nat.add ec8799_3341_1_368 ec8799_3341_1_318

@[reducible] noncomputable def ec8799_3341_1_417 :
    Nat :=
  Nat.add ec8799_3341_1_347 ec8799_3341_1_340

@[reducible] noncomputable def ec8799_3341_1_418 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_415

@[reducible] noncomputable def ec8799_3341_1_419 :
    Nat :=
  Nat.add ec8799_3341_1_326 ec8799_3341_1_365

@[reducible] noncomputable def ec8799_3341_1_420 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_417

@[reducible] noncomputable def ec8799_3341_1_421 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_416

@[reducible] noncomputable def ec8799_3341_1_422 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_154) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_154 (ec8799_3341_1_195 p) (ec8799_3341_1_397 p C)

@[reducible] noncomputable def ec8799_3341_1_423 :
    Nat :=
  Nat.add ec8799_3341_1_369 ec8799_3341_1_338

@[reducible] noncomputable def ec8799_3341_1_424 :
    Nat :=
  Nat.add ec8799_3341_1_356 ec8799_3341_1_358

@[reducible] noncomputable def ec8799_3341_1_425 :
    Nat :=
  Nat.add ec8799_3341_1_357 ec8799_3341_1_363

@[reducible] noncomputable def ec8799_3341_1_426 :
    Nat :=
  Nat.add ec8799_3341_1_345 ec8799_3341_1_376

@[reducible] noncomputable def ec8799_3341_1_427 :
    Nat :=
  Nat.add ec8799_3341_1_370 ec8799_3341_1_351

@[reducible] noncomputable def ec8799_3341_1_428 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_425

@[reducible] noncomputable def ec8799_3341_1_429 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_427

@[reducible] noncomputable def ec8799_3341_1_430 :
    Nat :=
  Nat.add ec8799_3341_1_364 ec8799_3341_1_366

@[reducible] noncomputable def ec8799_3341_1_431 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_430

@[reducible] noncomputable def ec8799_3341_1_432 :
    Nat :=
  Nat.add ec8799_3341_1_359 ec8799_3341_1_374

@[reducible] noncomputable def ec8799_3341_1_433 :
    Nat :=
  ec8799_3341_1_9 ec8799_3341_1_432

@[reducible] noncomputable def ec8799_3341_1_434 :
    Nat :=
  Nat.add ec8799_3341_1_375 ec8799_3341_1_371

@[reducible] noncomputable def ec8799_3341_1_435 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_434

@[reducible] noncomputable def ec8799_3341_1_436 :
    Nat :=
  Nat.add ec8799_3341_1_389 ec8799_3341_1_328

@[reducible] noncomputable def ec8799_3341_1_437 :
    Nat :=
  ec8799_3341_1_3 ec8799_3341_1_436

@[reducible] noncomputable def ec8799_3341_1_438 :
    Nat :=
  Nat.add ec8799_3341_1_401 ec8799_3341_1_323

@[reducible] noncomputable def ec8799_3341_1_439 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_438

@[reducible] noncomputable def ec8799_3341_1_440 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_167) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_167 (ec8799_3341_1_233 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_422 p C)

@[reducible] noncomputable def ec8799_3341_1_441 :
    Nat :=
  Nat.add ec8799_3341_1_421 ec8799_3341_1_303

@[reducible] noncomputable def ec8799_3341_1_442 :
    Nat :=
  Nat.add ec8799_3341_1_408 ec8799_3341_1_352

@[reducible] noncomputable def ec8799_3341_1_443 :
    Nat :=
  Nat.add ec8799_3341_1_379 ec8799_3341_1_399

@[reducible] noncomputable def ec8799_3341_1_444 :
    Nat :=
  Nat.add ec8799_3341_1_384 ec8799_3341_1_390

@[reducible] noncomputable def ec8799_3341_1_445 :
    Nat :=
  Nat.add ec8799_3341_1_361 ec8799_3341_1_419

@[reducible] noncomputable def ec8799_3341_1_446 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_445

@[reducible] noncomputable def ec8799_3341_1_447 :
    Nat :=
  Nat.add ec8799_3341_1_354 ec8799_3341_1_424

@[reducible] noncomputable def ec8799_3341_1_448 :
    Nat :=
  Nat.add ec8799_3341_1_386 ec8799_3341_1_398

@[reducible] noncomputable def ec8799_3341_1_449 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_447

@[reducible] noncomputable def ec8799_3341_1_450 :
    Nat :=
  Nat.add ec8799_3341_1_367 ec8799_3341_1_423

@[reducible] noncomputable def ec8799_3341_1_451 :
    Nat :=
  ec8799_3341_1_13 ec8799_3341_1_450

@[reducible] noncomputable def ec8799_3341_1_452 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_176) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_176 (ec8799_3341_1_283 p C n) (ec8799_3341_1_440 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_453 :
    Nat :=
  Nat.add ec8799_3341_1_426 ec8799_3341_1_372

@[reducible] noncomputable def ec8799_3341_1_454 :
    Nat :=
  ec8799_3341_1_9 ec8799_3341_1_453

@[reducible] noncomputable def ec8799_3341_1_455 :
    Nat :=
  Nat.add ec8799_3341_1_402 ec8799_3341_1_404

@[reducible] noncomputable def ec8799_3341_1_456 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_185) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_185 (ec8799_3341_1_54 n) (ec8799_3341_1_452 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_457 :
    Nat :=
  Nat.add ec8799_3341_1_433 ec8799_3341_1_382

@[reducible] noncomputable def ec8799_3341_1_458 :
    Nat :=
  Nat.add ec8799_3341_1_410 ec8799_3341_1_413

@[reducible] noncomputable def ec8799_3341_1_459 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_203) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_203 ec8799_3341_1_20 (ec8799_3341_1_456 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_460 :
    Nat :=
  Nat.add ec8799_3341_1_418 ec8799_3341_1_420

@[reducible] noncomputable def ec8799_3341_1_461 :
    Nat :=
  Nat.add ec8799_3341_1_437 ec8799_3341_1_393

@[reducible] noncomputable def ec8799_3341_1_462 :
    Nat :=
  Nat.add ec8799_3341_1_414 ec8799_3341_1_428

@[reducible] noncomputable def ec8799_3341_1_463 :
    Nat :=
  Nat.add ec8799_3341_1_394 ec8799_3341_1_439

@[reducible] noncomputable def ec8799_3341_1_464 :
    Nat :=
  Nat.add ec8799_3341_1_431 ec8799_3341_1_429

@[reducible] noncomputable def ec8799_3341_1_465 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_208) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_208 (ec8799_3341_1_264 p C) (ec8799_3341_1_459 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_466 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_214) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_214 ec8799_3341_1_19 (ec8799_3341_1_465 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_467 :
    Nat :=
  Nat.add ec8799_3341_1_409 ec8799_3341_1_449

@[reducible] noncomputable def ec8799_3341_1_468 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_224) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_224 (ec8799_3341_1_192 p) (ec8799_3341_1_466 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_469 :
    Nat :=
  Nat.add ec8799_3341_1_441 ec8799_3341_1_443

@[reducible] noncomputable def ec8799_3341_1_470 :
    Nat :=
  Nat.add ec8799_3341_1_435 ec8799_3341_1_454

@[reducible] noncomputable def ec8799_3341_1_471 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_230) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_230 (ec8799_3341_1_73 p) (ec8799_3341_1_468 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_472 :
    Nat :=
  Nat.add ec8799_3341_1_446 ec8799_3341_1_451

@[reducible] noncomputable def ec8799_3341_1_473 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_235) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_235 (ec8799_3341_1_171 p C) (ec8799_3341_1_471 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_474 :
    Nat :=
  Nat.add ec8799_3341_1_457 ec8799_3341_1_444

@[reducible] noncomputable def ec8799_3341_1_475 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_238) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_238 (ec8799_3341_1_161 p C) (ec8799_3341_1_473 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_476 :
    Nat :=
  Nat.add ec8799_3341_1_461 ec8799_3341_1_448

@[reducible] noncomputable def ec8799_3341_1_477 :
    Nat :=
  Nat.add ec8799_3341_1_455 ec8799_3341_1_458

@[reducible] noncomputable def ec8799_3341_1_478 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_249) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_249 (ec8799_3341_1_193 p) (ec8799_3341_1_475 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_479 :
    Nat :=
  Nat.add ec8799_3341_1_467 ec8799_3341_1_442

@[reducible] noncomputable def ec8799_3341_1_481 :
    Nat :=
  Nat.add ec8799_3341_1_460 ec8799_3341_1_462

@[reducible] noncomputable def ec8799_3341_1_484 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_254) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_254 (ec8799_3341_1_257 p C) (ec8799_3341_1_478 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_486 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_263) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_263 (ec8799_3341_1_241 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_484 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_488 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_266) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_266 (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_486 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_490 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_268) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_268 (ec8799_3341_1_201 Bit ec_h1 p n) (ec8799_3341_1_488 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_491 :
    Nat :=
  Nat.add ec8799_3341_1_464 ec8799_3341_1_470

@[reducible] noncomputable def ec8799_3341_1_492 :
    Nat :=
  Nat.add ec8799_3341_1_472 ec8799_3341_1_463

@[reducible] noncomputable def ec8799_3341_1_496 :
    Nat :=
  Nat.add ec8799_3341_1_469 ec8799_3341_1_477

@[reducible] noncomputable def ec8799_3341_1_499 :
    Nat :=
  Nat.add ec8799_3341_1_474 ec8799_3341_1_476

/-! ### Pad tensor -/

/-! ### Width-cost estimates -/

end Bits.Build

/-! ### Construction -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numerical localization

Here we prove t:loc's numerical core: the affine bound is dominated
globally, and possible shallowness against the bound is confined to a
zone which is additive in the degree. Profiles are measured in units of
the small parameter c.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

theorem ec95076_3317_1_150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_77 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_92 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_77 q p) → @LT.lt Real Real.instLT (ec95076_3317_1_92 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec95076_3317_1_77 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_92 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec95076_3317_1_77 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec95076_3317_1_92 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_77 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_92 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_77 q p) → @LE.le Real Real.instLE (ec95076_3317_1_92 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec95076_3317_1_77 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_92 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec95076_3317_1_77 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec95076_3317_1_92 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_77 q p) → @LE.le Real Real.instLE (ec95076_3317_1_77 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_92 q p) → @LE.le Real Real.instLE (ec95076_3317_1_92 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_3317_1_77 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_3317_1_92 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_3317_1_77 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_3317_1_92 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p)

theorem ec95076_3317_1_284 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_3317_1_150 q p).1 (ec95076_3317_1_279 q p) ((ec95076_3317_1_85 q p).2.1 ((ec95076_3317_1_59 q p).1 (ec95076_3317_1_278 q p)))

theorem ec95076_3317_1_311 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_202 ec95076_3317_1_162) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_301 q p ((ec95076_3317_1_150 q p).2.2.2.2.2.2.2.2.2.2.1 (ec95076_3317_1_284 q p))

theorem ec95076_3317_1_315 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_3317_1_217) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_261 q p ec95076_3317_1_217 Bool.false (nat_lit 63) (ec95076_3317_1_311 q p)

theorem ec95076_3317_1_318 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) ec95076_3317_1_215 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_218 ec95076_3317_1_215) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_260 q p ec95076_3317_1_218 ec95076_3317_1_215 Bool.false Bool.false (ec95076_3317_1_315 q p)

theorem ec95076_3317_1_320 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_116 ec95076_3317_1_141) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_319 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

theorem ec95076_3317_1_323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.mul (Nat.succ (nat_lit 12)) ec95076_3317_1_182) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_261 q p ec95076_3317_1_182 Bool.false (nat_lit 12) (ec95076_3317_1_320 q p)

theorem ec95076_3317_1_326 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) ec95076_3317_1_208 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_186 ec95076_3317_1_208) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_260 q p ec95076_3317_1_186 ec95076_3317_1_208 Bool.false Bool.true (ec95076_3317_1_323 q p)

theorem ec95076_3317_1_334 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_183 ec95076_3317_1_115) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_333 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

theorem ec95076_3317_1_336 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.mul (Nat.succ (nat_lit 831)) ec95076_3317_1_210) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_261 q p ec95076_3317_1_210 Bool.false (nat_lit 831) (ec95076_3317_1_334 q p)

theorem ec95076_3317_1_338 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) ec95076_3317_1_181 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_212 ec95076_3317_1_181) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_260 q p ec95076_3317_1_212 ec95076_3317_1_181 Bool.false Bool.false (ec95076_3317_1_336 q p)

theorem ec95076_3317_1_342 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_212 ec95076_3317_1_181) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_338 q p (ec95076_3317_1_324 q p)

theorem ec95076_3317_1_344 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_186 ec95076_3317_1_208) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_326 q p (ec95076_3317_1_341 q p)

theorem ec95076_3317_1_345 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) ec95076_3317_1_250 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_230 ec95076_3317_1_250) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_260 q p ec95076_3317_1_230 ec95076_3317_1_250 Bool.true Bool.false (ec95076_3317_1_344 q p)

theorem ec95076_3317_1_348 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_230 ec95076_3317_1_250) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_345 q p (ec95076_3317_1_343 q p)

theorem ec95076_3317_1_349 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) ec95076_3317_1_270 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_268 ec95076_3317_1_270) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_260 q p ec95076_3317_1_268 ec95076_3317_1_270 Bool.true Bool.false (ec95076_3317_1_348 q p)

@[reducible] noncomputable def ec95076_5935_1_305 :
    Nat :=
  ec95076_5935_1_155 ec95076_5935_1_69

theorem ec95076_5935_1_399 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec95076_5935_1_339 q p l i P)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec95076_5935_1_339 q p l i P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec95076_5935_1_339 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_68 (nat_lit 1) (ec95076_5935_1_339 q p l i P)

theorem ec95076_5935_1_1354 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_955 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec95076_5935_1_374 q p) (ec95076_5935_1_522 q p l i P) (ec95076_5935_1_480 q p l i P) (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_955 q p l i P) (ec95076_5935_1_822 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec95076_5935_1_374 q p) (ec95076_5935_1_91 q p l i P) (ec95076_5935_1_417 q p) (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_678 q p) (ec95076_5935_1_506 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.neg (ec95076_5935_1_374 q p) (ec95076_5935_1_401 q p) (ec95076_5935_1_661 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec95076_5935_1_661 q p)))) (ec95076_5935_1_472 q p l i P)

theorem ec95076_5935_1_1700 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_861 ec95076_5935_1_824) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1699 q p l i P ec95076_5935_1_151

theorem ec95076_5935_1_1726 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 10275869466724347985002495)) ec95076_5935_1_1103) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_1103 Bool.false (nat_lit 10275869466724347985002495) (ec95076_5935_1_1700 q p l i P)

theorem ec95076_5935_1_1753 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_1063 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1115 ec95076_5935_1_1063) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P ec95076_5935_1_1115 ec95076_5935_1_1063 Bool.false Bool.false (ec95076_5935_1_1726 q p l i P)

theorem ec95076_5935_1_1803 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_937 ec95076_5935_1_913) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1802 q p l i P ec95076_5935_1_151

theorem ec95076_5935_1_1842 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 20551738933448695970004991)) ec95076_5935_1_1152) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1152 Bool.false (nat_lit 20551738933448695970004991) (ec95076_5935_1_1803 q p l i P)

theorem ec95076_5935_1_1869 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1241 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1157 ec95076_5935_1_1241) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1157 ec95076_5935_1_1241 Bool.false Bool.false (ec95076_5935_1_1842 q p l i P)

theorem ec95076_5935_1_1946 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_607 ec95076_5935_1_859) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1945 q p l i P (ec95076_5935_1_315 q p)

theorem ec95076_5935_1_1955 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 604462909807314587353087)) ec95076_5935_1_1048) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_1048 Bool.false (nat_lit 604462909807314587353087) (ec95076_5935_1_1946 q p l i P)

theorem ec95076_5935_1_2077 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_733 ec95076_5935_1_588) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2063 q p l i P (ec95076_5935_1_1468 q p)

theorem ec95076_5935_1_2083 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 10275869466724347985002495)) ec95076_5935_1_1000) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_1000 Bool.false (nat_lit 10275869466724347985002495) (ec95076_5935_1_2077 q p l i P)

theorem ec95076_5935_1_2085 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_671 ec95076_5935_1_939) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2084 q p l i P (ec95076_5935_1_315 q p)

theorem ec95076_5935_1_2093 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_1201 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1011 ec95076_5935_1_1201) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P ec95076_5935_1_1011 ec95076_5935_1_1201 Bool.false Bool.false (ec95076_5935_1_2083 q p l i P)

theorem ec95076_5935_1_2096 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 1208925819614629174706175)) ec95076_5935_1_1098) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1098 Bool.false (nat_lit 1208925819614629174706175) (ec95076_5935_1_2085 q p l i P)

theorem ec95076_5935_1_2121 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_548 ec95076_5935_1_609) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2119 q p l i P ec95076_5935_1_493

theorem ec95076_5935_1_2130 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 136476391354932746675814399)) ec95076_5935_1_951) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_951 Bool.false (nat_lit 136476391354932746675814399) (ec95076_5935_1_2121 q p l i P)

theorem ec95076_5935_1_2137 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_1186 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_970 ec95076_5935_1_1186) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P ec95076_5935_1_970 ec95076_5935_1_1186 Bool.false Bool.false (ec95076_5935_1_2130 q p l i P)

theorem ec95076_5935_1_2139 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_632 ec95076_5935_1_788) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_2044 q p l i P (ec95076_5935_1_1542 q p l i P h)

theorem ec95076_5935_1_2142 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_875 ec95076_5935_1_760) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_2113 q p l i P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec95076_5935_1_657 q p) (ec95076_5935_1_91 q p l i P) h (ec95076_5935_1_1482 q p))

theorem ec95076_5935_1_2143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 13835058055282163711)) ec95076_5935_1_1022) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_1022 Bool.false (nat_lit 13835058055282163711) (ec95076_5935_1_2139 q p l i P h)

theorem ec95076_5935_1_2148 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 1208925819614629174706175)) ec95076_5935_1_1085) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1085 Bool.false (nat_lit 1208925819614629174706175) (ec95076_5935_1_2142 q p l i P h)

theorem ec95076_5935_1_2182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_768 ec95076_5935_1_989) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2178 q p l i P (ec95076_5935_1_1354 q p l i P)

theorem ec95076_5935_1_2184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_816 ec95076_5935_1_651) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2179 q p l i P (ec95076_5935_1_1468 q p)

theorem ec95076_5935_1_2185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 9223372036854775807)) ec95076_5935_1_1144) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_1144 Bool.false (nat_lit 9223372036854775807) (ec95076_5935_1_2182 q p l i P)

theorem ec95076_5935_1_2188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_1062 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1149 ec95076_5935_1_1062) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P ec95076_5935_1_1149 ec95076_5935_1_1062 Bool.false Bool.false (ec95076_5935_1_2185 q p l i P)

theorem ec95076_5935_1_2189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 20551738933448695970004991)) ec95076_5935_1_1040) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1040 Bool.false (nat_lit 20551738933448695970004991) (ec95076_5935_1_2184 q p l i P)

theorem ec95076_5935_1_2207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_699 ec95076_5935_1_848) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_2166 q p l i P (ec95076_5935_1_1542 q p l i P h)

theorem ec95076_5935_1_2210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_613 ec95076_5935_1_670) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2209 q p l i P ec95076_5935_1_493

theorem ec95076_5935_1_2211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec95076_5935_1_1066) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1066 Bool.false (nat_lit 18446744073709551615) (ec95076_5935_1_2207 q p l i P h)

theorem ec95076_5935_1_2218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 271743856890250864176922623)) ec95076_5935_1_990) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_990 Bool.false (nat_lit 271743856890250864176922623) (ec95076_5935_1_2210 q p l i P)

theorem ec95076_5935_1_2220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1072 ec95076_5935_1_1190) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1072 ec95076_5935_1_1190 Bool.false Bool.false (ec95076_5935_1_2211 q p l i P h)

theorem ec95076_5935_1_2225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1211 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1004 ec95076_5935_1_1211) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1004 ec95076_5935_1_1211 Bool.false Bool.false (ec95076_5935_1_2218 q p l i P)

theorem ec95076_5935_1_2246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_835 ec95076_5935_1_1028) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2245 q p l i P (ec95076_5935_1_1354 q p l i P)

theorem ec95076_5935_1_2250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec95076_5935_1_1173) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1173 Bool.false (nat_lit 18446744073709551615) (ec95076_5935_1_2246 q p l i P)

theorem ec95076_5935_1_2252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1118 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1175 ec95076_5935_1_1118) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1175 ec95076_5935_1_1118 Bool.false Bool.false (ec95076_5935_1_2250 q p l i P)

theorem ec95076_5935_1_2256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_970 ec95076_5935_1_1186) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2137 q p l i P (ec95076_5935_1_2064 q p l i P)

theorem ec95076_5935_1_2280 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1004 ec95076_5935_1_1211) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2225 q p l i P (ec95076_5935_1_2173 q p l i P)

theorem ec95076_5935_1_2316 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) (Nat.add k l_1) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1341 q p l i P

theorem ec95076_5935_1_2319 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P) ec95076_5935_1_69 (ec95076_5935_1_489 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1128 q p l i P

theorem ec95076_5935_1_2323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1338 q p l i P

theorem ec95076_5935_1_2325 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec95076_5935_1_339 q p l i P)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec95076_5935_1_339 q p l i P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec95076_5935_1_339 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_399 q p l i P

theorem ec95076_5935_1_2326 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1397 q p l i P

theorem ec95076_5935_1_2329 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_709 q p l i P

theorem ec95076_5935_1_2330 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1413 q p l i P

theorem ec95076_5935_1_2331 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_5935_1_339 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_1496 q p l i P h

/-! ### The degree-zero controller -/

/-- A zone slightly enlarged to absorb the controller in one step. -/
def buffer (l : Tangent p p.psi) (i : ℕ) : Set Plane :=
  {P | l.dev i P ≤ 2 * p.w0 ∧ l.aff i P ≤ 1 + p.B ^ 2}

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Grades
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Graded congruence

`Deep p x f` says all lanes of the formal vector `x` have depth `f` (units c).

Two useful families of such predicates:
* `High p x S`: depth at least B⁴ on S.
* `l.Tight i x S`: depth at least the affine function for tangent `l`
  in degree `i`, plus precision ζ off S. In particular `S = Set.univ`
  gives the graded component and `S = ∅` its negligible subspace.

We never form quotient rings or actual spectra. Instead use congruence
`l.Cong i x y` in the graded component modulo negligible vectors. Track
possible shallowness via `S`: multiplication adds these sets; `High` allows
cutting them down, sometimes to `∅`, by the maximum rule.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

variable {x y z : Vec D n} {f g : Plane → ℝ}

variable {S T U : Set Plane} {P : Plane}

namespace High

theorem union (hx : High p x S) (hx' : High p x T) : High p x (S ∪ T) :=
  (hx.sup hx').high fun _ h =>
    h.elim (fun hs => le_max_of_le_left (cap_on hs).ge)
      (fun ht => le_max_of_le_right (cap_on ht).ge)

end High

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Split
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local representatives

We use a fixed symbolic split per genuine vector and degree. The local part
`l.rep` obeys the graded bound when the vector is ready (has depth both
at the common wall and at the curved profile on the band). More precisely
it is tight on the zone, by `locate`. The `l.rem` remainder has high depth
on the wider strip.

Additionally, we arrange that both pieces preserve any bin wall bound
(of a particular form; there are only finitely many bins). This is used
in the multiplication argument.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

variable (l) {i : ℕ} {x : Sig n E (ZMod q)}

theorem penalty_isPL (i : ℕ) : IsPL (l.penalty i) := by
  have hx : IsPL (fun P => P 0) := by
    convert IsPL.pair ⟨PiLp.single 2 0 1, 0⟩ using 1
    all_goals try with_reducible_and_instances rfl
    ext
    simp [EuclideanSpace.inner_single_left]
  let t := (i : ℝ)⁻¹ • PL.mk _ hx - PL.const l.t0
  let f := (p.B ^ 20) • ((t ⊔ -t) - PL.const ((p.B ^ 3)⁻¹))
  convert f.isPL using 1
  all_goals try with_reducible_and_instances rfl
  ext
  simp [f, t, penalty, dev, div_eq_inv_mul, abs_eq_max_neg]

theorem split {f : Plane → ℝ} (hx : Deep p (lift D x) f) (i : ℕ) :
    ∃ y, Deep p y (fun P => f P + max 0 (l.penalty i P)) ∧
         Deep p (lift D x - y) (fun P => f P + max 0 (-l.penalty i P)) := by
  let g := PL.mk _ (l.penalty_isPL i)
  let L := p.c • (0 ⊔ g)
  let R := p.c • (0 ⊔ -g)
  have h : ∀ P : Plane, min (L P) (R P) ≤ 0 := by
    intro P
    rcases le_total (g P) 0 with h | h
    · exact min_le_of_left_le (by simp [L, h])
    · exact min_le_of_right_le (by simp [R, h])
  choose y hy hy' using fun a => D.split (x := x a) (hx a) L R h
  exact ⟨y, fun a => (hy a).mono fun _ => (mul_add ..).le,
    fun a => (hy' a).mono fun _ => (mul_add ..).le⟩

theorem combine (p : Params q) (x : Vec D n) :
    ∃ S, High p x S ∧ ∀ b : p.Bin, High p x (off b) → off b ⊆ S := by
  classical
  suffices ∀ s : Finset p.Bin, ∃ S, High p x S ∧ ∀ b ∈ s, High p x (off b) → off b ⊆ S from
    by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Deep.bot.high (by simp), by simp⟩
  | @insert b s _ ih =>
    obtain ⟨S, hS, hb⟩ := ih
    by_cases h : High p x (off b)
    · refine ⟨_, h.union hS, fun b' hb' h' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact Set.subset_union_left
      · exact (hb b' hb' h').trans Set.subset_union_right
    · refine ⟨S, hS, fun b' hb' h' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact (h h').elim
      · exact hb b' hb' h'

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

@[reducible] noncomputable def ec64359_1088_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) (nat_lit 1)

@[reducible] noncomputable def ec64359_1088_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec64359_1088_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec64359_1088_1_3 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec64359_1088_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec64359_1088_1_8 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p

@[reducible] noncomputable def ec64359_1088_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec64359_1088_1_6

@[reducible] noncomputable def ec64359_1088_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec64359_1088_1_1

@[reducible] noncomputable def ec64359_1088_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec64359_1088_1_2

@[reducible] noncomputable def ec64359_1088_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_0

@[reducible] noncomputable def ec64359_1088_1_22 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1088_1_3 q p)

@[reducible] noncomputable def ec64359_1088_1_34 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1088_1_7 (ec64359_1088_1_8 q p)

@[reducible] noncomputable def ec64359_1088_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_21

@[reducible] noncomputable def ec64359_1088_1_43 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1088_1_34 q p)

@[reducible] noncomputable def ec64359_1088_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_35

@[reducible] noncomputable def ec64359_1088_1_53 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec64359_1088_1_14 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec64359_1088_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec64359_1088_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec64359_1088_1_56 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) (nat_lit 1) ec64359_1088_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13968))

@[reducible] noncomputable def ec64359_1088_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_44

@[reducible] noncomputable def ec64359_1088_1_58 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec64359_1088_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec64359_1088_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_57

@[reducible] noncomputable def ec64359_1088_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_64

@[reducible] noncomputable def ec64359_1088_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_66

@[reducible] noncomputable def ec64359_1088_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_67

@[reducible] noncomputable def ec64359_1088_1_75 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1088_1_59 (ec64359_1088_1_3 q p) ec64359_1088_1_16

@[reducible] noncomputable def ec64359_1088_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_70

@[reducible] noncomputable def ec64359_1088_1_79 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1088_1_75 q p)

@[reducible] noncomputable def ec64359_1088_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_76

@[reducible] noncomputable def ec64359_1088_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_80

@[reducible] noncomputable def ec64359_1088_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_81

@[reducible] noncomputable def ec64359_1088_1_100 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec64359_1088_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec64359_1088_1_1 ec64359_1088_1_73 ec64359_1088_1_58

@[reducible] noncomputable def ec64359_1088_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec64359_1088_1_0 ec64359_1088_1_77 ec64359_1088_1_56

@[reducible] noncomputable def ec64359_1088_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_1088_1_19 ec64359_1088_1_100

@[reducible] noncomputable def ec64359_1088_1_117 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec64359_1088_1_2) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec64359_1088_1_2 (ec64359_1088_1_89 q) (ec64359_1088_1_53 q)

@[reducible] noncomputable def ec64359_1088_1_125 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec64359_1088_1_20 (ec64359_1088_1_117 q)

@[reducible] noncomputable def ec64359_1088_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec64359_1088_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec64359_1088_1_6 ec64359_1088_1_102 ec64359_1088_1_55

@[reducible] noncomputable def ec64359_1088_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_1088_1_17 ec64359_1088_1_131

@[reducible] noncomputable def ec64359_1088_1_142 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_21) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec64359_1088_1_21 (ec64359_1088_1_79 q p) ec64359_1088_1_105

@[reducible] noncomputable def ec64359_1088_1_148 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_35) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec64359_1088_1_35 (ec64359_1088_1_22 q p) (ec64359_1088_1_142 q p)

@[reducible] noncomputable def ec64359_1088_1_166 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_44) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec64359_1088_1_44 (ec64359_1088_1_90 q i) (ec64359_1088_1_148 q p)

@[reducible] noncomputable def ec64359_1088_1_169 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_57) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec64359_1088_1_57 (ec64359_1088_1_33 q) (ec64359_1088_1_166 q p i)

@[reducible] noncomputable def ec64359_1088_1_173 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec64359_1088_1_64 (ec64359_1088_1_30 i) (ec64359_1088_1_169 q p i)

@[reducible] noncomputable def ec64359_1088_1_178 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_66) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec64359_1088_1_66 (ec64359_1088_1_43 q p) (ec64359_1088_1_173 q p i)

@[reducible] noncomputable def ec64359_1088_1_179 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_67) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec64359_1088_1_67 (ec64359_1088_1_94 q) (ec64359_1088_1_178 q p i)

@[reducible] noncomputable def ec64359_1088_1_182 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_70) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec64359_1088_1_70 ec64359_1088_1_13 (ec64359_1088_1_179 q p i)

@[reducible] noncomputable def ec64359_1088_1_184 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_76) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec64359_1088_1_76 ec64359_1088_1_15 (ec64359_1088_1_182 q p i)

@[reducible] noncomputable def ec64359_1088_1_186 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_80) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec64359_1088_1_80 ec64359_1088_1_10 (ec64359_1088_1_184 q p i)

@[reducible] noncomputable def ec64359_1088_1_187 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec64359_1088_1_81) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec64359_1088_1_81 ec64359_1088_1_9 (ec64359_1088_1_186 q p i)

@[reducible] noncomputable def ec64359_1088_1_191 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i)

@[reducible] noncomputable def ec64359_1088_1_254 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1088_1_3 q p

@[reducible] noncomputable def ec64359_1088_1_257 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1088_1_75 q p

@[reducible] noncomputable def ec64359_1088_1_258 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1088_1_43 q p

@[reducible] noncomputable def ec64359_1344_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) (nat_lit 1)

@[reducible] noncomputable def ec64359_1344_1_3 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec64359_1344_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec64359_1344_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_0

@[reducible] noncomputable def ec64359_1344_1_14 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1344_1_3 q p)

@[reducible] noncomputable def ec64359_1344_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec64359_1344_1_6

@[reducible] noncomputable def ec64359_1344_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_13

@[reducible] noncomputable def ec64359_1344_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_26

@[reducible] noncomputable def ec64359_1344_1_32 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) (nat_lit 1) ec64359_1344_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64848))

@[reducible] noncomputable def ec64359_1344_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_31

@[reducible] noncomputable def ec64359_1344_1_34 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec64359_1344_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec64359_1344_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_33

@[reducible] noncomputable def ec64359_1344_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_37

@[reducible] noncomputable def ec64359_1344_1_41 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_35 (ec64359_1344_1_3 q p)

@[reducible] noncomputable def ec64359_1344_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_40

@[reducible] noncomputable def ec64359_1344_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_42

@[reducible] noncomputable def ec64359_1344_1_46 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_41 q p ec64359_1344_1_17

@[reducible] noncomputable def ec64359_1344_1_47 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_41 q p ec64359_1344_1_16

@[reducible] noncomputable def ec64359_1344_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_45

@[reducible] noncomputable def ec64359_1344_1_50 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1344_1_46 q p)

@[reducible] noncomputable def ec64359_1344_1_51 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1344_1_47 q p)

@[reducible] noncomputable def ec64359_1344_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_49

@[reducible] noncomputable def ec64359_1344_1_71 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec64359_1344_1_27 (ec64359_1344_1_47 q p)

@[reducible] noncomputable def ec64359_1344_1_75 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1344_1_71 q p)

@[reducible] noncomputable def ec64359_1344_1_76 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) ec64359_1344_1_0 ec64359_1344_1_48 ec64359_1344_1_32

@[reducible] noncomputable def ec64359_1344_1_91 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec64359_1344_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec64359_1344_1_6 ec64359_1344_1_73 ec64359_1344_1_34

@[reducible] noncomputable def ec64359_1344_1_94 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_1344_1_18 ec64359_1344_1_91

@[reducible] noncomputable def ec64359_1344_1_110 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) ec64359_1344_1_13 (ec64359_1344_1_75 q p) ec64359_1344_1_76

@[reducible] noncomputable def ec64359_1344_1_118 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_26) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) ec64359_1344_1_26 ec64359_1344_1_9 (ec64359_1344_1_110 q p)

@[reducible] noncomputable def ec64359_1344_1_122 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) ec64359_1344_1_31 ec64359_1344_1_11 (ec64359_1344_1_118 q p)

@[reducible] noncomputable def ec64359_1344_1_124 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_33) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) ec64359_1344_1_33 ec64359_1344_1_8 (ec64359_1344_1_122 q p)

@[reducible] noncomputable def ec64359_1344_1_126 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) ec64359_1344_1_37 ec64359_1344_1_10 (ec64359_1344_1_124 q p)

@[reducible] noncomputable def ec64359_1344_1_130 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) ec64359_1344_1_40 (ec64359_1344_1_50 q p) (ec64359_1344_1_126 q p)

@[reducible] noncomputable def ec64359_1344_1_132 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_42) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) ec64359_1344_1_42 (ec64359_1344_1_14 q p) (ec64359_1344_1_130 q p)

@[reducible] noncomputable def ec64359_1344_1_135 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_45) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) ec64359_1344_1_45 (ec64359_1344_1_51 q p) (ec64359_1344_1_132 q p)

@[reducible] noncomputable def ec64359_1344_1_137 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) ec64359_1344_1_49) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) ec64359_1344_1_49 ec64359_1344_1_78 (ec64359_1344_1_135 q p)

@[reducible] noncomputable def ec64359_1344_1_138 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p)

@[reducible] noncomputable def ec64359_1344_1_191 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_50 q p

@[reducible] noncomputable def ec64359_1344_1_193 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_71 q p

@[reducible] noncomputable def ec64359_1344_1_196 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_75 q p

@[reducible] noncomputable def ec64359_1344_1_197 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_46 q p

@[reducible] noncomputable def ec64359_2062_1_0 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec64359_2062_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) (nat_lit 1)

@[reducible] noncomputable def ec64359_2062_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec64359_2062_1_12 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2062_1_0 q p)

@[reducible] noncomputable def ec64359_2062_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_1

@[reducible] noncomputable def ec64359_2062_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec64359_2062_1_5

@[reducible] noncomputable def ec64359_2062_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_13

@[reducible] noncomputable def ec64359_2062_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_25

@[reducible] noncomputable def ec64359_2062_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_28

@[reducible] noncomputable def ec64359_2062_1_31 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec64359_2062_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec64359_2062_1_32 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) (nat_lit 1) ec64359_2062_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33456))

@[reducible] noncomputable def ec64359_2062_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_30

@[reducible] noncomputable def ec64359_2062_1_38 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_33 (ec64359_2062_1_0 q p)

@[reducible] noncomputable def ec64359_2062_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_35

@[reducible] noncomputable def ec64359_2062_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_39

@[reducible] noncomputable def ec64359_2062_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_40

@[reducible] noncomputable def ec64359_2062_1_45 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_38 q p ec64359_2062_1_14

@[reducible] noncomputable def ec64359_2062_1_46 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_38 q p ec64359_2062_1_16

@[reducible] noncomputable def ec64359_2062_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_41

@[reducible] noncomputable def ec64359_2062_1_51 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2062_1_46 q p)

@[reducible] noncomputable def ec64359_2062_1_52 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2062_1_45 q p)

@[reducible] noncomputable def ec64359_2062_1_53 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_7 (ec64359_2062_1_46 q p)

@[reducible] noncomputable def ec64359_2062_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_47

@[reducible] noncomputable def ec64359_2062_1_55 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_7 (ec64359_2062_1_45 q p)

@[reducible] noncomputable def ec64359_2062_1_56 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2062_1_55 q p)

@[reducible] noncomputable def ec64359_2062_1_57 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2062_1_53 q p)

@[reducible] noncomputable def ec64359_2062_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_54

@[reducible] noncomputable def ec64359_2062_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_58

@[reducible] noncomputable def ec64359_2062_1_75 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) ec64359_2062_1_1 ec64359_2062_1_48 ec64359_2062_1_32

@[reducible] noncomputable def ec64359_2062_1_93 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec64359_2062_1_43 (ec64359_2062_1_53 q p)

@[reducible] noncomputable def ec64359_2062_1_96 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2062_1_93 q p)

@[reducible] noncomputable def ec64359_2062_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec64359_2062_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec64359_2062_1_5 ec64359_2062_1_74 ec64359_2062_1_31

@[reducible] noncomputable def ec64359_2062_1_106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_2062_1_18 ec64359_2062_1_98

@[reducible] noncomputable def ec64359_2062_1_109 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) ec64359_2062_1_13 (ec64359_2062_1_56 q p) ec64359_2062_1_75

@[reducible] noncomputable def ec64359_2062_1_130 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_25) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) ec64359_2062_1_25 (ec64359_2062_1_52 q p) (ec64359_2062_1_109 q p)

@[reducible] noncomputable def ec64359_2062_1_134 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) ec64359_2062_1_28 (ec64359_2062_1_12 q p) (ec64359_2062_1_130 q p)

@[reducible] noncomputable def ec64359_2062_1_140 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_30) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) ec64359_2062_1_30 (ec64359_2062_1_57 q p) (ec64359_2062_1_134 q p)

@[reducible] noncomputable def ec64359_2062_1_144 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_35) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) ec64359_2062_1_35 (ec64359_2062_1_51 q p) (ec64359_2062_1_140 q p)

@[reducible] noncomputable def ec64359_2062_1_148 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) ec64359_2062_1_39 ec64359_2062_1_78 (ec64359_2062_1_144 q p)

@[reducible] noncomputable def ec64359_2062_1_149 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) ec64359_2062_1_40 (ec64359_2062_1_96 q p) (ec64359_2062_1_148 q p)

@[reducible] noncomputable def ec64359_2062_1_152 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_41) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) ec64359_2062_1_41 ec64359_2062_1_11 (ec64359_2062_1_149 q p)

@[reducible] noncomputable def ec64359_2062_1_153 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) ec64359_2062_1_47 ec64359_2062_1_10 (ec64359_2062_1_152 q p)

@[reducible] noncomputable def ec64359_2062_1_154 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) ec64359_2062_1_54 ec64359_2062_1_8 (ec64359_2062_1_153 q p)

@[reducible] noncomputable def ec64359_2062_1_156 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) ec64359_2062_1_58) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) ec64359_2062_1_58 ec64359_2062_1_9 (ec64359_2062_1_154 q p)

@[reducible] noncomputable def ec64359_2062_1_161 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p)

@[reducible] noncomputable def ec64359_2062_1_245 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_93 q p

@[reducible] noncomputable def ec64359_2062_1_246 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_55 q p

@[reducible] noncomputable def ec64359_2281_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) (nat_lit 1)

@[reducible] noncomputable def ec64359_2281_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) (nat_lit 1)

@[reducible] noncomputable def ec64359_2281_1_4 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec64359_2281_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) (nat_lit 1)

@[reducible] noncomputable def ec64359_2281_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec64359_2281_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec64359_2281_1_6

@[reducible] noncomputable def ec64359_2281_1_22 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2281_1_4 q p)

@[reducible] noncomputable def ec64359_2281_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec64359_2281_1_8

@[reducible] noncomputable def ec64359_2281_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_2

@[reducible] noncomputable def ec64359_2281_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_1

@[reducible] noncomputable def ec64359_2281_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec64359_2281_1_21

@[reducible] noncomputable def ec64359_2281_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_27

@[reducible] noncomputable def ec64359_2281_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_29

@[reducible] noncomputable def ec64359_2281_1_40 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec64359_2281_1_22 q p)

@[reducible] noncomputable def ec64359_2281_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec64359_2281_1_36

@[reducible] noncomputable def ec64359_2281_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_38

@[reducible] noncomputable def ec64359_2281_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_39

@[reducible] noncomputable def ec64359_2281_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec64359_2281_1_45

@[reducible] noncomputable def ec64359_2281_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_47

@[reducible] noncomputable def ec64359_2281_1_54 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec64359_2281_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec64359_2281_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_49

@[reducible] noncomputable def ec64359_2281_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_51

@[reducible] noncomputable def ec64359_2281_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_55

@[reducible] noncomputable def ec64359_2281_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_62

@[reducible] noncomputable def ec64359_2281_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_64

@[reducible] noncomputable def ec64359_2281_1_72 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_56 (ec64359_2281_1_4 q p)

@[reducible] noncomputable def ec64359_2281_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_70

@[reducible] noncomputable def ec64359_2281_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_69

@[reducible] noncomputable def ec64359_2281_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_77

@[reducible] noncomputable def ec64359_2281_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_75

@[reducible] noncomputable def ec64359_2281_1_84 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_72 q p ec64359_2281_1_28

@[reducible] noncomputable def ec64359_2281_1_85 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_72 q p ec64359_2281_1_20

@[reducible] noncomputable def ec64359_2281_1_86 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_72 q p ec64359_2281_1_24

@[reducible] noncomputable def ec64359_2281_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_78

@[reducible] noncomputable def ec64359_2281_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_83

@[reducible] noncomputable def ec64359_2281_1_92 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2281_1_84 q p)

@[reducible] noncomputable def ec64359_2281_1_94 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2281_1_85 q p)

@[reducible] noncomputable def ec64359_2281_1_95 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2281_1_86 q p)

@[reducible] noncomputable def ec64359_2281_1_97 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_9 (ec64359_2281_1_85 q p)

@[reducible] noncomputable def ec64359_2281_1_98 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_9 (ec64359_2281_1_84 q p)

@[reducible] noncomputable def ec64359_2281_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_91

@[reducible] noncomputable def ec64359_2281_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_89

@[reducible] noncomputable def ec64359_2281_1_102 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_2281_1_92 q p)

@[reducible] noncomputable def ec64359_2281_1_104 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_9 (ec64359_2281_1_86 q p)

@[reducible] noncomputable def ec64359_2281_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_99

@[reducible] noncomputable def ec64359_2281_1_107 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2281_1_97 q p)

@[reducible] noncomputable def ec64359_2281_1_108 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2281_1_98 q p)

@[reducible] noncomputable def ec64359_2281_1_109 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec64359_2281_1_104 q p)

@[reducible] noncomputable def ec64359_2281_1_110 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2281_1_104 q p)

@[reducible] noncomputable def ec64359_2281_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_101

@[reducible] noncomputable def ec64359_2281_1_117 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) (nat_lit 1) (ec64359_2281_1_92 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29936))

@[reducible] noncomputable def ec64359_2281_1_121 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) (nat_lit 1) (ec64359_2281_1_92 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50640))

@[reducible] noncomputable def ec64359_2281_1_159 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) ec64359_2281_1_2 ec64359_2281_1_31 (ec64359_2281_1_117 q p)

@[reducible] noncomputable def ec64359_2281_1_160 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) ec64359_2281_1_1 ec64359_2281_1_31 (ec64359_2281_1_121 q p)

@[reducible] noncomputable def ec64359_2281_1_165 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec64359_2281_1_98 q p) ec64359_2281_1_43

@[reducible] noncomputable def ec64359_2281_1_167 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_2281_1_98 q p) ec64359_2281_1_52

@[reducible] noncomputable def ec64359_2281_1_191 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) (nat_lit 1) (ec64359_2281_1_167 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72))

@[reducible] noncomputable def ec64359_2281_1_197 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_29) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) ec64359_2281_1_29 ec64359_2281_1_16 (ec64359_2281_1_160 q p)

@[reducible] noncomputable def ec64359_2281_1_199 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_27) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) ec64359_2281_1_27 ec64359_2281_1_16 (ec64359_2281_1_159 q p)

@[reducible] noncomputable def ec64359_2281_1_200 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_2281_1_110 q p) ec64359_2281_1_105

@[reducible] noncomputable def ec64359_2281_1_202 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec64359_2281_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec64359_2281_1_8 ec64359_2281_1_151 ec64359_2281_1_54

@[reducible] noncomputable def ec64359_2281_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_2281_1_26 ec64359_2281_1_202

@[reducible] noncomputable def ec64359_2281_1_209 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) ec64359_2281_1_38 ec64359_2281_1_19 (ec64359_2281_1_199 q p)

@[reducible] noncomputable def ec64359_2281_1_211 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real (@AddZero.toAdd Real (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real (@SubNegMonoid.toAddMonoid Real (@AddGroup.toSubNegMonoid Real (@AddCommGroup.toAddGroup Real Real.instAddCommGroup))))))) (ec64359_2281_1_97 q p) (ec64359_2281_1_104 q p)

@[reducible] noncomputable def ec64359_2281_1_242 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) ec64359_2281_1_39 (ec64359_2281_1_107 q p) (ec64359_2281_1_197 q p)

@[reducible] noncomputable def ec64359_2281_1_255 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) ec64359_2281_1_47 ec64359_2281_1_90 (ec64359_2281_1_209 q p)

@[reducible] noncomputable def ec64359_2281_1_258 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_49) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) ec64359_2281_1_49 ec64359_2281_1_19 (ec64359_2281_1_242 q p)

@[reducible] noncomputable def ec64359_2281_1_263 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec64359_2281_1_6) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec64359_2281_1_6 (ec64359_2281_1_211 q p) (ec64359_2281_1_191 q p)

@[reducible] noncomputable def ec64359_2281_1_269 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_51) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) ec64359_2281_1_51 (ec64359_2281_1_110 q p) (ec64359_2281_1_255 q p)

@[reducible] noncomputable def ec64359_2281_1_270 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_55) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) ec64359_2281_1_55 (ec64359_2281_1_94 q p) (ec64359_2281_1_258 q p)

@[reducible] noncomputable def ec64359_2281_1_271 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec64359_2281_1_21) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec64359_2281_1_21 (ec64359_2281_1_98 q p) (ec64359_2281_1_263 q p)

@[reducible] noncomputable def ec64359_2281_1_272 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_62) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) ec64359_2281_1_62 ec64359_2281_1_15 (ec64359_2281_1_269 q p)

@[reducible] noncomputable def ec64359_2281_1_277 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) ec64359_2281_1_64 ec64359_2281_1_90 (ec64359_2281_1_270 q p)

@[reducible] noncomputable def ec64359_2281_1_279 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec64359_2281_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec64359_2281_1_36 (ec64359_2281_1_97 q p) (ec64359_2281_1_271 q p)

@[reducible] noncomputable def ec64359_2281_1_281 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_70) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) ec64359_2281_1_70 ec64359_2281_1_15 (ec64359_2281_1_277 q p)

@[reducible] noncomputable def ec64359_2281_1_282 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_69) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) ec64359_2281_1_69 (ec64359_2281_1_95 q p) (ec64359_2281_1_272 q p)

@[reducible] noncomputable def ec64359_2281_1_284 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec64359_2281_1_45) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec64359_2281_1_45 (ec64359_2281_1_104 q p) (ec64359_2281_1_279 q p)

@[reducible] noncomputable def ec64359_2281_1_285 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_77) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) ec64359_2281_1_77 (ec64359_2281_1_22 q p) (ec64359_2281_1_282 q p)

@[reducible] noncomputable def ec64359_2281_1_286 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_75) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) ec64359_2281_1_75 (ec64359_2281_1_22 q p) (ec64359_2281_1_281 q p)

@[reducible] noncomputable def ec64359_2281_1_293 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p)

@[reducible] noncomputable def ec64359_2281_1_302 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_83) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) ec64359_2281_1_83 ec64359_2281_1_158 (ec64359_2281_1_286 q p)

@[reducible] noncomputable def ec64359_2281_1_303 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_78) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) ec64359_2281_1_78 ec64359_2281_1_158 (ec64359_2281_1_285 q p)

@[reducible] noncomputable def ec64359_2281_1_304 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_91) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) ec64359_2281_1_91 ec64359_2281_1_18 (ec64359_2281_1_302 q p)

@[reducible] noncomputable def ec64359_2281_1_305 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_89) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) ec64359_2281_1_89 ec64359_2281_1_18 (ec64359_2281_1_303 q p)

@[reducible] noncomputable def ec64359_2281_1_308 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) ec64359_2281_1_101) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) ec64359_2281_1_101 (ec64359_2281_1_108 q p) (ec64359_2281_1_305 q p)

@[reducible] noncomputable def ec64359_2281_1_309 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) ec64359_2281_1_99) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) ec64359_2281_1_99 (ec64359_2281_1_108 q p) (ec64359_2281_1_304 q p)

@[reducible] noncomputable def ec64359_2281_1_315 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p)

@[reducible] noncomputable def ec64359_2281_1_318 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)

@[reducible] noncomputable def ec64359_2281_1_458 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_97 q p

@[reducible] noncomputable def ec64359_2281_1_460 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_293 q p

@[reducible] noncomputable def ec64359_2281_1_461 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_211 q p

@[reducible] noncomputable def ec64359_2281_1_462 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_98 q p

@[reducible] noncomputable def ec64359_2281_1_464 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_167 q p

/-- Part of the target region where this particular tangent makes contact. -/
def contact (l : Tangent p p.psi) : Set Plane :=
  {P ∈ p.boostRegion | l.A * (P 0 / p.k) + l.C = p.psi (P 0 / p.k)}

@[reducible] noncomputable def ec64359_3263_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) (nat_lit 1)

@[reducible] noncomputable def ec64359_3263_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec64359_3263_1_5 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec64359_3263_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_2

@[reducible] noncomputable def ec64359_3263_1_15 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_3263_1_5 q p)

@[reducible] noncomputable def ec64359_3263_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec64359_3263_1_4

@[reducible] noncomputable def ec64359_3263_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_13

@[reducible] noncomputable def ec64359_3263_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_24

@[reducible] noncomputable def ec64359_3263_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_26

@[reducible] noncomputable def ec64359_3263_1_30 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) (nat_lit 1) ec64359_3263_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64976))

@[reducible] noncomputable def ec64359_3263_1_31 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec64359_3263_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec64359_3263_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_29

@[reducible] noncomputable def ec64359_3263_1_36 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_33 (ec64359_3263_1_5 q p)

@[reducible] noncomputable def ec64359_3263_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_34

@[reducible] noncomputable def ec64359_3263_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_37

@[reducible] noncomputable def ec64359_3263_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_38

@[reducible] noncomputable def ec64359_3263_1_42 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) ec64359_3263_1_2 ec64359_3263_1_10 ec64359_3263_1_30

@[reducible] noncomputable def ec64359_3263_1_43 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_36 q p ec64359_3263_1_12

@[reducible] noncomputable def ec64359_3263_1_44 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_36 q p ec64359_3263_1_16

@[reducible] noncomputable def ec64359_3263_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_39

@[reducible] noncomputable def ec64359_3263_1_48 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_3263_1_43 q p)

@[reducible] noncomputable def ec64359_3263_1_50 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_3263_1_44 q p)

@[reducible] noncomputable def ec64359_3263_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) ec64359_3263_1_13 ec64359_3263_1_46 ec64359_3263_1_42

@[reducible] noncomputable def ec64359_3263_1_84 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec64359_3263_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec64359_3263_1_4 ec64359_3263_1_72 ec64359_3263_1_31

@[reducible] noncomputable def ec64359_3263_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84

@[reducible] noncomputable def ec64359_3263_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) ec64359_3263_1_24 ec64359_3263_1_9 ec64359_3263_1_82

@[reducible] noncomputable def ec64359_3263_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) ec64359_3263_1_26 ec64359_3263_1_8 ec64359_3263_1_92

@[reducible] noncomputable def ec64359_3263_1_111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) ec64359_3263_1_29 ec64359_3263_1_7 ec64359_3263_1_102

@[reducible] noncomputable def ec64359_3263_1_113 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_34) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) ec64359_3263_1_34 (ec64359_3263_1_48 q p) ec64359_3263_1_111

@[reducible] noncomputable def ec64359_3263_1_115 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) ec64359_3263_1_37 (ec64359_3263_1_15 q p) (ec64359_3263_1_113 q p)

@[reducible] noncomputable def ec64359_3263_1_119 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) ec64359_3263_1_38 (ec64359_3263_1_50 q p) (ec64359_3263_1_115 q p)

@[reducible] noncomputable def ec64359_3263_1_123 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) ec64359_3263_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) ec64359_3263_1_39 ec64359_3263_1_75 (ec64359_3263_1_119 q p)

@[reducible] noncomputable def ec64359_3263_1_125 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)

@[reducible] noncomputable def ec64359_3263_1_162 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_44 q p

@[reducible] noncomputable def ec64359_3263_1_163 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_50 q p

@[reducible] noncomputable def ec64359_3263_1_164 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_43 q p

@[reducible] noncomputable def ec64359_3263_1_166 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_48 q p

@[reducible] noncomputable def ec64359_3263_1_167 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_125 q p

/-- Unscaled aspiration on the target. -/
def goal (p : Params q) (P : Plane) : ℝ := (1 + p.sigma) * p.k * p.psi (P 0 / p.k)

@[reducible] noncomputable def ec64359_4088_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25564) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_21 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p

@[reducible] noncomputable def ec64359_4088_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_30 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26572) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_38 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_45 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec64359_4088_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) (nat_lit 1)

@[reducible] noncomputable def ec64359_4088_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) ec64359_4088_1_33

@[reducible] noncomputable def ec64359_4088_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26572) ec64359_4088_1_36

@[reducible] noncomputable def ec64359_4088_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec64359_4088_1_32

@[reducible] noncomputable def ec64359_4088_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec64359_4088_1_23

@[reducible] noncomputable def ec64359_4088_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec64359_4088_1_20

@[reducible] noncomputable def ec64359_4088_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec64359_4088_1_16

@[reducible] noncomputable def ec64359_4088_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_14

@[reducible] noncomputable def ec64359_4088_1_69 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec64359_4088_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec64359_4088_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec64359_4088_1_23

@[reducible] noncomputable def ec64359_4088_1_70 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec64359_4088_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec64359_4088_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec64359_4088_1_20

@[reducible] noncomputable def ec64359_4088_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec64359_4088_1_37

@[reducible] noncomputable def ec64359_4088_1_72 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)

@[reducible] noncomputable def ec64359_4088_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_29

@[reducible] noncomputable def ec64359_4088_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_28

@[reducible] noncomputable def ec64359_4088_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) ec64359_4088_1_48

@[reducible] noncomputable def ec64359_4088_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec64359_4088_1_7

@[reducible] noncomputable def ec64359_4088_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_41

@[reducible] noncomputable def ec64359_4088_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec64359_4088_1_12

@[reducible] noncomputable def ec64359_4088_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_11

@[reducible] noncomputable def ec64359_4088_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25564) ec64359_4088_1_2

@[reducible] noncomputable def ec64359_4088_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_25

@[reducible] noncomputable def ec64359_4088_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_10

@[reducible] noncomputable def ec64359_4088_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_9

@[reducible] noncomputable def ec64359_4088_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec64359_4088_1_43

@[reducible] noncomputable def ec64359_4088_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec64359_4088_1_4

@[reducible] noncomputable def ec64359_4088_1_98 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_19 (ec64359_4088_1_21 q p)

@[reducible] noncomputable def ec64359_4088_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec64359_4088_1_89

@[reducible] noncomputable def ec64359_4088_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec64359_4088_1_71

@[reducible] noncomputable def ec64359_4088_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_68

@[reducible] noncomputable def ec64359_4088_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec64359_4088_1_80

@[reducible] noncomputable def ec64359_4088_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26572) ec64359_4088_1_61

@[reducible] noncomputable def ec64359_4088_1_121 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120) (ec64359_4088_1_72 q p)

@[reducible] noncomputable def ec64359_4088_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_73

@[reducible] noncomputable def ec64359_4088_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_83

@[reducible] noncomputable def ec64359_4088_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_84

@[reducible] noncomputable def ec64359_4088_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec64359_4088_1_64

@[reducible] noncomputable def ec64359_4088_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec64359_4088_1_62

@[reducible] noncomputable def ec64359_4088_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_81

@[reducible] noncomputable def ec64359_4088_1_131 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec64359_4088_1_72 q p)

@[reducible] noncomputable def ec64359_4088_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_77

@[reducible] noncomputable def ec64359_4088_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_85

@[reducible] noncomputable def ec64359_4088_1_137 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec64359_4088_1_72 q p)

@[reducible] noncomputable def ec64359_4088_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) ec64359_4088_1_60

@[reducible] noncomputable def ec64359_4088_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec64359_4088_1_65

@[reducible] noncomputable def ec64359_4088_1_141 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_4088_1_72 q p)

@[reducible] noncomputable def ec64359_4088_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25564) ec64359_4088_1_82

@[reducible] noncomputable def ec64359_4088_1_144 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec64359_4088_1_64 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec64359_4088_1_64) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec64359_4088_1_64

@[reducible] noncomputable def ec64359_4088_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec64359_4088_1_88

@[reducible] noncomputable def ec64359_4088_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec64359_4088_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65

@[reducible] noncomputable def ec64359_4088_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_74

@[reducible] noncomputable def ec64359_4088_1_150 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45) (ec64359_4088_1_72 q p)

@[reducible] noncomputable def ec64359_4088_1_156 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_98 q p)

@[reducible] noncomputable def ec64359_4088_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_147

@[reducible] noncomputable def ec64359_4088_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_129

@[reducible] noncomputable def ec64359_4088_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_134

@[reducible] noncomputable def ec64359_4088_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_124

@[reducible] noncomputable def ec64359_4088_1_188 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec64359_4088_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec64359_4088_1_127

@[reducible] noncomputable def ec64359_4088_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25564) ec64359_4088_1_143

@[reducible] noncomputable def ec64359_4088_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_126

@[reducible] noncomputable def ec64359_4088_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec64359_4088_1_128

@[reducible] noncomputable def ec64359_4088_1_195 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec64359_4088_1_54 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec64359_4088_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26572) ec64359_4088_1_117

@[reducible] noncomputable def ec64359_4088_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_125

@[reducible] noncomputable def ec64359_4088_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_135

@[reducible] noncomputable def ec64359_4088_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec64359_4088_1_115

@[reducible] noncomputable def ec64359_4088_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec64359_4088_1_145

@[reducible] noncomputable def ec64359_4088_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_112

@[reducible] noncomputable def ec64359_4088_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_173

@[reducible] noncomputable def ec64359_4088_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_183

@[reducible] noncomputable def ec64359_4088_1_232 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1276461128))

@[reducible] noncomputable def ec64359_4088_1_233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25564) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25564) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25564))

@[reducible] noncomputable def ec64359_4088_1_238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468))

@[reducible] noncomputable def ec64359_4088_1_240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26572) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26572))

@[reducible] noncomputable def ec64359_4088_1_241 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468))

@[reducible] noncomputable def ec64359_4088_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_210

@[reducible] noncomputable def ec64359_4088_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_198

@[reducible] noncomputable def ec64359_4088_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec64359_4088_1_247 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  ec64359_4088_1_30 ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956))

@[reducible] noncomputable def ec64359_4088_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1276723224))

@[reducible] noncomputable def ec64359_4088_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_206

@[reducible] noncomputable def ec64359_4088_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2552922148))

@[reducible] noncomputable def ec64359_4088_1_258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312))

@[reducible] noncomputable def ec64359_4088_1_259 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219488) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 219488))

@[reducible] noncomputable def ec64359_4088_1_260 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95216))

@[reducible] noncomputable def ec64359_4088_1_261 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec64359_4088_1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec64359_4088_1_38 ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec64359_4088_1_263 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42928))

@[reducible] noncomputable def ec64359_4088_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_191

@[reducible] noncomputable def ec64359_4088_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1276723272))

@[reducible] noncomputable def ec64359_4088_1_269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_176

@[reducible] noncomputable def ec64359_4088_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1276461080))

@[reducible] noncomputable def ec64359_4088_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_175

@[reducible] noncomputable def ec64359_4088_1_272 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43184))

@[reducible] noncomputable def ec64359_4088_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_271

@[reducible] noncomputable def ec64359_4088_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_244

@[reducible] noncomputable def ec64359_4088_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_243

@[reducible] noncomputable def ec64359_4088_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_252

@[reducible] noncomputable def ec64359_4088_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_227

@[reducible] noncomputable def ec64359_4088_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_230

@[reducible] noncomputable def ec64359_4088_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_269

@[reducible] noncomputable def ec64359_4088_1_317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_266

@[reducible] noncomputable def ec64359_4088_1_333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_314

@[reducible] noncomputable def ec64359_4088_1_343 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_278 (ec64359_4088_1_45 q p)

@[reducible] noncomputable def ec64359_4088_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_283

@[reducible] noncomputable def ec64359_4088_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_304

@[reducible] noncomputable def ec64359_4088_1_347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_301

@[reducible] noncomputable def ec64359_4088_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_285

@[reducible] noncomputable def ec64359_4088_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_290

@[reducible] noncomputable def ec64359_4088_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_317

@[reducible] noncomputable def ec64359_4088_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_295

@[reducible] noncomputable def ec64359_4088_1_357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_347

@[reducible] noncomputable def ec64359_4088_1_359 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_344

@[reducible] noncomputable def ec64359_4088_1_360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_353

@[reducible] noncomputable def ec64359_4088_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_333

@[reducible] noncomputable def ec64359_4088_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_351

@[reducible] noncomputable def ec64359_4088_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_350

@[reducible] noncomputable def ec64359_4088_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_345

@[reducible] noncomputable def ec64359_4088_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_349

@[reducible] noncomputable def ec64359_4088_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_369

@[reducible] noncomputable def ec64359_4088_1_377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_363

@[reducible] noncomputable def ec64359_4088_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_360

@[reducible] noncomputable def ec64359_4088_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_367

@[reducible] noncomputable def ec64359_4088_1_381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_371

@[reducible] noncomputable def ec64359_4088_1_382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_362

@[reducible] noncomputable def ec64359_4088_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_359

@[reducible] noncomputable def ec64359_4088_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_357

@[reducible] noncomputable def ec64359_4088_1_393 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec64359_4088_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec64359_4088_1_4 ec64359_4088_1_50 ec64359_4088_1_258

@[reducible] noncomputable def ec64359_4088_1_394 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_343 q p ec64359_4088_1_79

@[reducible] noncomputable def ec64359_4088_1_395 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_343 q p ec64359_4088_1_78

@[reducible] noncomputable def ec64359_4088_1_396 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec64359_4088_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec64359_4088_1_12 ec64359_4088_1_56 ec64359_4088_1_241

@[reducible] noncomputable def ec64359_4088_1_397 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_343 q p ec64359_4088_1_63

@[reducible] noncomputable def ec64359_4088_1_398 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_343 q p ec64359_4088_1_58

@[reducible] noncomputable def ec64359_4088_1_401 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) ec64359_4088_1_33) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219488) ec64359_4088_1_33 (ec64359_4088_1_72 q p) ec64359_4088_1_259

@[reducible] noncomputable def ec64359_4088_1_404 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_381

@[reducible] noncomputable def ec64359_4088_1_405 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_382

@[reducible] noncomputable def ec64359_4088_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_392

@[reducible] noncomputable def ec64359_4088_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_387

@[reducible] noncomputable def ec64359_4088_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_377

@[reducible] noncomputable def ec64359_4088_1_410 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Fin ec64359_4088_1_63 → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec64359_4088_1_63 → Real) P

@[reducible] noncomputable def ec64359_4088_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_379

@[reducible] noncomputable def ec64359_4088_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_376

@[reducible] noncomputable def ec64359_4088_1_413 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_378

@[reducible] noncomputable def ec64359_4088_1_414 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_4088_1_395 q p)

@[reducible] noncomputable def ec64359_4088_1_416 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_394 q p)

@[reducible] noncomputable def ec64359_4088_1_418 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_397 q p)

@[reducible] noncomputable def ec64359_4088_1_419 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_395 q p)

@[reducible] noncomputable def ec64359_4088_1_420 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_398 q p)

@[reducible] noncomputable def ec64359_4088_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_412

@[reducible] noncomputable def ec64359_4088_1_427 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_404

@[reducible] noncomputable def ec64359_4088_1_429 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_416 q p)

@[reducible] noncomputable def ec64359_4088_1_431 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_409

@[reducible] noncomputable def ec64359_4088_1_432 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_420 q p)

@[reducible] noncomputable def ec64359_4088_1_433 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_408

@[reducible] noncomputable def ec64359_4088_1_435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_413

@[reducible] noncomputable def ec64359_4088_1_437 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_18 (ec64359_4088_1_394 q p)

@[reducible] noncomputable def ec64359_4088_1_438 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_18 (ec64359_4088_1_395 q p)

@[reducible] noncomputable def ec64359_4088_1_439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_411

@[reducible] noncomputable def ec64359_4088_1_440 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_405

@[reducible] noncomputable def ec64359_4088_1_441 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_419 q p)

@[reducible] noncomputable def ec64359_4088_1_442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_406

@[reducible] noncomputable def ec64359_4088_1_443 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_18 (ec64359_4088_1_398 q p)

@[reducible] noncomputable def ec64359_4088_1_444 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec64359_4088_1_419 q p)

@[reducible] noncomputable def ec64359_4088_1_445 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26572) ec64359_4088_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26572) ec64359_4088_1_36 ec64359_4088_1_169 ec64359_4088_1_240

@[reducible] noncomputable def ec64359_4088_1_447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_426

@[reducible] noncomputable def ec64359_4088_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_427

@[reducible] noncomputable def ec64359_4088_1_450 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_437 q p)

@[reducible] noncomputable def ec64359_4088_1_453 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_431

@[reducible] noncomputable def ec64359_4088_1_454 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_438 q p)

@[reducible] noncomputable def ec64359_4088_1_455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_442

@[reducible] noncomputable def ec64359_4088_1_456 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_435

@[reducible] noncomputable def ec64359_4088_1_457 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_38 (ec64359_4088_1_395 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec64359_4088_1_458 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_443 q p)

@[reducible] noncomputable def ec64359_4088_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_440

@[reducible] noncomputable def ec64359_4088_1_461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_439

@[reducible] noncomputable def ec64359_4088_1_463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_433

@[reducible] noncomputable def ec64359_4088_1_466 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_458 q p)

@[reducible] noncomputable def ec64359_4088_1_467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_447

@[reducible] noncomputable def ec64359_4088_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_455

@[reducible] noncomputable def ec64359_4088_1_470 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_120 (ec64359_4088_1_395 q p)

@[reducible] noncomputable def ec64359_4088_1_471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_459

@[reducible] noncomputable def ec64359_4088_1_475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_461

@[reducible] noncomputable def ec64359_4088_1_476 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_463

@[reducible] noncomputable def ec64359_4088_1_477 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_419 q p) ec64359_4088_1_55

@[reducible] noncomputable def ec64359_4088_1_478 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_456

@[reducible] noncomputable def ec64359_4088_1_479 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_448

@[reducible] noncomputable def ec64359_4088_1_480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_453

@[reducible] noncomputable def ec64359_4088_1_484 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_480

@[reducible] noncomputable def ec64359_4088_1_486 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_467

@[reducible] noncomputable def ec64359_4088_1_488 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_479

@[reducible] noncomputable def ec64359_4088_1_490 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_478

@[reducible] noncomputable def ec64359_4088_1_491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_475

@[reducible] noncomputable def ec64359_4088_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_471

@[reducible] noncomputable def ec64359_4088_1_497 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_476

@[reducible] noncomputable def ec64359_4088_1_498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_469

@[reducible] noncomputable def ec64359_4088_1_502 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_120 (ec64359_4088_1_443 q p)

@[reducible] noncomputable def ec64359_4088_1_506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_498

@[reducible] noncomputable def ec64359_4088_1_508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_491

@[reducible] noncomputable def ec64359_4088_1_509 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_488

@[reducible] noncomputable def ec64359_4088_1_510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_484

@[reducible] noncomputable def ec64359_4088_1_511 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_490

@[reducible] noncomputable def ec64359_4088_1_512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_497

@[reducible] noncomputable def ec64359_4088_1_513 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec64359_4088_1_89) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec64359_4088_1_89 ec64359_4088_1_57 ec64359_4088_1_393

@[reducible] noncomputable def ec64359_4088_1_516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec64359_4088_1_80) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec64359_4088_1_80 ec64359_4088_1_50 ec64359_4088_1_396

@[reducible] noncomputable def ec64359_4088_1_517 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_486

@[reducible] noncomputable def ec64359_4088_1_518 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_496

@[reducible] noncomputable def ec64359_4088_1_526 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_510

@[reducible] noncomputable def ec64359_4088_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_512

@[reducible] noncomputable def ec64359_4088_1_528 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_517

@[reducible] noncomputable def ec64359_4088_1_529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_511

@[reducible] noncomputable def ec64359_4088_1_531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_506

@[reducible] noncomputable def ec64359_4088_1_533 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_470 q p ec64359_4088_1_109

@[reducible] noncomputable def ec64359_4088_1_534 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_518

@[reducible] noncomputable def ec64359_4088_1_535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_509

@[reducible] noncomputable def ec64359_4088_1_536 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_508

@[reducible] noncomputable def ec64359_4088_1_538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_536

@[reducible] noncomputable def ec64359_4088_1_539 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_534

@[reducible] noncomputable def ec64359_4088_1_540 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_527

@[reducible] noncomputable def ec64359_4088_1_541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_528

@[reducible] noncomputable def ec64359_4088_1_542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_531

@[reducible] noncomputable def ec64359_4088_1_543 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_526

@[reducible] noncomputable def ec64359_4088_1_544 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_529

@[reducible] noncomputable def ec64359_4088_1_545 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_535

@[reducible] noncomputable def ec64359_4088_1_547 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec64359_4088_1_20) :=
  ec64359_4088_1_70 ec64359_4088_1_391 ec64359_4088_1_262

@[reducible] noncomputable def ec64359_4088_1_548 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_502 q p (ec64359_4088_1_98 q p)

@[reducible] noncomputable def ec64359_4088_1_550 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_540

@[reducible] noncomputable def ec64359_4088_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_545

@[reducible] noncomputable def ec64359_4088_1_552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_543

@[reducible] noncomputable def ec64359_4088_1_553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_538

@[reducible] noncomputable def ec64359_4088_1_554 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_542

@[reducible] noncomputable def ec64359_4088_1_555 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_544

@[reducible] noncomputable def ec64359_4088_1_556 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec64359_4088_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec64359_4088_1_37 ec64359_4088_1_403 ec64359_4088_1_246

@[reducible] noncomputable def ec64359_4088_1_557 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_539

@[reducible] noncomputable def ec64359_4088_1_558 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_541

@[reducible] noncomputable def ec64359_4088_1_559 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_9 ec64359_4088_1_403 ec64359_4088_1_260

@[reducible] noncomputable def ec64359_4088_1_561 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_548 q p)

@[reducible] noncomputable def ec64359_4088_1_562 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25564) ec64359_4088_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25564) ec64359_4088_1_2 (ec64359_4088_1_419 q p) ec64359_4088_1_233

@[reducible] noncomputable def ec64359_4088_1_563 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_558

@[reducible] noncomputable def ec64359_4088_1_564 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_550

@[reducible] noncomputable def ec64359_4088_1_565 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_555

@[reducible] noncomputable def ec64359_4088_1_566 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_557

@[reducible] noncomputable def ec64359_4088_1_567 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_551

@[reducible] noncomputable def ec64359_4088_1_568 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_553

@[reducible] noncomputable def ec64359_4088_1_569 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_554

@[reducible] noncomputable def ec64359_4088_1_570 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_552

@[reducible] noncomputable def ec64359_4088_1_573 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513

@[reducible] noncomputable def ec64359_4088_1_577 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_565

@[reducible] noncomputable def ec64359_4088_1_578 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_568

@[reducible] noncomputable def ec64359_4088_1_580 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_566

@[reducible] noncomputable def ec64359_4088_1_581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_564

@[reducible] noncomputable def ec64359_4088_1_582 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_567

@[reducible] noncomputable def ec64359_4088_1_583 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_569

@[reducible] noncomputable def ec64359_4088_1_584 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_570

@[reducible] noncomputable def ec64359_4088_1_586 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_563

@[reducible] noncomputable def ec64359_4088_1_593 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_410 P (@ec64359_4088_1_140 (nat_lit 0) (@ec64359_4088_1_281 (nat_lit 0)))

@[reducible] noncomputable def ec64359_4088_1_594 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec64359_4088_1_146 ec64359_4088_1_547

@[reducible] noncomputable def ec64359_4088_1_595 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_410 P (@ec64359_4088_1_140 (nat_lit 1) (@ec64359_4088_1_281 (nat_lit 1)))

@[reducible] noncomputable def ec64359_4088_1_596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_584

@[reducible] noncomputable def ec64359_4088_1_598 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_581

@[reducible] noncomputable def ec64359_4088_1_599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_578

@[reducible] noncomputable def ec64359_4088_1_601 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_582

@[reducible] noncomputable def ec64359_4088_1_603 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_586

@[reducible] noncomputable def ec64359_4088_1_605 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_580

@[reducible] noncomputable def ec64359_4088_1_607 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_583

@[reducible] noncomputable def ec64359_4088_1_611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  ec64359_4088_1_30 ec64359_4088_1_560 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956))

@[reducible] noncomputable def ec64359_4088_1_612 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec64359_4088_1_7) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec64359_4088_1_7 (ec64359_4088_1_501 q) (ec64359_4088_1_195 q)

@[reducible] noncomputable def ec64359_4088_1_613 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_593 P)

@[reducible] noncomputable def ec64359_4088_1_614 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec64359_4088_1_115) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec64359_4088_1_115 ec64359_4088_1_55 ec64359_4088_1_516

@[reducible] noncomputable def ec64359_4088_1_619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_605

@[reducible] noncomputable def ec64359_4088_1_620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_599

@[reducible] noncomputable def ec64359_4088_1_621 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_598

@[reducible] noncomputable def ec64359_4088_1_622 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_603

@[reducible] noncomputable def ec64359_4088_1_623 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_596

@[reducible] noncomputable def ec64359_4088_1_625 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_601

@[reducible] noncomputable def ec64359_4088_1_626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_607

@[reducible] noncomputable def ec64359_4088_1_628 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_120 ec64359_4088_1_391 (ec64359_4088_1_395 q p)

@[reducible] noncomputable def ec64359_4088_1_663 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec64359_4088_1_71) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec64359_4088_1_71 ec64359_4088_1_57 ec64359_4088_1_556

@[reducible] noncomputable def ec64359_4088_1_664 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_628 q p)

@[reducible] noncomputable def ec64359_4088_1_672 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_120 (ec64359_4088_1_593 P)

@[reducible] noncomputable def ec64359_4088_1_700 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec64359_4088_1_664 q p)

@[reducible] noncomputable def ec64359_4088_1_701 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) ec64359_4088_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219488) ec64359_4088_1_60 (ec64359_4088_1_419 q p) (ec64359_4088_1_401 q p)

@[reducible] noncomputable def ec64359_4088_1_712 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec64359_4088_1_76 (ec64359_4088_1_612 q)

@[reducible] noncomputable def ec64359_4088_1_724 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_466 q p (ec64359_4088_1_454 q p)

@[reducible] noncomputable def ec64359_4088_1_725 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26572) ec64359_4088_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26572) ec64359_4088_1_61 ec64359_4088_1_403 ec64359_4088_1_445

@[reducible] noncomputable def ec64359_4088_1_729 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec64359_4088_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec64359_4088_1_16 ec64359_4088_1_549 ec64359_4088_1_261

@[reducible] noncomputable def ec64359_4088_1_730 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_190 (ec64359_4088_1_443 q p) (ec64359_4088_1_395 q p)

@[reducible] noncomputable def ec64359_4088_1_744 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_120 (ec64359_4088_1_628 q p)

@[reducible] noncomputable def ec64359_4088_1_750 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_502 q p (ec64359_4088_1_438 q p)

@[reducible] noncomputable def ec64359_4088_1_754 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec64359_4088_1_23) :=
  ec64359_4088_1_69 ec64359_4088_1_109 ec64359_4088_1_611

@[reducible] noncomputable def ec64359_4088_1_755 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec64359_4088_1_23) :=
  ec64359_4088_1_69 ec64359_4088_1_560 ec64359_4088_1_247

@[reducible] noncomputable def ec64359_4088_1_766 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_750 q p)

@[reducible] noncomputable def ec64359_4088_1_769 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_672 P ec64359_4088_1_109

@[reducible] noncomputable def ec64359_4088_1_778 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614

@[reducible] noncomputable def ec64359_4088_1_808 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663

@[reducible] noncomputable def ec64359_4088_1_824 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729

@[reducible] noncomputable def ec64359_4088_1_834 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p)

@[reducible] noncomputable def ec64359_4088_1_846 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_744 q p ec64359_4088_1_109

@[reducible] noncomputable def ec64359_4088_1_853 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p (ec64359_4088_1_190 (ec64359_4088_1_593 P) (ec64359_4088_1_98 q p))

@[reducible] noncomputable def ec64359_4088_1_876 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) ec64359_4088_1_48) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) ec64359_4088_1_48 (ec64359_4088_1_628 q p) ec64359_4088_1_238

@[reducible] noncomputable def ec64359_4088_1_877 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_853 q p P)

@[reducible] noncomputable def ec64359_4088_1_898 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec64359_4088_1_64) :=
  ec64359_4088_1_144 ec64359_4088_1_56 ec64359_4088_1_754

@[reducible] noncomputable def ec64359_4088_1_910 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec64359_4088_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_144 (ec64359_4088_1_72 q p) ec64359_4088_1_755

@[reducible] noncomputable def ec64359_4088_1_938 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_470 q p (ec64359_4088_1_593 P)

@[reducible] noncomputable def ec64359_4088_1_944 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec64359_4088_1_75 (ec64359_4088_1_876 q p)

@[reducible] noncomputable def ec64359_4088_1_945 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_85) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_85 (ec64359_4088_1_458 q p) ec64359_4088_1_559

@[reducible] noncomputable def ec64359_4088_1_966 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_4088_1_938 q p P)

@[reducible] noncomputable def ec64359_4088_1_996 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec64359_4088_1_188 ec64359_4088_1_898

@[reducible] noncomputable def ec64359_4088_1_1001 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_188 (ec64359_4088_1_910 q p)

@[reducible] noncomputable def ec64359_4088_1_1032 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec64359_4088_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_70 (ec64359_4088_1_628 q p) (ec64359_4088_1_457 q p)

@[reducible] noncomputable def ec64359_4088_1_1100 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_672 P (ec64359_4088_1_533 q p)

@[reducible] noncomputable def ec64359_4088_1_1107 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_146 (ec64359_4088_1_1032 q p)

@[reducible] noncomputable def ec64359_4088_1_1135 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_135) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_135 (ec64359_4088_1_156 q p) (ec64359_4088_1_945 q p)

@[reducible] noncomputable def ec64359_4088_1_1180 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_664 q p) (ec64359_4088_1_613 P)

@[reducible] noncomputable def ec64359_4088_1_1181 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25564) ec64359_4088_1_82) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25564) ec64359_4088_1_82 (ec64359_4088_1_664 q p) (ec64359_4088_1_562 q p)

@[reducible] noncomputable def ec64359_4088_1_1182 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_744 q p (ec64359_4088_1_593 P)

@[reducible] noncomputable def ec64359_4088_1_1183 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1182 q p P)

@[reducible] noncomputable def ec64359_4088_1_1184 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_4088_1_1182 q p P)

@[reducible] noncomputable def ec64359_4088_1_1196 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_120 (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)

@[reducible] noncomputable def ec64359_4088_1_1201 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_4088_1_1196 q p P)

@[reducible] noncomputable def ec64359_4088_1_1205 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1196 q p P)

@[reducible] noncomputable def ec64359_4088_1_1209 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25564) ec64359_4088_1_143) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25564) ec64359_4088_1_143 ec64359_4088_1_55 (ec64359_4088_1_1181 q p)

@[reducible] noncomputable def ec64359_4088_1_1212 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec64359_4088_1_1196 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec64359_4088_1_1213 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_38 (ec64359_4088_1_1196 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec64359_4088_1_1215 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) (ec64359_4088_1_1196 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec64359_4088_1_1219 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_672 P (ec64359_4088_1_846 q p)

@[reducible] noncomputable def ec64359_4088_1_1224 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26572) ec64359_4088_1_117) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26572) ec64359_4088_1_117 (ec64359_4088_1_664 q p) ec64359_4088_1_725

@[reducible] noncomputable def ec64359_4088_1_1244 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p)

@[reducible] noncomputable def ec64359_4088_1_1251 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_206) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_206 (ec64359_4088_1_420 q p) (ec64359_4088_1_1135 q p)

@[reducible] noncomputable def ec64359_4088_1_1257 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p)

@[reducible] noncomputable def ec64359_4088_1_1264 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1183 q p P) ec64359_4088_1_434

@[reducible] noncomputable def ec64359_4088_1_1299 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1205 q p P) ec64359_4088_1_434

@[reducible] noncomputable def ec64359_4088_1_1333 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_252) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_252 ec64359_4088_1_55 (ec64359_4088_1_1251 q p)

@[reducible] noncomputable def ec64359_4088_1_1341 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1182 q p P) (ec64359_4088_1_595 P)

@[reducible] noncomputable def ec64359_4088_1_1361 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_132 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_595 P)

@[reducible] noncomputable def ec64359_4088_1_1377 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1361 q p P)

@[reducible] noncomputable def ec64359_4088_1_1383 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec64359_4088_1_1377 q p P)

@[reducible] noncomputable def ec64359_4088_1_1414 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1361 q p P) ec64359_4088_1_166

@[reducible] noncomputable def ec64359_4088_1_1461 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_11) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_11 (ec64359_4088_1_1361 q p P) ec64359_4088_1_270

@[reducible] noncomputable def ec64359_4088_1_1464 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_25) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_25 (ec64359_4088_1_1361 q p P) ec64359_4088_1_232

@[reducible] noncomputable def ec64359_4088_1_1467 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_29) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_29 (ec64359_4088_1_1361 q p P) ec64359_4088_1_248

@[reducible] noncomputable def ec64359_4088_1_1469 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_41) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_41 (ec64359_4088_1_1361 q p P) ec64359_4088_1_256

@[reducible] noncomputable def ec64359_4088_1_1470 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_10 (ec64359_4088_1_1361 q p P) ec64359_4088_1_267

@[reducible] noncomputable def ec64359_4088_1_1575 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_295) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_295 ec64359_4088_1_560 (ec64359_4088_1_1333 q p)

@[reducible] noncomputable def ec64359_4088_1_1593 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)

@[reducible] noncomputable def ec64359_4088_1_1594 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_120 (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)

@[reducible] noncomputable def ec64359_4088_1_1596 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1594 q p P)

@[reducible] noncomputable def ec64359_4088_1_1604 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_353) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_353 (ec64359_4088_1_104 q) (ec64359_4088_1_1575 q p)

@[reducible] noncomputable def ec64359_4088_1_1611 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_14) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_14 (ec64359_4088_1_1596 q p P) ec64359_4088_1_272

@[reducible] noncomputable def ec64359_4088_1_1612 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_28 (ec64359_4088_1_1596 q p P) ec64359_4088_1_263

@[reducible] noncomputable def ec64359_4088_1_1613 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1596 q p P) ec64359_4088_1_434

@[reducible] noncomputable def ec64359_4088_1_1614 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_360) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_360 (ec64359_4088_1_72 q p) (ec64359_4088_1_1604 q p)

@[reducible] noncomputable def ec64359_4088_1_1646 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_68) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_68 (ec64359_4088_1_766 q p) (ec64359_4088_1_1611 q p P)

@[reducible] noncomputable def ec64359_4088_1_1649 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_74) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_74 (ec64359_4088_1_766 q p) (ec64359_4088_1_1612 q p P)

@[reducible] noncomputable def ec64359_4088_1_1650 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_378) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_378 (ec64359_4088_1_524 q) (ec64359_4088_1_1614 q p)

@[reducible] noncomputable def ec64359_4088_1_1660 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1196 q p P) (ec64359_4088_1_1594 q p P)

@[reducible] noncomputable def ec64359_4088_1_1667 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_132 (ec64359_4088_1_1196 q p P) (ec64359_4088_1_1594 q p P)

@[reducible] noncomputable def ec64359_4088_1_1669 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1667 q p P)

@[reducible] noncomputable def ec64359_4088_1_1670 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec64359_4088_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_70 (ec64359_4088_1_1594 q p P) (ec64359_4088_1_1213 q p P)

@[reducible] noncomputable def ec64359_4088_1_1671 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec64359_4088_1_43) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec64359_4088_1_43 (ec64359_4088_1_1594 q p P) (ec64359_4088_1_1212 q p P)

@[reducible] noncomputable def ec64359_4088_1_1672 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec64359_4088_1_32) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec64359_4088_1_32 (ec64359_4088_1_1594 q p P) (ec64359_4088_1_1215 q p P)

@[reducible] noncomputable def ec64359_4088_1_1687 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_413) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_413 (ec64359_4088_1_450 q p) (ec64359_4088_1_1650 q p)

@[reducible] noncomputable def ec64359_4088_1_1696 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec64359_4088_1_88) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec64359_4088_1_88 (ec64359_4088_1_437 q p) (ec64359_4088_1_1671 q p P)

@[reducible] noncomputable def ec64359_4088_1_1697 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec64359_4088_1_62) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec64359_4088_1_62 (ec64359_4088_1_437 q p) (ec64359_4088_1_1672 q p P)

@[reducible] noncomputable def ec64359_4088_1_1706 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_435) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_435 ec64359_4088_1_56 (ec64359_4088_1_1687 q p)

@[reducible] noncomputable def ec64359_4088_1_1707 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_77) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_77 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1469 q p P)

@[reducible] noncomputable def ec64359_4088_1_1708 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_81) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_81 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1461 q p P)

@[reducible] noncomputable def ec64359_4088_1_1709 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_83) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_83 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1464 q p P)

@[reducible] noncomputable def ec64359_4088_1_1710 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_84) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_84 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1470 q p P)

@[reducible] noncomputable def ec64359_4088_1_1711 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_73) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_73 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1467 q p P)

@[reducible] noncomputable def ec64359_4088_1_1717 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_456) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_456 ec64359_4088_1_53 (ec64359_4088_1_1706 q p)

@[reducible] noncomputable def ec64359_4088_1_1732 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_134) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_134 (ec64359_4088_1_766 q p) (ec64359_4088_1_1707 q p P)

@[reducible] noncomputable def ec64359_4088_1_1733 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_126) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_126 (ec64359_4088_1_766 q p) (ec64359_4088_1_1710 q p P)

@[reducible] noncomputable def ec64359_4088_1_1734 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_124) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_124 (ec64359_4088_1_766 q p) (ec64359_4088_1_1711 q p P)

@[reducible] noncomputable def ec64359_4088_1_1735 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_125) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_125 (ec64359_4088_1_766 q p) (ec64359_4088_1_1709 q p P)

@[reducible] noncomputable def ec64359_4088_1_1736 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_129) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_129 (ec64359_4088_1_766 q p) (ec64359_4088_1_1708 q p P)

@[reducible] noncomputable def ec64359_4088_1_1737 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_112) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_112 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1646 q p P)

@[reducible] noncomputable def ec64359_4088_1_1738 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_147) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_147 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1649 q p P)

@[reducible] noncomputable def ec64359_4088_1_1744 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_478) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_478 (ec64359_4088_1_416 q p) (ec64359_4088_1_1717 q p)

@[reducible] noncomputable def ec64359_4088_1_1748 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_173) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_173 ec64359_4088_1_403 (ec64359_4088_1_1738 q p P)

@[reducible] noncomputable def ec64359_4088_1_1749 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_210) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_210 ec64359_4088_1_403 (ec64359_4088_1_1737 q p P)

@[reducible] noncomputable def ec64359_4088_1_1755 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_490) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_490 ec64359_4088_1_50 (ec64359_4088_1_1744 q p)

@[reducible] noncomputable def ec64359_4088_1_1762 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_243) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_243 (ec64359_4088_1_458 q p) (ec64359_4088_1_1749 q p P)

@[reducible] noncomputable def ec64359_4088_1_1763 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_227) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_227 (ec64359_4088_1_458 q p) (ec64359_4088_1_1748 q p P)

@[reducible] noncomputable def ec64359_4088_1_1770 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_511) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_511 ec64359_4088_1_51 (ec64359_4088_1_1755 q p)

@[reducible] noncomputable def ec64359_4088_1_1774 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_290) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_290 (ec64359_4088_1_454 q p) (ec64359_4088_1_1762 q p P)

@[reducible] noncomputable def ec64359_4088_1_1775 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_301) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_301 (ec64359_4088_1_454 q p) (ec64359_4088_1_1763 q p P)

@[reducible] noncomputable def ec64359_4088_1_1776 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_529) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_529 ec64359_4088_1_57 (ec64359_4088_1_1770 q p)

@[reducible] noncomputable def ec64359_4088_1_1784 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_350) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_350 (ec64359_4088_1_420 q p) (ec64359_4088_1_1774 q p P)

@[reducible] noncomputable def ec64359_4088_1_1785 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_347) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_347 (ec64359_4088_1_420 q p) (ec64359_4088_1_1775 q p P)

@[reducible] noncomputable def ec64359_4088_1_1786 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_175) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_175 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1736 q p P)

@[reducible] noncomputable def ec64359_4088_1_1787 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_191) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_191 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1733 q p P)

@[reducible] noncomputable def ec64359_4088_1_1788 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_198) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_198 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1735 q p P)

@[reducible] noncomputable def ec64359_4088_1_1789 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_183) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_183 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1734 q p P)

@[reducible] noncomputable def ec64359_4088_1_1790 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_176) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_176 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1732 q p P)

@[reducible] noncomputable def ec64359_4088_1_1791 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_266) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_266 ec64359_4088_1_403 (ec64359_4088_1_1787 q p P)

@[reducible] noncomputable def ec64359_4088_1_1792 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_271) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_271 ec64359_4088_1_403 (ec64359_4088_1_1786 q p P)

@[reducible] noncomputable def ec64359_4088_1_1793 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_269) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_269 ec64359_4088_1_403 (ec64359_4088_1_1790 q p P)

@[reducible] noncomputable def ec64359_4088_1_1794 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_244) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_244 ec64359_4088_1_403 (ec64359_4088_1_1788 q p P)

@[reducible] noncomputable def ec64359_4088_1_1795 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_230) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_230 ec64359_4088_1_403 (ec64359_4088_1_1789 q p P)

@[reducible] noncomputable def ec64359_4088_1_1799 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec64359_4088_1_65) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec64359_4088_1_65 (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1670 q p P)

@[reducible] noncomputable def ec64359_4088_1_1808 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P)

@[reducible] noncomputable def ec64359_4088_1_1813 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_285) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_285 (ec64359_4088_1_458 q p) (ec64359_4088_1_1794 q p P)

@[reducible] noncomputable def ec64359_4088_1_1814 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_317) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_317 (ec64359_4088_1_458 q p) (ec64359_4088_1_1791 q p P)

@[reducible] noncomputable def ec64359_4088_1_1815 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_304) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_304 (ec64359_4088_1_458 q p) (ec64359_4088_1_1795 q p P)

@[reducible] noncomputable def ec64359_4088_1_1816 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_314) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_314 (ec64359_4088_1_458 q p) (ec64359_4088_1_1793 q p P)

@[reducible] noncomputable def ec64359_4088_1_1817 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_283) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_283 (ec64359_4088_1_458 q p) (ec64359_4088_1_1792 q p P)

@[reducible] noncomputable def ec64359_4088_1_1818 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec64359_4088_1_128) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec64359_4088_1_128 (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1697 q p P)

@[reducible] noncomputable def ec64359_4088_1_1819 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec64359_4088_1_145) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec64359_4088_1_145 (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1696 q p P)

@[reducible] noncomputable def ec64359_4088_1_1826 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P)

@[reducible] noncomputable def ec64359_4088_1_1828 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P)

@[reducible] noncomputable def ec64359_4088_1_1836 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_544) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_544 (ec64359_4088_1_1205 q p P) (ec64359_4088_1_1776 q p)

@[reducible] noncomputable def ec64359_4088_1_1837 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_367) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_367 (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1784 q p P)

@[reducible] noncomputable def ec64359_4088_1_1838 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_357) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_357 (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1785 q p P)

@[reducible] noncomputable def ec64359_4088_1_1839 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_333) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_333 (ec64359_4088_1_454 q p) (ec64359_4088_1_1816 q p P)

@[reducible] noncomputable def ec64359_4088_1_1840 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_349) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_349 (ec64359_4088_1_454 q p) (ec64359_4088_1_1813 q p P)

@[reducible] noncomputable def ec64359_4088_1_1841 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_344) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_344 (ec64359_4088_1_454 q p) (ec64359_4088_1_1817 q p P)

@[reducible] noncomputable def ec64359_4088_1_1842 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_351) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_351 (ec64359_4088_1_454 q p) (ec64359_4088_1_1814 q p P)

@[reducible] noncomputable def ec64359_4088_1_1843 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_345) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_345 (ec64359_4088_1_454 q p) (ec64359_4088_1_1815 q p P)

@[reducible] noncomputable def ec64359_4088_1_1845 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_392) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_392 (ec64359_4088_1_664 q p) (ec64359_4088_1_1838 q p P)

@[reducible] noncomputable def ec64359_4088_1_1846 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_379) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_379 (ec64359_4088_1_664 q p) (ec64359_4088_1_1837 q p P)

@[reducible] noncomputable def ec64359_4088_1_1847 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_555) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_555 (ec64359_4088_1_561 q p) (ec64359_4088_1_1836 q p P)

@[reducible] noncomputable def ec64359_4088_1_1849 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_406) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_406 ec64359_4088_1_55 (ec64359_4088_1_1845 q p P)

@[reducible] noncomputable def ec64359_4088_1_1850 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_411) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_411 ec64359_4088_1_55 (ec64359_4088_1_1846 q p P)

@[reducible] noncomputable def ec64359_4088_1_1851 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_363) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_363 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1842 q p P)

@[reducible] noncomputable def ec64359_4088_1_1852 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_362) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_362 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1839 q p P)

@[reducible] noncomputable def ec64359_4088_1_1853 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_369) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_369 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1843 q p P)

@[reducible] noncomputable def ec64359_4088_1_1854 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_371) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_371 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1840 q p P)

@[reducible] noncomputable def ec64359_4088_1_1855 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_359) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_359 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1841 q p P)

@[reducible] noncomputable def ec64359_4088_1_1859 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_442) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_442 ec64359_4088_1_560 (ec64359_4088_1_1849 q p P)

@[reducible] noncomputable def ec64359_4088_1_1860 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_439) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_439 ec64359_4088_1_560 (ec64359_4088_1_1850 q p P)

@[reducible] noncomputable def ec64359_4088_1_1866 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) ec64359_4088_1_565) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) ec64359_4088_1_565 (ec64359_4088_1_877 q p P) (ec64359_4088_1_1847 q p P)

@[reducible] noncomputable def ec64359_4088_1_1868 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_382) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_382 (ec64359_4088_1_595 P) (ec64359_4088_1_1852 q p P)

@[reducible] noncomputable def ec64359_4088_1_1869 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_377) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_377 (ec64359_4088_1_595 P) (ec64359_4088_1_1851 q p P)

@[reducible] noncomputable def ec64359_4088_1_1870 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_376) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_376 (ec64359_4088_1_595 P) (ec64359_4088_1_1853 q p P)

@[reducible] noncomputable def ec64359_4088_1_1871 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_381) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_381 (ec64359_4088_1_595 P) (ec64359_4088_1_1854 q p P)

@[reducible] noncomputable def ec64359_4088_1_1872 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_387) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_387 (ec64359_4088_1_595 P) (ec64359_4088_1_1855 q p P)

@[reducible] noncomputable def ec64359_4088_1_1878 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_461) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_461 (ec64359_4088_1_418 q p) (ec64359_4088_1_1860 q p P)

@[reducible] noncomputable def ec64359_4088_1_1879 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_455) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_455 (ec64359_4088_1_418 q p) (ec64359_4088_1_1859 q p P)

@[reducible] noncomputable def ec64359_4088_1_1881 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)

@[reducible] noncomputable def ec64359_4088_1_1894 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_405) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_405 (ec64359_4088_1_420 q p) (ec64359_4088_1_1868 q p P)

@[reducible] noncomputable def ec64359_4088_1_1895 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_409) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_409 (ec64359_4088_1_420 q p) (ec64359_4088_1_1869 q p P)

@[reducible] noncomputable def ec64359_4088_1_1896 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_408) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_408 (ec64359_4088_1_420 q p) (ec64359_4088_1_1872 q p P)

@[reducible] noncomputable def ec64359_4088_1_1897 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_412) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_412 (ec64359_4088_1_420 q p) (ec64359_4088_1_1870 q p P)

@[reducible] noncomputable def ec64359_4088_1_1898 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_404) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_404 (ec64359_4088_1_420 q p) (ec64359_4088_1_1871 q p P)

@[reducible] noncomputable def ec64359_4088_1_1901 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_475) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_475 (ec64359_4088_1_72 q p) (ec64359_4088_1_1878 q p P)

@[reducible] noncomputable def ec64359_4088_1_1902 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_469) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_469 (ec64359_4088_1_72 q p) (ec64359_4088_1_1879 q p P)

@[reducible] noncomputable def ec64359_4088_1_1911 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_426) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_426 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1897 q p P)

@[reducible] noncomputable def ec64359_4088_1_1912 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_431) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_431 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1895 q p P)

@[reducible] noncomputable def ec64359_4088_1_1913 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_427) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_427 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1898 q p P)

@[reducible] noncomputable def ec64359_4088_1_1914 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_440) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_440 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1894 q p P)

@[reducible] noncomputable def ec64359_4088_1_1915 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_433) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_433 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1896 q p P)

@[reducible] noncomputable def ec64359_4088_1_1916 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_459) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_459 ec64359_4088_1_55 (ec64359_4088_1_1914 q p P)

@[reducible] noncomputable def ec64359_4088_1_1917 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_453) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_453 ec64359_4088_1_55 (ec64359_4088_1_1912 q p P)

@[reducible] noncomputable def ec64359_4088_1_1918 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_447) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_447 ec64359_4088_1_55 (ec64359_4088_1_1911 q p P)

@[reducible] noncomputable def ec64359_4088_1_1919 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_463) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_463 ec64359_4088_1_55 (ec64359_4088_1_1915 q p P)

@[reducible] noncomputable def ec64359_4088_1_1920 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_448) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_448 ec64359_4088_1_55 (ec64359_4088_1_1913 q p P)

@[reducible] noncomputable def ec64359_4088_1_1922 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_471) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_471 ec64359_4088_1_560 (ec64359_4088_1_1916 q p P)

@[reducible] noncomputable def ec64359_4088_1_1923 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_480) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_480 ec64359_4088_1_560 (ec64359_4088_1_1917 q p P)

@[reducible] noncomputable def ec64359_4088_1_1924 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_479) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_479 ec64359_4088_1_560 (ec64359_4088_1_1920 q p P)

@[reducible] noncomputable def ec64359_4088_1_1925 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_476) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_476 ec64359_4088_1_560 (ec64359_4088_1_1919 q p P)

@[reducible] noncomputable def ec64359_4088_1_1926 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_467) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_467 ec64359_4088_1_560 (ec64359_4088_1_1918 q p P)

@[reducible] noncomputable def ec64359_4088_1_1928 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_496) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_496 (ec64359_4088_1_72 q p) (ec64359_4088_1_1922 q p P)

@[reducible] noncomputable def ec64359_4088_1_1929 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_497) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_497 (ec64359_4088_1_72 q p) (ec64359_4088_1_1925 q p P)

@[reducible] noncomputable def ec64359_4088_1_1930 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_484) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_484 (ec64359_4088_1_72 q p) (ec64359_4088_1_1923 q p P)

@[reducible] noncomputable def ec64359_4088_1_1931 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_486) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_486 (ec64359_4088_1_72 q p) (ec64359_4088_1_1926 q p P)

@[reducible] noncomputable def ec64359_4088_1_1932 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_488) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_488 (ec64359_4088_1_72 q p) (ec64359_4088_1_1924 q p P)

@[reducible] noncomputable def ec64359_4088_1_1936 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_491) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_491 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1901 q p P)

@[reducible] noncomputable def ec64359_4088_1_1937 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_498) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_498 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1902 q p P)

@[reducible] noncomputable def ec64359_4088_1_1938 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_506) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_506 (ec64359_4088_1_419 q p) (ec64359_4088_1_1937 q p P)

@[reducible] noncomputable def ec64359_4088_1_1939 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_508) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_508 (ec64359_4088_1_419 q p) (ec64359_4088_1_1936 q p P)

@[reducible] noncomputable def ec64359_4088_1_1940 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_536) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_536 (ec64359_4088_1_613 P) (ec64359_4088_1_1939 q p P)

@[reducible] noncomputable def ec64359_4088_1_1941 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_531) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_531 (ec64359_4088_1_613 P) (ec64359_4088_1_1938 q p P)

@[reducible] noncomputable def ec64359_4088_1_1942 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_542) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_542 (ec64359_4088_1_450 q p) (ec64359_4088_1_1941 q p P)

@[reducible] noncomputable def ec64359_4088_1_1943 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_538) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_538 (ec64359_4088_1_450 q p) (ec64359_4088_1_1940 q p P)

@[reducible] noncomputable def ec64359_4088_1_1946 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_518) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_518 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1928 q p P)

@[reducible] noncomputable def ec64359_4088_1_1947 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_517) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_517 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1931 q p P)

@[reducible] noncomputable def ec64359_4088_1_1948 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_509) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_509 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1932 q p P)

@[reducible] noncomputable def ec64359_4088_1_1949 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_510) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_510 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1930 q p P)

@[reducible] noncomputable def ec64359_4088_1_1950 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_512) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_512 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1929 q p P)

@[reducible] noncomputable def ec64359_4088_1_1951 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_553 ec64359_4088_1_56 (ec64359_4088_1_1943 q p P)

@[reducible] noncomputable def ec64359_4088_1_1952 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_554) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_554 ec64359_4088_1_56 (ec64359_4088_1_1942 q p P)

@[reducible] noncomputable def ec64359_4088_1_1958 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_526) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_526 (ec64359_4088_1_419 q p) (ec64359_4088_1_1949 q p P)

@[reducible] noncomputable def ec64359_4088_1_1959 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_535) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_535 (ec64359_4088_1_419 q p) (ec64359_4088_1_1948 q p P)

@[reducible] noncomputable def ec64359_4088_1_1960 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_527) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_527 (ec64359_4088_1_419 q p) (ec64359_4088_1_1950 q p P)

@[reducible] noncomputable def ec64359_4088_1_1961 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_528) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_528 (ec64359_4088_1_419 q p) (ec64359_4088_1_1947 q p P)

@[reducible] noncomputable def ec64359_4088_1_1962 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_534) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_534 (ec64359_4088_1_419 q p) (ec64359_4088_1_1946 q p P)

@[reducible] noncomputable def ec64359_4088_1_1963 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_569) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_569 ec64359_4088_1_50 (ec64359_4088_1_1952 q p P)

@[reducible] noncomputable def ec64359_4088_1_1964 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_568) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_568 ec64359_4088_1_50 (ec64359_4088_1_1951 q p P)

@[reducible] noncomputable def ec64359_4088_1_1966 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_545) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_545 ec64359_4088_1_56 (ec64359_4088_1_1959 q p P)

@[reducible] noncomputable def ec64359_4088_1_1967 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_539) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_539 ec64359_4088_1_56 (ec64359_4088_1_1962 q p P)

@[reducible] noncomputable def ec64359_4088_1_1968 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_543) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_543 ec64359_4088_1_56 (ec64359_4088_1_1958 q p P)

@[reducible] noncomputable def ec64359_4088_1_1969 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_540) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_540 ec64359_4088_1_56 (ec64359_4088_1_1960 q p P)

@[reducible] noncomputable def ec64359_4088_1_1970 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_541) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_541 ec64359_4088_1_56 (ec64359_4088_1_1961 q p P)

@[reducible] noncomputable def ec64359_4088_1_1975 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_583) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_583 (ec64359_4088_1_416 q p) (ec64359_4088_1_1963 q p P)

@[reducible] noncomputable def ec64359_4088_1_1976 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_578) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_578 (ec64359_4088_1_416 q p) (ec64359_4088_1_1964 q p P)

@[reducible] noncomputable def ec64359_4088_1_1979 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_557) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_557 (ec64359_4088_1_450 q p) (ec64359_4088_1_1967 q p P)

@[reducible] noncomputable def ec64359_4088_1_1980 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_558) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_558 (ec64359_4088_1_450 q p) (ec64359_4088_1_1970 q p P)

@[reducible] noncomputable def ec64359_4088_1_1981 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_550) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_550 (ec64359_4088_1_450 q p) (ec64359_4088_1_1969 q p P)

@[reducible] noncomputable def ec64359_4088_1_1982 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_552) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_552 (ec64359_4088_1_450 q p) (ec64359_4088_1_1968 q p P)

@[reducible] noncomputable def ec64359_4088_1_1983 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_551) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_551 (ec64359_4088_1_450 q p) (ec64359_4088_1_1966 q p P)

@[reducible] noncomputable def ec64359_4088_1_1984 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) ec64359_4088_1_599) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) ec64359_4088_1_599 ec64359_4088_1_57 (ec64359_4088_1_1976 q p P)

@[reducible] noncomputable def ec64359_4088_1_1985 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec64359_4088_1_607) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec64359_4088_1_607 ec64359_4088_1_57 (ec64359_4088_1_1975 q p P)

@[reducible] noncomputable def ec64359_4088_1_1986 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_566) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_566 ec64359_4088_1_50 (ec64359_4088_1_1979 q p P)

@[reducible] noncomputable def ec64359_4088_1_1987 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_563) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_563 ec64359_4088_1_50 (ec64359_4088_1_1980 q p P)

@[reducible] noncomputable def ec64359_4088_1_1988 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_570) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_570 ec64359_4088_1_50 (ec64359_4088_1_1982 q p P)

@[reducible] noncomputable def ec64359_4088_1_1989 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_564) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_564 ec64359_4088_1_50 (ec64359_4088_1_1981 q p P)

@[reducible] noncomputable def ec64359_4088_1_1990 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_567) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_567 ec64359_4088_1_50 (ec64359_4088_1_1983 q p P)

@[reducible] noncomputable def ec64359_4088_1_1996 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)

@[reducible] noncomputable def ec64359_4088_1_1999 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)

@[reducible] noncomputable def ec64359_4088_1_2020 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_586) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_586 (ec64359_4088_1_416 q p) (ec64359_4088_1_1987 q p P)

@[reducible] noncomputable def ec64359_4088_1_2021 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_580) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_580 (ec64359_4088_1_416 q p) (ec64359_4088_1_1986 q p P)

@[reducible] noncomputable def ec64359_4088_1_2022 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_584) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_584 (ec64359_4088_1_416 q p) (ec64359_4088_1_1988 q p P)

@[reducible] noncomputable def ec64359_4088_1_2023 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_581) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_581 (ec64359_4088_1_416 q p) (ec64359_4088_1_1989 q p P)

@[reducible] noncomputable def ec64359_4088_1_2024 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_582) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_582 (ec64359_4088_1_416 q p) (ec64359_4088_1_1990 q p P)

@[reducible] noncomputable def ec64359_4088_1_2028 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) ec64359_4088_1_598) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) ec64359_4088_1_598 ec64359_4088_1_57 (ec64359_4088_1_2023 q p P)

@[reducible] noncomputable def ec64359_4088_1_2029 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) ec64359_4088_1_605) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) ec64359_4088_1_605 ec64359_4088_1_57 (ec64359_4088_1_2021 q p P)

@[reducible] noncomputable def ec64359_4088_1_2030 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) ec64359_4088_1_603) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) ec64359_4088_1_603 ec64359_4088_1_57 (ec64359_4088_1_2020 q p P)

@[reducible] noncomputable def ec64359_4088_1_2031 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) ec64359_4088_1_601) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) ec64359_4088_1_601 ec64359_4088_1_57 (ec64359_4088_1_2024 q p P)

@[reducible] noncomputable def ec64359_4088_1_2032 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) ec64359_4088_1_596) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) ec64359_4088_1_596 ec64359_4088_1_57 (ec64359_4088_1_2022 q p P)

@[reducible] noncomputable def ec64359_4088_1_2035 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)

@[reducible] noncomputable def ec64359_4088_1_2037 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)

@[reducible] noncomputable def ec64359_4088_1_2046 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)

@[reducible] noncomputable def ec64359_4088_1_2051 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)

@[reducible] noncomputable def ec64359_4088_1_2053 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)

@[reducible] noncomputable def ec64359_4088_1_3669 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_437 q p

@[reducible] noncomputable def ec64359_4088_1_3671 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_853 q p P

@[reducible] noncomputable def ec64359_4088_1_3676 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1201 q p P

@[reducible] noncomputable def ec64359_4088_1_3678 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1667 q p P

@[reducible] noncomputable def ec64359_4088_1_3696 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec64359_4088_1_32) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1672 q p P

@[reducible] noncomputable def ec64359_4088_1_3697 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec64359_4088_1_65) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1799 q p P

@[reducible] noncomputable def ec64359_4088_1_3699 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1594 q p P

@[reducible] noncomputable def ec64359_4088_1_3705 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1196 q p P

@[reducible] noncomputable def ec64359_4088_1_3706 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec64359_4088_1_43) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1671 q p P

@[reducible] noncomputable def ec64359_4088_1_3708 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1808 q p P

@[reducible] noncomputable def ec64359_4088_1_3711 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1826 q p P

@[reducible] noncomputable def ec64359_4088_1_3714 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1361 q p P

@[reducible] noncomputable def ec64359_4088_1_3721 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3699 q p P

@[reducible] noncomputable def ec64359_4088_1_3725 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3708 q p P

@[reducible] noncomputable def ec64359_4088_1_3729 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3705 q p P

@[reducible] noncomputable def ec64359_4088_1_3731 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3678 q p P

@[reducible] noncomputable def ec64359_4088_1_3732 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec64359_4088_1_65) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3697 q p P

@[reducible] noncomputable def ec64359_4088_1_3733 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3714 q p P

@[reducible] noncomputable def ec64359_4088_1_3744 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_3669 q p

@[reducible] noncomputable def ec64359_4088_1_3754 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3699 q p P

@[reducible] noncomputable def ec64359_4088_1_3756 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3678 q p P

@[reducible] noncomputable def ec64359_4088_1_3759 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3671 q p P

@[reducible] noncomputable def ec64359_4088_1_3763 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3711 q p P

@[reducible] noncomputable def ec64359_4088_1_3764 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec64359_4088_1_43) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3706 q p P

@[reducible] noncomputable def ec64359_4088_1_3765 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec64359_4088_1_32) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3696 q p P

@[reducible] noncomputable def ec64359_4088_1_3767 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3705 q p P

@[reducible] noncomputable def ec64359_4088_1_3770 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3676 q p P

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Multiply
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The filtered multiplication identity

For a fixed pair of input bins the product of the representatives is
congruent to the sum of representatives over retained packets (the heart
of Lemma t:transfer).

We include even the pairs with an unaccepted input bin. The localization
argument handles all pairs uniformly; a pair of possible shallow points
automatically qualifies for acceptance, and moreover retention of an
output bin at their sum, by the zone fraction geometry.

This gives localization to a region where we can patch in an argument
using the exact genuine-vector identity. There we reason by high depth
rather than just affine depth plus precision. In particular we take
advantage of the wider strips for remainders.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

open Params (Bin)

variable {i : ℕ} {b c w : p.Bin} {P Q : Plane}

@[reducible] noncomputable def ec2407_2229_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec2407_2229_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) (nat_lit 1)

@[reducible] noncomputable def ec2407_2229_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_5

@[reducible] noncomputable def ec2407_2229_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec2407_2229_1_3

@[reducible] noncomputable def ec2407_2229_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_11

@[reducible] noncomputable def ec2407_2229_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_23

@[reducible] noncomputable def ec2407_2229_1_30 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec2407_2229_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec2407_2229_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_27

@[reducible] noncomputable def ec2407_2229_1_32 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) (nat_lit 1) ec2407_2229_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12330704))

@[reducible] noncomputable def ec2407_2229_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_31

@[reducible] noncomputable def ec2407_2229_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_35

@[reducible] noncomputable def ec2407_2229_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_38

@[reducible] noncomputable def ec2407_2229_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_39

@[reducible] noncomputable def ec2407_2229_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_40

@[reducible] noncomputable def ec2407_2229_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_46

@[reducible] noncomputable def ec2407_2229_1_50 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) ec2407_2229_1_5 ec2407_2229_1_25 ec2407_2229_1_32

@[reducible] noncomputable def ec2407_2229_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_49

@[reducible] noncomputable def ec2407_2229_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_51

@[reducible] noncomputable def ec2407_2229_1_77 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec2407_2229_1_12) (fun (x : Fin ec2407_2229_1_12) ↦ Real) (Fin.fintype ec2407_2229_1_12) fun (i : Fin ec2407_2229_1_12) ↦ Real.norm) P

@[reducible] noncomputable def ec2407_2229_1_80 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec2407_2229_1_77 P)

@[reducible] noncomputable def ec2407_2229_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec2407_2229_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec2407_2229_1_3 ec2407_2229_1_69 ec2407_2229_1_30

@[reducible] noncomputable def ec2407_2229_1_93 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) ec2407_2229_1_11 ec2407_2229_1_45 ec2407_2229_1_50

@[reducible] noncomputable def ec2407_2229_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec2407_2229_1_17 ec2407_2229_1_92

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_CopyLaw
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instT2SpaceRates _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copy cost, triangle, and dilations

Corollary 4.1, Lemma 4.3, and the prose on translations/dilations.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

/-- Lemma 4.3. -/
def TriangleWidthLaw : Prop :=
  ∀ {K S : Type} [Field K] (p : Rates K S) (a : Fin 3 → S),
    2 * p.width a ≤ p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0)

open Filter Topology

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Patch
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instT2SpaceRates _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width on a convex Euclidean patch
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

/-- In any ordinary system, on an isometrically embedded convex region,
width equals normalized Gaussian width. -/
def FlatLaw : Prop :=
  ∀ {K S E : Type} [Field K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [DecidableEq E]
    (p : Rates K S)
    (C : Set E), Convex ℝ C →
    ∀ (f : C → S), (∀ x y, p.d (f x) (f y) = dist x y) →
    ∀ {I : Type} [Fintype I] (g : I → C),
      p.width (f ∘ g) = W (Finset.univ.image (fun i => (g i : E)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Placement
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instT2SpaceRates _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sites and distances

Ordinary spectral functionals; prose of §3 and transport / width estimates.
Compare TensorPrice.Labels and also Tensor.Flat.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical
variable {K S T I J : Type} [Field K]

/-- Cost laws. -/
structure PlacementRules (p : Rates K S) : Prop where
  d_self (a) : p.d a a = 0
  d_comm (a b) : p.d a b = p.d b a
  d_nonneg (a b) : 0 ≤ p.d a b
  triangle (a b c) : p.d a c ≤ p.d a b + p.d b c
  width_mono {I J : Type} [Finite I] [Finite J] (f : I → S) (g : J → S)
    (h : Set.range f ⊆ Set.range g) : p.width f ≤ p.width g
  label {I : Type} [Finite I] (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    p (Raw.label K f X).obj = p.width f * bits X
  wire (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p (Raw.edge K a b X).obj = p.d a b * bits X

  width_pair (a b : S) : p.width (cond · a b) = p.d a b
  width_ge {I : Type} [Finite I] (f : I → S) (i j : I) :
    p.d (f i) (f j) ≤ p.width f
  width_le {I J : Type} [Finite I] [Fintype J]
    (f : I → S) (a b : J → S) (h : Spans f a b) :
    p.width f ≤ ∑ j, p.d (a j) (b j)

  move {I : Type} [Fintype I] (A : I → Type) [∀ i, Finite (A i)]
    (t : (∀ i, A i) → K) (f g : I → S) :
    |p (deployed A t f) - p (deployed A t g)| ≤
      ∑ i, p.d (f i) (g i) * bits (A i)

  sum {I J X : Type} [Finite I] [Nonempty I] [Fintype J] [Finite X]
    (f : I → S) (L : Layout S X) (supp : L.supp ⊆ Set.range f) (t : J → X → K)
    (h : ∑ j, t j ≠ 0) :
    ∃ j, t j ≠ 0 ∧
      p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width f * bits J

  direct {I J X : Type} [Finite I] [Nonempty I] [Fintype J] [Finite X]
    (f : I → S) (L : Layout S X) (supp : L.supp ⊆ Set.range f)
    (t : J → X → K) (read : ∀ i, Reads L t (f i)) :
    SoftEq (p.width f) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj)

class Placements : Prop where
  finite {K S : Type} [Field K] [Finite S] (p : Obj K S → ℝ) :
    Scaled p ↔ IsRates p
  wiring (K S : Type) [Field K] : Wiring K S
  collapsed {K S : Type} [Field K] [Subsingleton S] (p : Obj K S → ℝ) :
    Scaled p ↔ ∀ x, p x = 0
  rules {K S : Type} [Field K] (p : Rates K S) : PlacementRules p
  separate {K S : Type} [Field K] (p : Rates K S) :
    ∃ (T : Type) (_ : MetricSpace T) (f : S → T) (q : Rates K T),
      q.d = dist ∧ Function.Surjective f ∧
      (∀ a b, p.d a b = dist (f a) (f b)) ∧
      (∀ x, q (Obj.map f x) = p x)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Space
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instT2SpaceRates _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spatial geometry

For ordinary prices; and modularity persisting where applicable.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

def JointConvexity : Prop :=
  ∀ {K S T : Type} [Field K] (p : Rates K T)
    (x : Obj K S) (f g h : S → T) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
    (∀ i, p.d (f i) (h i) ≤ t * p.d (f i) (g i)) →
    (∀ i, p.d (h i) (g i) ≤ (1 - t) * p.d (f i) (g i)) →
    p (Obj.map h x) ≤ (1 - t) * p (Obj.map f x) + t * p (Obj.map g x)

open Filter Topology

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_SpectralPrice_Laws
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral-space inputs

The class `SpectralPrice` collects the spectral comparison and geometry laws.

Tensor rates use binary logarithms. Plane prices use natural logarithms.
We set the rate of the zero tensor to zero, so comparisons of logarithmic
values concern nonzero tensors unless specified otherwise.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

/-- Shared parameters. The class fields can be used as instances via
`open scoped SpectralPrice` when given an instance of `SpectralPrice`. -/
class SpectralPrice : Prop where
  canon : PriceCorrespondence
  world : PriceHull
  placements : Placements
  flat : FlatLaw
  copy : CopyLaw
  joint : JointConvexity
  triangle : TriangleWidthLaw
  cloning : LabelCopyBound
  widthScale : WidthScale
  spectral : Spectral

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end


