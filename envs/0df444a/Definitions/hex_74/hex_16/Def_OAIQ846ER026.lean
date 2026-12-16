-- Prove2me | Definitions.hex_74.hex_16.Def_OAIQ846ER026
-- name    : OAIQ846ER026
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T15:00:50.360084+00:00
-- url     : https://prove2.me/theorems/7416772f-12e8-5c10-9503-ed5bef97d851
-- title:
--   Definitions bundle OAIQ846ER026 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1144 declarations of OpenAI's Lean: 713 definitions, 2 inductive types or structures and 429 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.fan`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.Search`, `OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CanRawSeed`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CanSeed`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CanSeedAt`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Initial.destinations`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.IsRawSeed`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.IsSeedAt`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Tagged`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Tracks`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_1`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_10`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_100`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_101`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_102`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_103`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_105`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_106`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_11`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_110`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_111`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_114`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_115`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_116`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_117`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_119`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_12`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_120`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_121`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_122`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_125`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_127`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_128`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_13`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_131`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_132`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_133`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_137`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ec62705_1028_1_138` and 675 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ExtendedRiemannHypothesis_Activation_Transfer_Momentum`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Momentum.lean), [`ExtendedRiemannHypothesis_Activation_Transfer_Profile`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Profile.lean), [`ExtendedRiemannHypothesis_Reflection_Fan_Tree`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Fan/Tree.lean), [`ExtendedRiemannHypothesis_Resonance_Integration_Digits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Digits.lean), [`ExtendedRiemannHypothesis_Resonance_Propagate_Band`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Band.lean), [`ExtendedRiemannHypothesis_Resonance_Propagate_Engine`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Engine.lean), [`ExtendedRiemannHypothesis_Resonance_Propagate_Potential`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Potential.lean), [`ExtendedRiemannHypothesis_Resonance_Propagate_Tagged`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Tagged.lean), [`ExtendedRiemannHypothesis_Resonance_Seed_Defs`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Defs.lean), [`ExtendedRiemannHypothesis_Resonance_Seed_Localize`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Localize.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean).
--
--   **Imports.** It imports the bundles `OAIQ846ER013`, `OAIQ846ER014` and `OAIQ846ER015` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER035`, `OAIQ846ER036`, `OAIQ846ER037` and `OAIQ846ER038`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.digit_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CanRawSeed.toCanSeed_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.digits_q846`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_1553_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_1590_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.freq_pos_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1393_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_157_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_99_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.speed_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.eventually_size_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3962_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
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
import Mathlib.NumberTheory.NumberField.Basic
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
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Definitions.hex_e0.hex_88.Def_OAIQ846ER013
import Definitions.hex_1c.hex_d1.Def_OAIQ846ER014
import Definitions.hex_ca.hex_c2.Def_OAIQ846ER015

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Momentum
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.not_pass _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Topology and linear coordinates of momentum space

We use ordinary topology of a compact subspace of a product. Note that since the indexing
is uncountable, it's important not to rely on sequential compactness.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set Filter Topology
open scoped RealInnerProductSpace


lemma coord_neg (P : Momentum) (u : Plane) : P.coord (-u) = - P.coord u := by
  refine denseRange_of.induction_on P
    (isClosed_eq (continuous_coord _) (continuous_coord _).neg) ?_
  simp

lemma coord_smul (P : Momentum) (a : ℝ) (u : Plane) :
    P.coord (a • u) = a * P.coord u := by
  have c : Continuous fun Q : Momentum => (a : EReal) * Q.coord u :=
    continuous_iff_continuousAt.mpr fun _ =>
      EReal.Tendsto.const_mul ((continuous_coord u).tendsto _) (by simp) (by simp)
  refine denseRange_of.induction_on P (isClosed_eq (continuous_coord _) c) ?_
  simp [real_inner_smul_left]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Profile
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.not_pass _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Continuous extension of piecewise linear profiles to momentum space
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PL
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Momentum Filter

lemma exists_extension (f : PL) :
    ∃ g : Momentum → EReal, Continuous g ∧ ∀ x, g (of x) = f x := by
  induction f using PL.induction with
  | pair a =>
    refine ⟨fun P => P.coord a.site + a.b,
      (cont_add _).comp (continuous_coord _), fun x => ?_⟩
    simp [Pair.apply_def]
  | sup f g hf hg =>
    obtain ⟨F,cF,hF⟩ := hf
    obtain ⟨G,cG,hG⟩ := hg
    exact ⟨_, cF.sup cG, by simp [hF,hG, EReal.coe_strictMono.monotone.map_max]⟩
  | inf f g hf hg =>
    obtain ⟨F,cF,hF⟩ := hf
    obtain ⟨G,cG,hG⟩ := hg
    exact ⟨_, cF.inf cG, by simp [hF,hG, EReal.coe_strictMono.monotone.map_min]⟩

/-- Extension to momentum space. -/
def eval (f : PL) : Momentum → EReal := (exists_extension f).choose

@[fun_prop] lemma continuous_eval (f : PL) : Continuous f.eval :=
  (exists_extension f).choose_spec.1


@[simp high] lemma eval_of (f : PL) (x : Plane) : f.eval (of x) = f x :=
  (exists_extension f).choose_spec.2 x

lemma eval_eq (f : PL) {g : Momentum → EReal} (cg : Continuous g) (h : ∀ x, (f x : EReal) = g (of x))
    (P : Momentum) : f.eval P = g P :=
  denseRange_of.induction_on P (isClosed_eq f.continuous_eval cg) fun x => (eval_of f x).trans (h x)

@[simp] lemma eval_pair (a : Pair) (P : Momentum) :
    a.pl.eval P = P.coord a.site + a.b :=
  eval_eq _ ((cont_add _).comp (continuous_coord _)) (by simp [Pair.apply_def]) P

@[simp] lemma eval_const (c : ℝ) (P : Momentum) : (PL.const c).eval P = c :=
  eval_eq _ continuous_const (by simp) P

@[simp] lemma eval_zero (P : Momentum) : (0 : PL).eval P = 0 := eval_const 0 P

@[simp] lemma eval_sup (f g : PL) (P : Momentum) :
    (f ⊔ g).eval P = max (f.eval P) (g.eval P) :=
  eval_eq _ (f.continuous_eval.sup g.continuous_eval)
    (by simp [EReal.coe_strictMono.monotone.map_max]) P

@[simp] lemma eval_inf (f g : PL) (P : Momentum) :
    (f ⊓ g).eval P = min (f.eval P) (g.eval P) :=
  eval_eq _ (f.continuous_eval.inf g.continuous_eval)
    (by simp [EReal.coe_strictMono.monotone.map_min]) P

@[simp] lemma eval_neg (f : PL) (P : Momentum) : (-f).eval P = - f.eval P :=
  eval_eq _ f.continuous_eval.neg (by simp) P

@[simp] lemma eval_smul (f : PL) (c : ℝ) (P : Momentum) :
    (c • f).eval P = c * f.eval P := by
  have hc : Continuous fun X => (c : EReal) * f.eval X :=
    continuous_iff_continuousAt.mpr fun X =>
      EReal.Tendsto.const_mul (f.continuous_eval.tendsto X) (by simp) (by simp)
  exact eval_eq _ hc (by simp) P

end OAI.NumberTheory.ExtendedRiemannHypothesis.PL
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Tree
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Half-space decision trees

Sectors, their sides, and a logarithmic-depth binary search tree that sorts
points into bins. Branches may be taken on the boundaries arbitrarily.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

variable {n : ℕ} (f : Fan n)

/-- Binary search certificate: within `d` further decisions, the known
half-planes with inner normals `path` can be enlarged to include all sides
of some bin. -/
inductive Search (f : Fan n) : Finset Plane → ℕ → Prop where
  | leaf {path d} (i : Bin n) (h : f.sides i ⊆ path) : Search f path d
  | branch {path d} (v : Plane) (v0 : v ≠ 0)
      (plus : Search f (insert v path) d)
      (minus : Search f (insert (-v) path) d) :
      Search f path (d + 1)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# High seed

Common interface for both stages of producing a high seed.
See also the variant in `Resonance.Seed.Bank`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor Primes

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- Seed predicate on a view and observable, at specified wall height. -/
structure IsSeedAt (Z : ℕ → ℝ → ℝ)
    (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (F : Profile)
    {E : Type} [Finite E] (V : View Plane E)
    {n : ℕ} (o : Sig n E (𝓞 K)) : Prop where
  birth : H.center V ≤ J.center V + n * (C / d.R)
  standalone : Saturation Q J C d F V o
  height (i : Fin n) (e : E) : WidthLE (o i e) (Real.log d.R ^ C)
  bank : ∃ S : SeedBank K n E, S.ValidAt Q.q s.m C (Z s.m S.M) V o

/-- Raw seed after the filtered pulse. -/
abbrev IsRawSeed (Q : DigitPrime K) :=
  IsSeedAt (sa := sa) SeedBank.rawZ Q

/-- Ability to produce seeds (either stage). Precision constants and label counts
quantified as at `HasDigitCircuits`, here asking only for high positions. -/
def CanSeedAt (Z : ℕ → ℝ → ℝ) (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ d : Digit s, ¬ d.low →
      ∀ F : Profile, ApertureProfile F →
        ∀ᶠ n in Filter.atTop,
          ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
            (V : View Plane E) (o : Sig n E (𝓞 K)),
            IsSeedAt Z Q H J C d F V o

/-- Production of raw seeds after the filtered pulse. -/
abbrev CanRawSeed (Q : DigitPrime K) :=
  CanSeedAt SeedBank.rawZ Q

/-- Production of seeds for upgrading. -/
abbrev CanSeed (Q : DigitPrime K) :=
  CanSeedAt SeedBank.splitZ Q

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

variable {b : Bool} {x y : ℝ}

local infixl:65 " +ₗ " => RealTerm.add
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem mul_rules (b : Bool) (x y : ℝ) :
    (0 < x → 0 < y → 0 < x * y) ∧
    (0 < x → y < 0 → x * y < 0) ∧
    (x < 0 → 0 < y → x * y < 0) ∧
    (x < 0 → y < 0 → 0 < x * y) ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ x * y) ∧
    (0 ≤ x → y ≤ 0 → x * y ≤ 0) ∧
    (x ≤ 0 → 0 ≤ y → x * y ≤ 0) ∧
    (x ≤ 0 → y ≤ 0 → 0 ≤ x * y) ∧
    (0 ≤ x → x ≤ 0 → x * y = 0) ∧
    (0 ≤ y → y ≤ 0 → x * y = 0) ∧
    (0 < x * y → L b (x * y) = L b x +ₗ L b y) ∧
    (x * y < 0 → L b (x * y) = L b x +ₗ L b y) := by
  have h (e : x * y ≠ 0) := L_mul (b := b) (left_ne_zero_of_mul e) (right_ne_zero_of_mul e)

  exact ⟨mul_pos, mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos, mul_pos_of_neg_of_neg,
    mul_nonneg, mul_nonpos_of_nonneg_of_nonpos, mul_nonpos_of_nonpos_of_nonneg,
    mul_nonneg_of_nonpos_of_nonpos,
    fun p q => by simp [le_antisymm q p], fun p q => by simp [le_antisymm q p],
    fun p => h p.ne', fun p => h p.ne⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem Kproduct (b : Bool) (n k u v : Nat) (e : n.beq (u ^ k * v) = true)
    (p : ((1 : Nat).ble u && (1 : Nat).ble v) = true) :
    K b n 1 = (k ⋆ₗ K b u 1) +ₗ K b v 1 := by
  have hu : 0 < ((u ^ k : Nat):ℝ) := by rw [Nat.cast_pow]; exact pow_pos (pos p).1 _
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Nat.cast_mul, L_mul hu.ne' (pos p).2.ne', Kpow]
  simp [K, RealTerm.add]

theorem enclose (b : Bool) (n d l u : Nat) (p : (1 : Nat).ble n = true)
    (h : (((1 : ℕ) <<< l).ble (n ^ d) && (n ^ d).ble (1 <<< u)) = true) :
    l ⋆ₗ L b 2 ≤ d ⋆ₗ K b n 1 ∧
    d ⋆ₗ K b n 1 ≤ u ⋆ₗ L b 2 := by
  rw [← K2, ← Kpow, ← Kpow, ← Kpow]
  simp only [Nat.shiftLeft_eq, one_mul] at h
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp h
  have hn : 0 < n := Nat.le_of_ble_eq_true p
  exact ⟨L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hl)),
    L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hu))⟩

end Scale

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

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Integration_Digits
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Completing the digits

Combine the pulse price estimates with low propagation or extraction
of seed geometry. We get the low and high halves, the latter before
further splitting.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes

variable {K : Type} [Field K] [NumberField K]

/-!
## Low signals and low digits

In a low digit circuit, before or after extensions, we take one low
signal per lane: the full input value. Its residue is exactly `A`.
We check the size conditions and that the total charge is the toll
for copying the label vector `A`. With the low propagation theorem
and the required price estimates, we get a full circuit.
-/

section

variable (Q : DigitPrime K) (p : Params Q.q)
variable {sa : ScaleParams} (s : Scale Q.q sa) {n : ℕ}

namespace Initial

/-- Destination of copies in the low case. -/
def destinations {q : ℕ} (p : Params q) : Finset Plane :=
  {(10 * p.k : ℝ) • axis}

end Initial

end

/-! ## High seeds -/

/-! ## Result -/

open Reflection.Mirror

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Band
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The band of normalized horizontal momentum

In the propagation lemma (t:prop), an estimate is sought at each node
when the normalized horizontal momentum (horizontal momentum divided
by assigned degree) lies in the node's band. This is a fixed interval
(the window) progressively trimmed with node height.

This file controls errors when the estimate is propagated across

* a multiplication with pinning as in (t:pin);
* a permutation, using the large wall of the controller.

In each case we want to propagate through a product `x * y`. If output
momentum `P = Px + Py` is in band, the relevant operand momenta are
again in band: their normalized horizontals are sufficiently close to
the output's. Across other gates propagation costs no band loss.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}

namespace Propagate

namespace Window

variable {p : Params q}

variable (w : Window p) {h h' i : ℕ} {P : Plane}

theorem ec63037_3387_1_136 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_58 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_98 Px) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_58 q p) → @LT.lt Real Real.instLT (ec63037_3387_1_98 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec63037_3387_1_58 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_98 Px) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec63037_3387_1_58 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec63037_3387_1_98 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_58 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_98 Px) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_58 q p) → @LE.le Real Real.instLE (ec63037_3387_1_98 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec63037_3387_1_58 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_98 Px) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec63037_3387_1_58 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec63037_3387_1_98 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_58 q p) → @LE.le Real Real.instLE (ec63037_3387_1_58 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_98 Px) → @LE.le Real Real.instLE (ec63037_3387_1_98 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_58 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_98 Px)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_58 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_98 Px)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)

theorem ec63037_3387_1_145 :
    ∀ (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (ec63037_3387_1_117 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_47 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec63037_3387_1_117 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec63037_3387_1_47 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_117 Px) → @LE.le Real Real.instLE (ec63037_3387_1_117 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_47 i) → @LE.le Real Real.instLE (ec63037_3387_1_47 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_117 Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_47 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_117 Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_47 i)))))))) :=
  fun (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i)).2.2.2.2.2.2

theorem ec63037_3387_1_223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec63037_3387_1_217 q p i Px)

theorem ec63037_3387_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec63037_3387_1_217 q p i Px)

theorem ec63037_3387_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec63037_3387_1_1 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec63037_3387_1_79 (ec63037_3387_1_1 q p) ec63037_3387_1_234 (ec63037_3387_1_6 q p)

theorem ec63037_3387_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec63037_3387_1_53 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec63037_3387_1_28 i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_137 ec63037_3387_1_139) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_224 q p i Px (ec63037_3387_1_53 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec63037_3387_1_28 i)) ec63037_3387_1_137 ec63037_3387_1_139 (ec63037_3387_1_220 q p i Px ec63037_3387_1_76 (ec63037_3387_1_53 i) (ec63037_3387_1_210 q p i Px) (ec63037_3387_1_237 q p i Px)) (ec63037_3387_1_220 q p i Px ec63037_3387_1_77 (ec63037_3387_1_28 i) (ec63037_3387_1_211 q p i Px) (ec63037_3387_1_236 q p i Px))

theorem ec63037_3387_1_243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_137 ec63037_3387_1_139) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_242 q p i Px (ec63037_3387_1_46 i).1

theorem ec63037_3387_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec63037_3387_1_16 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec63037_3387_1_80 ec63037_3387_1_69) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_220 q p i Px ec63037_3387_1_69 (ec63037_3387_1_16 q p) (ec63037_3387_1_203 q p Px) (ec63037_3387_1_241 q p i Px)

theorem ec63037_3387_1_248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 15)) ec63037_3387_1_182) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_182 Bool.false (nat_lit 15) (ec63037_3387_1_243 q p i Px)

theorem ec63037_3387_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000) (ec63037_3387_1_16 q p))) (Nat.mul (nat_lit 6000) ec63037_3387_1_125) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_221 q p i Px (ec63037_3387_1_16 q p) ec63037_3387_1_125 (nat_lit 6000) (ec63037_3387_1_245 q p i Px)

theorem ec63037_3387_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec63037_3387_1_16 q p)) (Nat.mul (nat_lit 4) ec63037_3387_1_124) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_231 q p i Px (nat_lit 4) (ec63037_3387_1_247 q p i Px)

theorem ec63037_3387_1_251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec63037_3387_1_16 q p)) (Nat.mul (nat_lit 8) ec63037_3387_1_124) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_231 q p i Px (nat_lit 8) (ec63037_3387_1_247 q p i Px)

theorem ec63037_3387_1_252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec63037_3387_1_65 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec63037_3387_1_80 ec63037_3387_1_61) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_220 q p i Px ec63037_3387_1_61 (ec63037_3387_1_65 q p) (ec63037_3387_1_201 q p Px) (ec63037_3387_1_246 q p i Px)

theorem ec63037_3387_1_254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (ec63037_3387_1_65 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec63037_3387_1_80 ec63037_3387_1_61) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_219 q p i Px ec63037_3387_1_61 (ec63037_3387_1_65 q p) (ec63037_3387_1_201 q p Px) (ec63037_3387_1_246 q p i Px)

theorem ec63037_3387_1_255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (ec63037_3387_1_64 q p) ec63037_3387_1_113 → @Eq Real (ec63037_3387_1_64 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000) (ec63037_3387_1_16 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_130 ec63037_3387_1_113) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_230 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000) (ec63037_3387_1_16 q p)) (ec63037_3387_1_64 q p) ec63037_3387_1_130 ec63037_3387_1_113 (ec63037_3387_1_249 q p i Px)

theorem ec63037_3387_1_256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec63037_3387_1_16 q p)) ec63037_3387_1_129 → @Eq Real (ec63037_3387_1_65 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec63037_3387_1_16 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_118 ec63037_3387_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_224 q p i Px (ec63037_3387_1_65 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec63037_3387_1_16 q p)) ec63037_3387_1_118 ec63037_3387_1_129 (ec63037_3387_1_252 q p i Px)

theorem ec63037_3387_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (ec63037_3387_1_101 Px) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec63037_3387_1_80 ec63037_3387_1_56) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_219 q p i Px ec63037_3387_1_56 (ec63037_3387_1_101 Px) (ec63037_3387_1_194 q p Px) (ec63037_3387_1_253 q p i Px)

theorem ec63037_3387_1_259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec63037_3387_1_101 Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec63037_3387_1_80 ec63037_3387_1_56) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_220 q p i Px ec63037_3387_1_56 (ec63037_3387_1_101 Px) (ec63037_3387_1_194 q p Px) (ec63037_3387_1_253 q p i Px)

theorem ec63037_3387_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (ec63037_3387_1_53 i) ec63037_3387_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec63037_3387_1_101 Px) (ec63037_3387_1_53 i)) (Nat.add ec63037_3387_1_116 ec63037_3387_1_138) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec63037_3387_1_217 q p i Px) (ec63037_3387_1_101 Px) (ec63037_3387_1_53 i) ec63037_3387_1_116 ec63037_3387_1_138 (ec63037_3387_1_257 q p i Px)

theorem ec63037_3387_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (ec63037_3387_1_64 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec63037_3387_1_80 ec63037_3387_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_219 q p i Px ec63037_3387_1_54 (ec63037_3387_1_64 q p) (ec63037_3387_1_192 q p Px) (ec63037_3387_1_258 q p i Px)

theorem ec63037_3387_1_263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec63037_3387_1_64 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec63037_3387_1_80 ec63037_3387_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_220 q p i Px ec63037_3387_1_54 (ec63037_3387_1_64 q p) (ec63037_3387_1_192 q p Px) (ec63037_3387_1_258 q p i Px)

theorem ec63037_3387_1_265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec63037_3387_1_101 Px)) ec63037_3387_1_115 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec63037_3387_1_64 q p) (ec63037_3387_1_101 Px))) (Nat.add ec63037_3387_1_114 ec63037_3387_1_115) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_223 q p i Px (ec63037_3387_1_64 q p) (ec63037_3387_1_101 Px) ec63037_3387_1_114 ec63037_3387_1_115 (ec63037_3387_1_263 q p i Px)

theorem ec63037_3387_1_267 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec63037_3387_1_144 q p Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec63037_3387_1_80 ec63037_3387_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_220 q p i Px ec63037_3387_1_52 (ec63037_3387_1_144 q p Px) ec63037_3387_1_163 (ec63037_3387_1_261 q p i Px)

theorem ec63037_3387_1_268 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (ec63037_3387_1_144 q p Px) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec63037_3387_1_80 ec63037_3387_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_219 q p i Px ec63037_3387_1_52 (ec63037_3387_1_144 q p Px) ec63037_3387_1_163 (ec63037_3387_1_261 q p i Px)

theorem ec63037_3387_1_270 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec63037_3387_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec63037_3387_1_80 ec63037_3387_1_48) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_220 q p i Px ec63037_3387_1_48 ec63037_3387_1_11 ec63037_3387_1_154 (ec63037_3387_1_266 q p i Px)

theorem ec63037_3387_1_272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) ec63037_3387_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec63037_3387_1_80 ec63037_3387_1_48) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_219 q p i Px ec63037_3387_1_48 ec63037_3387_1_11 ec63037_3387_1_154 (ec63037_3387_1_266 q p i Px)

theorem ec63037_3387_1_273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (ec63037_3387_1_65 q p) ec63037_3387_1_119 → @LE.le Real Real.instLE (ec63037_3387_1_144 q p Px) (ec63037_3387_1_65 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_112 ec63037_3387_1_119) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_227 q p i Px (ec63037_3387_1_144 q p Px) (ec63037_3387_1_65 q p) ec63037_3387_1_112 ec63037_3387_1_119 (ec63037_3387_1_267 q p i Px)

theorem ec63037_3387_1_275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec63037_3387_1_11) (Nat.mul (nat_lit 256) ec63037_3387_1_106) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_226 q p i Px ec63037_3387_1_11 ec63037_3387_1_106 (nat_lit 256) (ec63037_3387_1_272 q p i Px)

theorem ec63037_3387_1_276 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec63037_3387_1_11)) (Nat.mul (nat_lit 4) ec63037_3387_1_105) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_221 q p i Px ec63037_3387_1_11 ec63037_3387_1_105 (nat_lit 4) (ec63037_3387_1_270 q p i Px)

theorem ec63037_3387_1_278 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) ec63037_3387_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec63037_3387_1_80 ec63037_3387_1_42) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_219 q p i Px ec63037_3387_1_42 ec63037_3387_1_12 ec63037_3387_1_147 (ec63037_3387_1_271 q p i Px)

theorem ec63037_3387_1_279 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec63037_3387_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec63037_3387_1_80 ec63037_3387_1_42) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_220 q p i Px ec63037_3387_1_42 ec63037_3387_1_12 ec63037_3387_1_147 (ec63037_3387_1_271 q p i Px)

theorem ec63037_3387_1_281 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) ec63037_3387_1_12 ec63037_3387_1_104 → @Eq Real ec63037_3387_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec63037_3387_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_111 ec63037_3387_1_104) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_230 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec63037_3387_1_11) ec63037_3387_1_12 ec63037_3387_1_111 ec63037_3387_1_104 (ec63037_3387_1_276 q p i Px)

theorem ec63037_3387_1_283 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec63037_3387_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec63037_3387_1_80 ec63037_3387_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_220 q p i Px ec63037_3387_1_37 ec63037_3387_1_14 ec63037_3387_1_133 (ec63037_3387_1_277 q p i Px)

theorem ec63037_3387_1_284 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) ec63037_3387_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec63037_3387_1_80 ec63037_3387_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_219 q p i Px ec63037_3387_1_37 ec63037_3387_1_14 ec63037_3387_1_133 (ec63037_3387_1_277 q p i Px)

theorem ec63037_3387_1_286 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec63037_3387_1_14)) (Nat.mul (nat_lit 4) ec63037_3387_1_99) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_221 q p i Px ec63037_3387_1_14 ec63037_3387_1_99 (nat_lit 4) (ec63037_3387_1_283 q p i Px)

theorem ec63037_3387_1_288 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec63037_3387_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec63037_3387_1_80 ec63037_3387_1_32) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_220 q p i Px ec63037_3387_1_32 ec63037_3387_1_10 ec63037_3387_1_108 (ec63037_3387_1_282 q p i Px)

theorem ec63037_3387_1_289 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) ec63037_3387_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec63037_3387_1_80 ec63037_3387_1_32) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_219 q p i Px ec63037_3387_1_32 ec63037_3387_1_10 ec63037_3387_1_108 (ec63037_3387_1_282 q p i Px)

theorem ec63037_3387_1_290 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec63037_3387_1_101 Px) (ec63037_3387_1_53 i)) (Nat.add ec63037_3387_1_116 ec63037_3387_1_138) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_260 q p i Px (ec63037_3387_1_219 q p i Px ec63037_3387_1_76 (ec63037_3387_1_53 i) (ec63037_3387_1_210 q p i Px) (ec63037_3387_1_237 q p i Px))

theorem ec63037_3387_1_291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec63037_3387_1_71 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec63037_3387_1_66 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_132 ec63037_3387_1_127) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_230 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec63037_3387_1_66 q p)) (ec63037_3387_1_71 q p) ec63037_3387_1_132 ec63037_3387_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec63037_3387_1_217 q p i Px) (ec63037_3387_1_66 q p) ec63037_3387_1_132 (ec63037_3387_1_219 q p i Px ec63037_3387_1_73 (ec63037_3387_1_66 q p) (ec63037_3387_1_207 q p Px) (ec63037_3387_1_239 q p i Px))) (ec63037_3387_1_219 q p i Px ec63037_3387_1_72 (ec63037_3387_1_71 q p) (ec63037_3387_1_204 q p Px) (ec63037_3387_1_240 q p i Px))

theorem ec63037_3387_1_292 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_132 ec63037_3387_1_127) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_291 q p i Px (ec63037_3387_1_63 q p).1

theorem ec63037_3387_1_293 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec63037_3387_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec63037_3387_1_80 ec63037_3387_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_220 q p i Px ec63037_3387_1_15 ec63037_3387_1_62 ec63037_3387_1_70 (ec63037_3387_1_287 q p i Px)

theorem ec63037_3387_1_294 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) ec63037_3387_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec63037_3387_1_80 ec63037_3387_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_219 q p i Px ec63037_3387_1_15 ec63037_3387_1_62 ec63037_3387_1_70 (ec63037_3387_1_287 q p i Px)

theorem ec63037_3387_1_296 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec63037_3387_1_12) ec63037_3387_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec63037_3387_1_29 ec63037_3387_1_12)) (Nat.add ec63037_3387_1_103 ec63037_3387_1_102) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_223 q p i Px ec63037_3387_1_29 ec63037_3387_1_12 ec63037_3387_1_103 ec63037_3387_1_102 (ec63037_3387_1_286 q p i Px)

theorem ec63037_3387_1_297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) ec63037_3387_1_82 ec63037_3387_1_143 → @Eq Real ec63037_3387_1_82 ec63037_3387_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_94 ec63037_3387_1_143) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_230 q p i Px ec63037_3387_1_10 ec63037_3387_1_82 ec63037_3387_1_94 ec63037_3387_1_143 (ec63037_3387_1_288 q p i Px)

theorem ec63037_3387_1_299 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec63037_3387_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec63037_3387_1_80 ec63037_3387_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_220 q p i Px ec63037_3387_1_3 ec63037_3387_1_35 ec63037_3387_1_41 (ec63037_3387_1_295 q p i Px)

theorem ec63037_3387_1_300 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) ec63037_3387_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec63037_3387_1_80 ec63037_3387_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_219 q p i Px ec63037_3387_1_3 ec63037_3387_1_35 ec63037_3387_1_41 (ec63037_3387_1_295 q p i Px)

theorem ec63037_3387_1_301 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec63037_3387_1_62)) (Nat.mul (nat_lit 594) ec63037_3387_1_92) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_221 q p i Px ec63037_3387_1_62 ec63037_3387_1_92 (nat_lit 594) (ec63037_3387_1_293 q p i Px)

theorem ec63037_3387_1_302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 15)) ec63037_3387_1_174) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_174 Bool.false (nat_lit 15) (ec63037_3387_1_292 q p i Px)

theorem ec63037_3387_1_303 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) ec63037_3387_1_14 ec63037_3387_1_100 → @Eq Real ec63037_3387_1_14 ec63037_3387_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_92 ec63037_3387_1_100) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_230 q p i Px ec63037_3387_1_62 ec63037_3387_1_14 ec63037_3387_1_92 ec63037_3387_1_100 (ec63037_3387_1_293 q p i Px)

theorem ec63037_3387_1_304 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec63037_3387_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec63037_3387_1_16 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_131 ec63037_3387_1_126) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_224 q p i Px (ec63037_3387_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec63037_3387_1_16 q p)) ec63037_3387_1_131 ec63037_3387_1_126 (ec63037_3387_1_220 q p i Px ec63037_3387_1_73 (ec63037_3387_1_66 q p) (ec63037_3387_1_207 q p Px) (ec63037_3387_1_239 q p i Px)) (ec63037_3387_1_251 q p i Px)

theorem ec63037_3387_1_305 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_131 ec63037_3387_1_126) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_304 q p i Px (ec63037_3387_1_50 q p).2.1

theorem ec63037_3387_1_307 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec63037_3387_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec63037_3387_1_80 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_220 q p i Px (nat_lit 1) ec63037_3387_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14779792)) (ec63037_3387_1_298 q p i Px)

theorem ec63037_3387_1_308 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (ec63037_3387_1_28 i) ec63037_3387_1_140 → @LE.le Real Real.instLE ec63037_3387_1_35 (ec63037_3387_1_28 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_87 ec63037_3387_1_140) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_227 q p i Px ec63037_3387_1_35 (ec63037_3387_1_28 i) ec63037_3387_1_87 ec63037_3387_1_140 (ec63037_3387_1_299 q p i Px)

theorem ec63037_3387_1_309 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec63037_3387_1_11) ec63037_3387_1_110 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec63037_3387_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec63037_3387_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_96 ec63037_3387_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_227 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec63037_3387_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec63037_3387_1_11) ec63037_3387_1_96 ec63037_3387_1_110 (ec63037_3387_1_301 q p i Px)

theorem ec63037_3387_1_310 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 15)) ec63037_3387_1_173) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_173 Bool.false (nat_lit 15) (ec63037_3387_1_305 q p i Px)

theorem ec63037_3387_1_311 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec63037_3387_1_82 ec63037_3387_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_94 ec63037_3387_1_143) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_297 q p i Px (ec63037_3387_1_219 q p i Px ec63037_3387_1_78 ec63037_3387_1_82 (ec63037_3387_1_213 q p i Px) (ec63037_3387_1_218 q p i Px))

theorem ec63037_3387_1_312 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec63037_3387_1_35 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add (nat_lit 0) ec63037_3387_1_86) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_230 q p i Px OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec63037_3387_1_35 (nat_lit 0) ec63037_3387_1_86 (ec63037_3387_1_229 q p i Px) (ec63037_3387_1_300 q p i Px)

theorem ec63037_3387_1_313 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add (nat_lit 0) ec63037_3387_1_86) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_312 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

theorem ec63037_3387_1_315 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) ec63037_3387_1_62 ec63037_3387_1_90 → @Eq Real ec63037_3387_1_62 ec63037_3387_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_85 ec63037_3387_1_90) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_230 q p i Px ec63037_3387_1_27 ec63037_3387_1_62 ec63037_3387_1_85 ec63037_3387_1_90 (ec63037_3387_1_307 q p i Px)

theorem ec63037_3387_1_316 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) ec63037_3387_1_183 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_176 ec63037_3387_1_183) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_228 q p i Px ec63037_3387_1_176 ec63037_3387_1_183 Bool.false Bool.false (ec63037_3387_1_310 q p i Px)

theorem ec63037_3387_1_317 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec63037_3387_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add (nat_lit 0) ec63037_3387_1_84) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_222 q p i Px OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec63037_3387_1_27 (nat_lit 0) ec63037_3387_1_84 (ec63037_3387_1_229 q p i Px) (ec63037_3387_1_306 q p i Px)

theorem ec63037_3387_1_318 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add (nat_lit 0) ec63037_3387_1_84) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_317 q p i Px OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec63037_3387_1_319 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 15)) ec63037_3387_1_91) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_91 Bool.false (nat_lit 15) (ec63037_3387_1_313 q p i Px)

theorem ec63037_3387_1_321 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 1272449)) ec63037_3387_1_88) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_88 Bool.true (nat_lit 1272449) (ec63037_3387_1_318 q p i Px)

theorem ec63037_3387_1_322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) ec63037_3387_1_151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_97 ec63037_3387_1_151) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_228 q p i Px ec63037_3387_1_97 ec63037_3387_1_151 Bool.false Bool.false (ec63037_3387_1_319 q p i Px)

theorem ec63037_3387_1_324 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec63037_3387_1_65 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec63037_3387_1_16 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_118 ec63037_3387_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_256 q p i Px (ec63037_3387_1_250 q p i Px)

theorem ec63037_3387_1_325 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_118 ec63037_3387_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_324 q p i Px (ec63037_3387_1_22 q p ec63037_3387_1_20 (@Eq.refl Bool Bool.true)).2.2.1

theorem ec63037_3387_1_326 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec63037_3387_1_35 (ec63037_3387_1_28 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_87 ec63037_3387_1_140) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_308 q p i Px (ec63037_3387_1_219 q p i Px ec63037_3387_1_77 (ec63037_3387_1_28 i) (ec63037_3387_1_211 q p i Px) (ec63037_3387_1_236 q p i Px))

theorem ec63037_3387_1_327 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 15)) ec63037_3387_1_170) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_170 Bool.false (nat_lit 15) (ec63037_3387_1_325 q p i Px)

theorem ec63037_3387_1_328 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_87 ec63037_3387_1_140) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_326 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec63037_3387_1_27 (ec63037_3387_1_13 i) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules i).2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec63037_3387_1_34 (ec63037_3387_1_13 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec63037_3387_1_34 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec63037_3387_1_34 ec63037_3387_1_27 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec63037_3387_1_23))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec63037_3387_1_23 i hi).1)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

theorem ec63037_3387_1_329 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 15)) ec63037_3387_1_161) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_161 Bool.false (nat_lit 15) (ec63037_3387_1_328 q p i hi Px)

theorem ec63037_3387_1_330 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) ec63037_3387_1_177 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_171 ec63037_3387_1_177) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_228 q p i Px ec63037_3387_1_171 ec63037_3387_1_177 Bool.false Bool.false (ec63037_3387_1_327 q p i Px)

theorem ec63037_3387_1_331 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec63037_3387_1_64 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000) (ec63037_3387_1_16 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_130 ec63037_3387_1_113) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_255 q p i Px (ec63037_3387_1_262 q p i Px)

theorem ec63037_3387_1_332 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_130 ec63037_3387_1_113) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_331 q p i Px (ec63037_3387_1_49 q p).2.1

theorem ec63037_3387_1_333 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec63037_3387_1_148 i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec63037_3387_1_101 Px) (ec63037_3387_1_53 i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_135 ec63037_3387_1_172) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_224 q p i Px (ec63037_3387_1_148 i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec63037_3387_1_101 Px) (ec63037_3387_1_53 i)) ec63037_3387_1_135 ec63037_3387_1_172 (ec63037_3387_1_220 q p i Px ec63037_3387_1_75 (ec63037_3387_1_148 i Px) (ec63037_3387_1_208 q p Px) (ec63037_3387_1_238 q p i Px)) (ec63037_3387_1_290 q p i Px)

theorem ec63037_3387_1_334 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 15)) ec63037_3387_1_166) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_166 Bool.false (nat_lit 15) (ec63037_3387_1_332 q p i Px)

theorem ec63037_3387_1_335 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) ec63037_3387_1_200 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_165 ec63037_3387_1_200) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_228 q p i Px ec63037_3387_1_165 ec63037_3387_1_200 Bool.false Bool.true (ec63037_3387_1_329 q p i hi Px)

theorem ec63037_3387_1_336 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec63037_3387_1_144 q p Px) (ec63037_3387_1_65 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_112 ec63037_3387_1_119) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_273 q p i Px (ec63037_3387_1_254 q p i Px)

theorem ec63037_3387_1_337 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec63037_3387_1_64 q p) (ec63037_3387_1_101 Px))) (Nat.add ec63037_3387_1_114 ec63037_3387_1_115) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_265 q p i Px (ec63037_3387_1_259 q p i Px)

theorem ec63037_3387_1_338 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) ec63037_3387_1_197 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_169 ec63037_3387_1_197) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_228 q p i Px ec63037_3387_1_169 ec63037_3387_1_197 Bool.false Bool.false (ec63037_3387_1_334 q p i Px)

theorem ec63037_3387_1_339 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (ec63037_3387_1_144 q p Px) ec63037_3387_1_109 → @Eq Real (ec63037_3387_1_144 q p Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec63037_3387_1_64 q p) (ec63037_3387_1_101 Px)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_162 ec63037_3387_1_109) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_230 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec63037_3387_1_64 q p) (ec63037_3387_1_101 Px)) (ec63037_3387_1_144 q p Px) ec63037_3387_1_162 ec63037_3387_1_109 (ec63037_3387_1_337 q p i Px)

theorem ec63037_3387_1_340 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_176 ec63037_3387_1_183) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_316 q p i Px (ec63037_3387_1_248 q p i Px)

theorem ec63037_3387_1_341 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec63037_3387_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec63037_3387_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_111 ec63037_3387_1_104) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_281 q p i Px (ec63037_3387_1_278 q p i Px)

theorem ec63037_3387_1_342 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_111 ec63037_3387_1_104) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_341 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))

theorem ec63037_3387_1_343 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 95807)) ec63037_3387_1_158) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_158 Bool.false (nat_lit 95807) (ec63037_3387_1_342 q p i Px)

theorem ec63037_3387_1_344 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec63037_3387_1_29 ec63037_3387_1_12)) (Nat.add ec63037_3387_1_103 ec63037_3387_1_102) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_296 q p i Px (ec63037_3387_1_279 q p i Px)

theorem ec63037_3387_1_345 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) ec63037_3387_1_157 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_159 ec63037_3387_1_157) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_228 q p i Px ec63037_3387_1_159 ec63037_3387_1_157 Bool.false Bool.false (ec63037_3387_1_343 q p i Px)

theorem ec63037_3387_1_346 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec63037_3387_1_217 q p i Px) ec63037_3387_1_10 ec63037_3387_1_95 → @Eq Real ec63037_3387_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec63037_3387_1_29 ec63037_3387_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_155 ec63037_3387_1_95) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_230 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec63037_3387_1_29 ec63037_3387_1_12) ec63037_3387_1_10 ec63037_3387_1_155 ec63037_3387_1_95 (ec63037_3387_1_344 q p i Px)

theorem ec63037_3387_1_347 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec63037_3387_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec63037_3387_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_96 ec63037_3387_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_309 q p i Px (ec63037_3387_1_275 q p i Px)

theorem ec63037_3387_1_348 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_96 ec63037_3387_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_347 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

theorem ec63037_3387_1_349 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec63037_3387_1_14 ec63037_3387_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_92 ec63037_3387_1_100) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_303 q p i Px (ec63037_3387_1_284 q p i Px)

theorem ec63037_3387_1_350 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_92 ec63037_3387_1_100) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_349 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec63037_3387_1_351 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 1496)) ec63037_3387_1_156) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_156 Bool.false (nat_lit 1496) (ec63037_3387_1_348 q p i Px)

theorem ec63037_3387_1_352 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 383231)) ec63037_3387_1_152) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_152 Bool.false (nat_lit 383231) (ec63037_3387_1_350 q p i Px)

theorem ec63037_3387_1_353 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) ec63037_3387_1_193 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_153 ec63037_3387_1_193) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_228 q p i Px ec63037_3387_1_153 ec63037_3387_1_193 Bool.false Bool.false (ec63037_3387_1_352 q p i Px)

theorem ec63037_3387_1_354 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec63037_3387_1_62 ec63037_3387_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_85 ec63037_3387_1_90) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_315 q p i Px (ec63037_3387_1_294 q p i Px)

theorem ec63037_3387_1_355 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_85 ec63037_3387_1_90) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_354 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec63037_3387_1_62 ec63037_3387_1_27 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

theorem ec63037_3387_1_356 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 1272449)) ec63037_3387_1_150) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_150 Bool.false (nat_lit 1272449) (ec63037_3387_1_355 q p i Px)

theorem ec63037_3387_1_357 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec63037_3387_1_144 q p Px) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec63037_3387_1_64 q p) (ec63037_3387_1_101 Px)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_162 ec63037_3387_1_109) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_339 q p i Px (ec63037_3387_1_268 q p i Px)

theorem ec63037_3387_1_358 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_171 ec63037_3387_1_177) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_330 q p i Px (ec63037_3387_1_302 q p i Px)

theorem ec63037_3387_1_359 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) ec63037_3387_1_205 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_195 ec63037_3387_1_205) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_228 q p i Px ec63037_3387_1_195 ec63037_3387_1_205 Bool.false Bool.false (ec63037_3387_1_358 q p i Px)

theorem ec63037_3387_1_360 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec63037_3387_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec63037_3387_1_29 ec63037_3387_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_155 ec63037_3387_1_95) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_346 q p i Px (ec63037_3387_1_289 q p i Px)

theorem ec63037_3387_1_361 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_155 ec63037_3387_1_95) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_360 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

theorem ec63037_3387_1_362 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 95807)) ec63037_3387_1_184) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_184 Bool.false (nat_lit 95807) (ec63037_3387_1_361 q p i Px)

theorem ec63037_3387_1_363 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_169 ec63037_3387_1_197) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_338 q p i Px (ec63037_3387_1_340 q p i Px)

theorem ec63037_3387_1_364 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_97 ec63037_3387_1_151) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_322 q p i Px (ec63037_3387_1_356 q p i Px)

theorem ec63037_3387_1_365 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_159 ec63037_3387_1_157) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_345 q p i Px (ec63037_3387_1_351 q p i Px)

theorem ec63037_3387_1_368 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_195 ec63037_3387_1_205) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_359 q p i Px (ec63037_3387_1_363 q p i Px)

theorem ec63037_3387_1_369 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_153 ec63037_3387_1_193) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_353 q p i Px (ec63037_3387_1_365 q p i Px)

theorem ec63037_3387_1_374 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec63037_3387_1_1 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec63037_3387_1_235 q p

theorem ec63037_3387_1_376 :
    ∀ (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (ec63037_3387_1_117 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_47 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec63037_3387_1_117 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec63037_3387_1_47 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_117 Px) → @LE.le Real Real.instLE (ec63037_3387_1_117 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_47 i) → @LE.le Real Real.instLE (ec63037_3387_1_47 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_117 Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_47 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_117 Px) (ec63037_3387_1_47 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_117 Px)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_47 i)))))))) :=
  fun (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_145 i Px

theorem ec63037_3387_1_377 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_58 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_98 Px) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_58 q p) → @LT.lt Real Real.instLT (ec63037_3387_1_98 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec63037_3387_1_58 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_98 Px) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec63037_3387_1_58 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec63037_3387_1_98 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_58 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_98 Px) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_58 q p) → @LE.le Real Real.instLE (ec63037_3387_1_98 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec63037_3387_1_58 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_98 Px) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec63037_3387_1_58 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec63037_3387_1_98 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_58 q p) → @LE.le Real Real.instLE (ec63037_3387_1_58 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec63037_3387_1_98 Px) → @LE.le Real Real.instLE (ec63037_3387_1_98 Px) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_58 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_98 Px)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_58 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec63037_3387_1_98 Px)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_136 q p Px

theorem ec63037_3387_1_378 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px

theorem ec63037_3387_1_379 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_228 q p i Px

theorem ec63037_3387_1_382 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec63037_3387_1_149 i Px) (ec63037_3387_1_68 q p)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec63037_3387_1_58 q p) (ec63037_3387_1_98 Px)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec63037_3387_1_149 i Px) (ec63037_3387_1_68 q p))) ↦ (ec63037_3387_1_377 q p Px).1 ((ec63037_3387_1_49 q p).1 (ec63037_3387_1_374 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec63037_3387_1_98 Px) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec63037_3387_1_98 Px) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec63037_3387_1_372 i Px) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec63037_3387_1_98 Px) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec63037_3387_1_47 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec63037_3387_1_372 i Px) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec63037_3387_1_376 i Px).1 ((ec63037_3387_1_46 i).2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules i).1)) (ec63037_3387_1_381 q p i Px h)))

end Window
end Propagate
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Engine
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The propagation induction

An interface `Propagator` capturing the three variants of the propagation
induction: tags, knowledge of lower coefficients, convex depth.

In our implementation the full pulse circuit computes a pair (leading, full).
For Peel we do not track the lower coefficients separately; rather we
propagate knowledge bounds directly on the residual “full minus leading term”.

The inductive invariant will be a predicate `Good i x U` for

* a degree `i`;
* a signal `x`, i.e., a scalar label function (e.g. into a ring of pairs);
* a region `U` of the momentum plane.

It asserts success in attaining the target throughout `U`. We aim to
establish it for every lane of every node on the corresponding band.
For knowledge and probe depth, the invariant requires an appropriate
derivation attaining the target *simultaneously* everywhere on `U`,
not merely separate derivations for each momentum.

For Tags, the invariant asks for passing on momenta of the compactification
that are approximated rigidly by `U`, roughly including "points at infinity
of `U`". In the interface itself we only use actual plane geometry.

Fix pulse parameters, a window (of momentum per degree), the view,
and the signal ring. To carry out propagation it suffices to provide
the data below. This is proved in `Propagator.propagate`.
-/

section
noncomputable section

/-!
## Shared propagation induction

The pulse geometry ensures that the operations supplied by a
`Propagator` suffice to attain the targets at the bands of
*all* derived nodes of degree up to `k`, assuming attainment
at the input.

Proved once here for the three variants of (t:prop).
-/

/-!
## Target-depth indicators

A convenient way to request a depth bound `f` on `U` is by the target
`U.indicator f`: outside `U` this only asks for depth zero.

Both Peel and Probe use depth rules formulated to allow targets of
such crude form. We collect a few estimates used for both.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open Set OAI.NumberTheory.Transcendence.Tensor
variable {U W : Set Plane} {f : Plane → ℝ} {P : Plane}

lemma indicator_union_le (P : Plane) :
    (U ∪ W).indicator f P ≤ max (U.indicator f P) (W.indicator f P) := by
  by_cases hp : P ∈ U ∪ W
  · rw [indicator_of_mem hp]
    rcases hp with hp | hp
    · rw [indicator_of_mem hp]
      exact le_max_left ..
    · rw [indicator_of_mem hp]
      exact le_max_right ..
  · rw [indicator_of_notMem hp,
      indicator_of_notMem (show P ∉ U from fun h => hp (.inl h))]
    exact le_max_left ..

variable {q : ℕ} {p : Params q}

lemma indicator_wall {K : Cell} (hf : ∀ P ∈ U, f P ≤ p.B ^ 4) (P : Plane) :
    (U ∩ (thin p K)ᶜ).indicator f P ≤ K.support P :=
  indicator_apply_le' (fun hp => (hf _ hp.1).trans (le_of_not_ge hp.2))
    (fun _ => K.support_nonneg_apply _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Potential
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Convex potential and probe windows

`potential i` is the target of probe-depth propagation at degree `i`,
as in (t:depth). The target is only on the band (the band of a window
chosen for depth propagation here) where the normalized horizontal
momentum is in a trimmed subinterval of [1,q].

This file sets up the target and proves the numerical properties used
to propagate depth through multiplication, permutations, etc.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} (p : Params q)

@[reducible] noncomputable def ec62705_1028_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_7 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 852) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 596) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_19 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec62705_1028_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 852) ec62705_1028_1_8

@[reducible] noncomputable def ec62705_1028_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec62705_1028_1_1

@[reducible] noncomputable def ec62705_1028_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec62705_1028_1_10

@[reducible] noncomputable def ec62705_1028_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec62705_1028_1_2

@[reducible] noncomputable def ec62705_1028_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec62705_1028_1_6

@[reducible] noncomputable def ec62705_1028_1_32 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) ec62705_1028_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec62705_1028_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) ec62705_1028_1_10

@[reducible] noncomputable def ec62705_1028_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec62705_1028_1_15

@[reducible] noncomputable def ec62705_1028_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 596) ec62705_1028_1_12

@[reducible] noncomputable def ec62705_1028_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec62705_1028_1_11

@[reducible] noncomputable def ec62705_1028_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec62705_1028_1_18

@[reducible] noncomputable def ec62705_1028_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) ec62705_1028_1_17

@[reducible] noncomputable def ec62705_1028_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 100) ec62705_1028_1_5

@[reducible] noncomputable def ec62705_1028_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec62705_1028_1_16

@[reducible] noncomputable def ec62705_1028_1_41 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec62705_1028_1_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec62705_1028_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec62705_1028_1_1

@[reducible] noncomputable def ec62705_1028_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) ec62705_1028_1_4

@[reducible] noncomputable def ec62705_1028_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec62705_1028_1_9

@[reducible] noncomputable def ec62705_1028_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec62705_1028_1_13

@[reducible] noncomputable def ec62705_1028_1_45 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1028_1_19 q p)

@[reducible] noncomputable def ec62705_1028_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_34

@[reducible] noncomputable def ec62705_1028_1_47 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_34

@[reducible] noncomputable def ec62705_1028_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_44

@[reducible] noncomputable def ec62705_1028_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_44

@[reducible] noncomputable def ec62705_1028_1_51 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_33

@[reducible] noncomputable def ec62705_1028_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_33

@[reducible] noncomputable def ec62705_1028_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec62705_1028_1_43

@[reducible] noncomputable def ec62705_1028_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec62705_1028_1_28

@[reducible] noncomputable def ec62705_1028_1_59 :
    Nat :=
  ec62705_1028_1_51 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_60 :
    Nat :=
  ec62705_1028_1_48 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_61 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) ec62705_1028_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) ec62705_1028_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) ec62705_1028_1_42

@[reducible] noncomputable def ec62705_1028_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) ec62705_1028_1_42

@[reducible] noncomputable def ec62705_1028_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 100) ec62705_1028_1_38

@[reducible] noncomputable def ec62705_1028_1_64 :
    Nat :=
  ec62705_1028_1_52 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_65 :
    Nat :=
  ec62705_1028_1_47 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec62705_1028_1_36

@[reducible] noncomputable def ec62705_1028_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec62705_1028_1_29

@[reducible] noncomputable def ec62705_1028_1_68 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec62705_1028_1_36 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec62705_1028_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec62705_1028_1_36

@[reducible] noncomputable def ec62705_1028_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) ec62705_1028_1_37

@[reducible] noncomputable def ec62705_1028_1_70 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) ec62705_1028_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec62705_1028_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) ec62705_1028_1_29

@[reducible] noncomputable def ec62705_1028_1_71 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec62705_1028_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec62705_1028_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec62705_1028_1_28

@[reducible] noncomputable def ec62705_1028_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec62705_1028_1_39

@[reducible] noncomputable def ec62705_1028_1_73 :
    Nat :=
  ec62705_1028_1_46 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 852) ec62705_1028_1_26

@[reducible] noncomputable def ec62705_1028_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec62705_1028_1_35

@[reducible] noncomputable def ec62705_1028_1_76 :
    Nat :=
  ec62705_1028_1_49 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_77 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec62705_1028_1_45 q p)

@[reducible] noncomputable def ec62705_1028_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec62705_1028_1_30

@[reducible] noncomputable def ec62705_1028_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec62705_1028_1_31

@[reducible] noncomputable def ec62705_1028_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_66

@[reducible] noncomputable def ec62705_1028_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_66

@[reducible] noncomputable def ec62705_1028_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_78

@[reducible] noncomputable def ec62705_1028_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_72

@[reducible] noncomputable def ec62705_1028_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_58

@[reducible] noncomputable def ec62705_1028_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_63

@[reducible] noncomputable def ec62705_1028_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_72

@[reducible] noncomputable def ec62705_1028_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_79

@[reducible] noncomputable def ec62705_1028_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_57

@[reducible] noncomputable def ec62705_1028_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_63

@[reducible] noncomputable def ec62705_1028_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_74

@[reducible] noncomputable def ec62705_1028_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_67

@[reducible] noncomputable def ec62705_1028_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_67

@[reducible] noncomputable def ec62705_1028_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_74

@[reducible] noncomputable def ec62705_1028_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_69

@[reducible] noncomputable def ec62705_1028_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_78

@[reducible] noncomputable def ec62705_1028_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_62

@[reducible] noncomputable def ec62705_1028_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_58

@[reducible] noncomputable def ec62705_1028_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_62

@[reducible] noncomputable def ec62705_1028_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_57

@[reducible] noncomputable def ec62705_1028_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_79

@[reducible] noncomputable def ec62705_1028_1_106 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_69

theorem ec62705_1028_1_108 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec62705_1028_1_58) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec62705_1028_1_58 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1956) ec62705_1028_1_58

theorem ec62705_1028_1_109 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec62705_1028_1_66) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 52) ec62705_1028_1_66

@[reducible] noncomputable def ec62705_1028_1_110 :
    Nat :=
  ec62705_1028_1_90 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec62705_1028_1_75

theorem ec62705_1028_1_112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) ec62705_1028_1_62) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 212) ec62705_1028_1_62

@[reducible] noncomputable def ec62705_1028_1_114 :
    Nat :=
  ec62705_1028_1_97 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_115 :
    Nat :=
  ec62705_1028_1_102 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_116 :
    Nat :=
  ec62705_1028_1_89 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_117 :
    Nat :=
  ec62705_1028_1_52 ec62705_1028_1_15

theorem ec62705_1028_1_118 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec62705_1028_1_58) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1956) ec62705_1028_1_58

@[reducible] noncomputable def ec62705_1028_1_119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec62705_1028_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec62705_1028_1_58

@[reducible] noncomputable def ec62705_1028_1_120 :
    Nat :=
  ec62705_1028_1_100 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_121 :
    Nat :=
  ec62705_1028_1_106 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) ec62705_1028_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62

theorem ec62705_1028_1_123 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) ec62705_1028_1_62) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 212) ec62705_1028_1_62 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 212) ec62705_1028_1_62

theorem ec62705_1028_1_124 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec62705_1028_1_66) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 52) ec62705_1028_1_66 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 52) ec62705_1028_1_66

@[reducible] noncomputable def ec62705_1028_1_125 :
    Nat :=
  ec62705_1028_1_105 (nat_lit 1)

theorem ec62705_1028_1_126 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec62705_1028_1_58), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 s ec62705_1028_1_58 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1956) ec62705_1028_1_58

@[reducible] noncomputable def ec62705_1028_1_127 :
    Nat :=
  ec62705_1028_1_81 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) ec62705_1028_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec62705_1028_1_67

theorem ec62705_1028_1_129 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec62705_1028_1_66) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 52) ec62705_1028_1_66

theorem ec62705_1028_1_130 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) ec62705_1028_1_62), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 s ec62705_1028_1_62 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 212) ec62705_1028_1_62

@[reducible] noncomputable def ec62705_1028_1_131 :
    Nat :=
  ec62705_1028_1_99 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_132 :
    Nat :=
  ec62705_1028_1_87 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_133 :
    Nat :=
  ec62705_1028_1_98 (nat_lit 1)

theorem ec62705_1028_1_134 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec62705_1028_1_66) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 52) ec62705_1028_1_66

theorem ec62705_1028_1_135 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) ec62705_1028_1_62) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 212) ec62705_1028_1_62

theorem ec62705_1028_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) ec62705_1028_1_67), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 s ec62705_1028_1_67 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1828) ec62705_1028_1_67

@[reducible] noncomputable def ec62705_1028_1_137 :
    Nat :=
  ec62705_1028_1_92 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_138 :
    Nat :=
  ec62705_1028_1_88 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_139 :
    Nat :=
  ec62705_1028_1_86 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_140 :
    Nat :=
  ec62705_1028_1_96 (nat_lit 1)

theorem ec62705_1028_1_141 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) ec62705_1028_1_67) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec62705_1028_1_67 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1828) ec62705_1028_1_67

@[reducible] noncomputable def ec62705_1028_1_142 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_1028_1_76

@[reducible] noncomputable def ec62705_1028_1_143 :
    Nat :=
  ec62705_1028_1_46 ec62705_1028_1_12

@[reducible] noncomputable def ec62705_1028_1_144 :
    Nat :=
  ec62705_1028_1_84 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_145 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_1028_1_64

@[reducible] noncomputable def ec62705_1028_1_146 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_1028_1_73

theorem ec62705_1028_1_147 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) ec62705_1028_1_67) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1828) ec62705_1028_1_67

@[reducible] noncomputable def ec62705_1028_1_148 :
    Nat :=
  ec62705_1028_1_91 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_149 :
    Nat :=
  ec62705_1028_1_94 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_150 :
    Nat :=
  ec62705_1028_1_85 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_151 :
    Nat :=
  Nat.mul (nat_lit 10000) ec62705_1028_1_60

theorem ec62705_1028_1_152 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec62705_1028_1_58) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec62705_1028_1_58 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec62705_1028_1_58 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1956) ec62705_1028_1_58 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec62705_1028_1_58 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1956) ec62705_1028_1_58

theorem ec62705_1028_1_153 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec62705_1028_1_58) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec62705_1028_1_58 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1956) ec62705_1028_1_58

@[reducible] noncomputable def ec62705_1028_1_154 :
    Nat :=
  ec62705_1028_1_49 ec62705_1028_1_13

theorem ec62705_1028_1_155 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) ec62705_1028_1_67) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec62705_1028_1_67 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1828) ec62705_1028_1_67

theorem ec62705_1028_1_156 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec62705_1028_1_66), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 s ec62705_1028_1_66 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 52) ec62705_1028_1_66

@[reducible] noncomputable def ec62705_1028_1_157 :
    Nat :=
  ec62705_1028_1_103 (nat_lit 1)

theorem ec62705_1028_1_158 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) ec62705_1028_1_62) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 212) ec62705_1028_1_62

@[reducible] noncomputable def ec62705_1028_1_159 :
    Nat :=
  ec62705_1028_1_101 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_160 :
    Nat :=
  ec62705_1028_1_83 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec62705_1028_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66

@[reducible] noncomputable def ec62705_1028_1_162 :
    Nat :=
  Nat.mul (nat_lit 85) ec62705_1028_1_65

@[reducible] noncomputable def ec62705_1028_1_163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_111

@[reducible] noncomputable def ec62705_1028_1_164 :
    Nat → Nat :=
  Nat.add ec62705_1028_1_160

@[reducible] noncomputable def ec62705_1028_1_165 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_111

@[reducible] noncomputable def ec62705_1028_1_166 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_1028_1_117

@[reducible] noncomputable def ec62705_1028_1_167 :
    Nat :=
  Nat.mul (nat_lit 21) ec62705_1028_1_125

@[reducible] noncomputable def ec62705_1028_1_168 :
    Nat :=
  ec62705_1028_1_86 ec62705_1028_1_1

@[reducible] noncomputable def ec62705_1028_1_169 :
    Nat :=
  ec62705_1028_1_99 ec62705_1028_1_2

@[reducible] noncomputable def ec62705_1028_1_170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec62705_1028_1_171 :
    Nat :=
  Nat.mul (nat_lit 5) ec62705_1028_1_120

@[reducible] noncomputable def ec62705_1028_1_172 :
    Nat :=
  ec62705_1028_1_81 ec62705_1028_1_18

@[reducible] noncomputable def ec62705_1028_1_173 :
    Nat :=
  ec62705_1028_1_89 ec62705_1028_1_6

@[reducible] noncomputable def ec62705_1028_1_174 :
    Nat :=
  ec62705_1028_1_88 ec62705_1028_1_16

@[reducible] noncomputable def ec62705_1028_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

@[reducible] noncomputable def ec62705_1028_1_176 :
    Nat :=
  ec62705_1028_1_97 ec62705_1028_1_8

@[reducible] noncomputable def ec62705_1028_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212))

@[reducible] noncomputable def ec62705_1028_1_178 :
    Nat :=
  Nat.mul (nat_lit 425) ec62705_1028_1_139

@[reducible] noncomputable def ec62705_1028_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828))

@[reducible] noncomputable def ec62705_1028_1_180 :
    Nat :=
  ec62705_1028_1_84 ec62705_1028_1_2

@[reducible] noncomputable def ec62705_1028_1_181 :
    Nat :=
  Nat.mul (nat_lit 21) ec62705_1028_1_137

@[reducible] noncomputable def ec62705_1028_1_182 :
    Nat :=
  ec62705_1028_1_106 ec62705_1028_1_17

@[reducible] noncomputable def ec62705_1028_1_183 :
    Nat :=
  ec62705_1028_1_94 ec62705_1028_1_10

@[reducible] noncomputable def ec62705_1028_1_184 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_1028_1_150

@[reducible] noncomputable def ec62705_1028_1_185 :
    Nat :=
  ec62705_1028_1_165 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_186 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_1028_1_149

@[reducible] noncomputable def ec62705_1028_1_187 :
    Nat :=
  ec62705_1028_1_90 ec62705_1028_1_9

@[reducible] noncomputable def ec62705_1028_1_188 :
    Nat :=
  Nat.mul (nat_lit 21) ec62705_1028_1_120

@[reducible] noncomputable def ec62705_1028_1_189 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 852) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 852) (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 852))

@[reducible] noncomputable def ec62705_1028_1_190 :
    Nat :=
  Nat.mul (nat_lit 21) ec62705_1028_1_115

@[reducible] noncomputable def ec62705_1028_1_191 :
    Nat :=
  Nat.mul (nat_lit 64) ec62705_1028_1_143

@[reducible] noncomputable def ec62705_1028_1_192 :
    Nat :=
  Nat.mul (nat_lit 425) ec62705_1028_1_149

@[reducible] noncomputable def ec62705_1028_1_193 :
    Nat :=
  Nat.mul (nat_lit 425) ec62705_1028_1_133

@[reducible] noncomputable def ec62705_1028_1_194 :
    Nat :=
  ec62705_1028_1_102 ec62705_1028_1_4

@[reducible] noncomputable def ec62705_1028_1_195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312))

@[reducible] noncomputable def ec62705_1028_1_196 :
    Nat :=
  ec62705_1028_1_163 (nat_lit 1)

@[reducible] noncomputable def ec62705_1028_1_197 :
    Nat :=
  ec62705_1028_1_98 ec62705_1028_1_17

@[reducible] noncomputable def ec62705_1028_1_198 :
    Nat :=
  ec62705_1028_1_100 ec62705_1028_1_4

@[reducible] noncomputable def ec62705_1028_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec62705_1028_1_200 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  ec62705_1028_1_7 ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956))

@[reducible] noncomputable def ec62705_1028_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec62705_1028_1_202 :
    Nat :=
  ec62705_1028_1_101 ec62705_1028_1_1

@[reducible] noncomputable def ec62705_1028_1_203 :
    Nat :=
  ec62705_1028_1_91 ec62705_1028_1_5

@[reducible] noncomputable def ec62705_1028_1_204 :
    Nat :=
  Nat.mul (nat_lit 5) ec62705_1028_1_160

@[reducible] noncomputable def ec62705_1028_1_205 :
    Nat :=
  ec62705_1028_1_103 ec62705_1028_1_9

@[reducible] noncomputable def ec62705_1028_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec62705_1028_1_207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468))

@[reducible] noncomputable def ec62705_1028_1_208 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 100) (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 100))

@[reducible] noncomputable def ec62705_1028_1_209 :
    Nat :=
  ec62705_1028_1_96 ec62705_1028_1_10

@[reducible] noncomputable def ec62705_1028_1_210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 596) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 596) (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 596))

@[reducible] noncomputable def ec62705_1028_1_211 :
    Nat :=
  ec62705_1028_1_105 ec62705_1028_1_6

@[reducible] noncomputable def ec62705_1028_1_212 :
    Nat :=
  Nat.mul (nat_lit 297) ec62705_1028_1_144

@[reducible] noncomputable def ec62705_1028_1_213 :
    Nat :=
  Nat.mul (nat_lit 5) ec62705_1028_1_132

@[reducible] noncomputable def ec62705_1028_1_214 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3784))

@[reducible] noncomputable def ec62705_1028_1_215 :
    Nat :=
  Nat.mul (nat_lit 425) ec62705_1028_1_140

@[reducible] noncomputable def ec62705_1028_1_216 :
    Nat :=
  ec62705_1028_1_83 ec62705_1028_1_18

@[reducible] noncomputable def ec62705_1028_1_217 :
    Nat :=
  Nat.mul (nat_lit 5) ec62705_1028_1_127

@[reducible] noncomputable def ec62705_1028_1_218 :
    Nat :=
  ec62705_1028_1_85 ec62705_1028_1_16

@[reducible] noncomputable def ec62705_1028_1_219 :
    Nat :=
  ec62705_1028_1_92 ec62705_1028_1_8

@[reducible] noncomputable def ec62705_1028_1_220 :
    Nat :=
  ec62705_1028_1_87 ec62705_1028_1_5

@[reducible] noncomputable def ec62705_1028_1_222 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20)) ec62705_1028_1_146

@[reducible] noncomputable def ec62705_1028_1_223 :
    Nat → Nat :=
  Nat.add ec62705_1028_1_209

@[reducible] noncomputable def ec62705_1028_1_224 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec62705_1028_1_142

@[reducible] noncomputable def ec62705_1028_1_225 :
    Nat :=
  ec62705_1028_1_84 ec62705_1028_1_30

@[reducible] noncomputable def ec62705_1028_1_226 :
    Nat :=
  Nat.mul (nat_lit 16) ec62705_1028_1_173

@[reducible] noncomputable def ec62705_1028_1_227 :
    Nat :=
  ec62705_1028_1_83 ec62705_1028_1_36

@[reducible] noncomputable def ec62705_1028_1_228 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_1028_1_183

@[reducible] noncomputable def ec62705_1028_1_229 :
    Nat :=
  Nat.mul (nat_lit 297) ec62705_1028_1_185

@[reducible] noncomputable def ec62705_1028_1_230 :
    Nat :=
  ec62705_1028_1_165 ec62705_1028_1_11

@[reducible] noncomputable def ec62705_1028_1_231 :
    Nat :=
  ec62705_1028_1_96 ec62705_1028_1_29

@[reducible] noncomputable def ec62705_1028_1_232 :
    Nat :=
  ec62705_1028_1_103 ec62705_1028_1_43

@[reducible] noncomputable def ec62705_1028_1_233 :
    Nat :=
  ec62705_1028_1_89 ec62705_1028_1_31

@[reducible] noncomputable def ec62705_1028_1_234 :
    Nat :=
  ec62705_1028_1_85 ec62705_1028_1_39

@[reducible] noncomputable def ec62705_1028_1_235 :
    Nat :=
  ec62705_1028_1_86 ec62705_1028_1_28

@[reducible] noncomputable def ec62705_1028_1_236 :
    Nat :=
  Nat.mul (nat_lit 425) ec62705_1028_1_168

@[reducible] noncomputable def ec62705_1028_1_237 :
    Nat :=
  ec62705_1028_1_163 ec62705_1028_1_11

@[reducible] noncomputable def ec62705_1028_1_238 :
    Nat :=
  ec62705_1028_1_91 ec62705_1028_1_38

@[reducible] noncomputable def ec62705_1028_1_239 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_1028_1_203

@[reducible] noncomputable def ec62705_1028_1_240 :
    Nat :=
  ec62705_1028_1_102 ec62705_1028_1_42

@[reducible] noncomputable def ec62705_1028_1_241 :
    Nat :=
  ec62705_1028_1_98 ec62705_1028_1_37

@[reducible] noncomputable def ec62705_1028_1_242 :
    Nat :=
  ec62705_1028_1_106 ec62705_1028_1_37

@[reducible] noncomputable def ec62705_1028_1_243 :
    Nat :=
  ec62705_1028_1_99 ec62705_1028_1_30

@[reducible] noncomputable def ec62705_1028_1_244 :
    Nat :=
  ec62705_1028_1_105 ec62705_1028_1_31

@[reducible] noncomputable def ec62705_1028_1_245 :
    Nat :=
  ec62705_1028_1_97 ec62705_1028_1_26

@[reducible] noncomputable def ec62705_1028_1_246 :
    Nat :=
  Nat.mul (nat_lit 594) ec62705_1028_1_205

@[reducible] noncomputable def ec62705_1028_1_247 :
    Nat :=
  ec62705_1028_1_101 ec62705_1028_1_28

@[reducible] noncomputable def ec62705_1028_1_248 :
    Nat :=
  Nat.mul (nat_lit 32) ec62705_1028_1_202

@[reducible] noncomputable def ec62705_1028_1_249 :
    Nat :=
  ec62705_1028_1_90 ec62705_1028_1_43

@[reducible] noncomputable def ec62705_1028_1_250 :
    Nat :=
  ec62705_1028_1_100 ec62705_1028_1_42

@[reducible] noncomputable def ec62705_1028_1_251 :
    Nat :=
  Nat.mul (nat_lit 16) ec62705_1028_1_183

@[reducible] noncomputable def ec62705_1028_1_252 :
    Nat :=
  ec62705_1028_1_81 ec62705_1028_1_36

@[reducible] noncomputable def ec62705_1028_1_253 :
    Nat :=
  ec62705_1028_1_92 ec62705_1028_1_26

@[reducible] noncomputable def ec62705_1028_1_254 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_1028_1_172

@[reducible] noncomputable def ec62705_1028_1_255 :
    Nat :=
  ec62705_1028_1_94 ec62705_1028_1_29

@[reducible] noncomputable def ec62705_1028_1_256 :
    Nat :=
  ec62705_1028_1_87 ec62705_1028_1_38

@[reducible] noncomputable def ec62705_1028_1_257 :
    Nat :=
  Nat.mul (nat_lit 16) ec62705_1028_1_194

@[reducible] noncomputable def ec62705_1028_1_258 :
    Nat :=
  ec62705_1028_1_88 ec62705_1028_1_39

@[reducible] noncomputable def ec62705_1028_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 424)) ec62705_1028_1_186

@[reducible] noncomputable def ec62705_1028_1_260 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_1028_1_252

@[reducible] noncomputable def ec62705_1028_1_261 :
    Nat :=
  ec62705_1028_1_163 ec62705_1028_1_35

@[reducible] noncomputable def ec62705_1028_1_262 :
    Nat :=
  Nat.mul (nat_lit 32) ec62705_1028_1_242

@[reducible] noncomputable def ec62705_1028_1_263 :
    Nat :=
  Nat.mul (nat_lit 16) ec62705_1028_1_255

@[reducible] noncomputable def ec62705_1028_1_264 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_1028_1_234

@[reducible] noncomputable def ec62705_1028_1_265 :
    Nat :=
  Nat.mul (nat_lit 32) ec62705_1028_1_247

@[reducible] noncomputable def ec62705_1028_1_266 :
    Nat :=
  Nat.mul (nat_lit 16) ec62705_1028_1_240

@[reducible] noncomputable def ec62705_1028_1_267 :
    Nat :=
  Nat.mul (nat_lit 16) ec62705_1028_1_231

@[reducible] noncomputable def ec62705_1028_1_268 :
    Nat :=
  Nat.mul (nat_lit 64) ec62705_1028_1_245

@[reducible] noncomputable def ec62705_1028_1_269 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_1028_1_233

@[reducible] noncomputable def ec62705_1028_1_270 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_1028_1_238

@[reducible] noncomputable def ec62705_1028_1_271 :
    Nat :=
  Nat.mul (nat_lit 128) ec62705_1028_1_243

@[reducible] noncomputable def ec62705_1028_1_272 :
    Nat :=
  Nat.mul (nat_lit 256) ec62705_1028_1_249

@[reducible] noncomputable def ec62705_1028_1_273 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_1028_1_225

@[reducible] noncomputable def ec62705_1028_1_274 :
    Nat :=
  Nat.mul (nat_lit 2) ec62705_1028_1_241

@[reducible] noncomputable def ec62705_1028_1_275 :
    Nat :=
  ec62705_1028_1_165 ec62705_1028_1_35

@[reducible] noncomputable def ec62705_1028_1_276 :
    Nat :=
  ec62705_1028_1_21 ec62705_1028_1_228

@[reducible] noncomputable def ec62705_1028_1_277 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_1028_1_275

@[reducible] noncomputable def ec62705_1028_1_278 :
    Nat :=
  ec62705_1028_1_165 ec62705_1028_1_75

@[reducible] noncomputable def ec62705_1028_1_279 :
    Nat :=
  ec62705_1028_1_163 ec62705_1028_1_75

@[reducible] noncomputable def ec62705_1028_1_280 :
    Nat :=
  Nat.add ec62705_1028_1_59 ec62705_1028_1_166

@[reducible] noncomputable def ec62705_1028_1_281 :
    Nat :=
  Nat.mul (nat_lit 32) ec62705_1028_1_279

@[reducible] noncomputable def ec62705_1028_1_282 :
    Nat :=
  Nat.add ec62705_1028_1_151 ec62705_1028_1_154

@[reducible] noncomputable def ec62705_1028_1_285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec62705_1028_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec62705_1028_1_11 ec62705_1028_1_23 ec62705_1028_1_207

@[reducible] noncomputable def ec62705_1028_1_286 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_221 (ec62705_1028_1_19 q p) ec62705_1028_1_40

@[reducible] noncomputable def ec62705_1028_1_287 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec62705_1028_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec62705_1028_1_2 ec62705_1028_1_24 ec62705_1028_1_195

@[reducible] noncomputable def ec62705_1028_1_289 :
    Nat :=
  Nat.add ec62705_1028_1_157 ec62705_1028_1_187

@[reducible] noncomputable def ec62705_1028_1_290 :
    Nat :=
  Nat.add ec62705_1028_1_162 ec62705_1028_1_191

theorem ec62705_1028_1_291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec62705_1028_1_286 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1028_1_286 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_1028_1_286 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec62705_1028_1_286 q p))) (And (@LT.lt Real Real.instLT (ec62705_1028_1_286 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec62705_1028_1_286 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_1028_1_286 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec62705_1028_1_286 q p))) (@LE.le Real Real.instLE (ec62705_1028_1_286 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec62705_1028_1_286 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec62705_1028_1_286 q p)

@[reducible] noncomputable def ec62705_1028_1_293 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1028_1_286 q p)

@[reducible] noncomputable def ec62705_1028_1_294 :
    Nat :=
  Nat.add ec62705_1028_1_137 ec62705_1028_1_253

@[reducible] noncomputable def ec62705_1028_1_295 :
    Nat :=
  ec62705_1028_1_164 ec62705_1028_1_227

@[reducible] noncomputable def ec62705_1028_1_296 :
    Nat :=
  Nat.add ec62705_1028_1_138 ec62705_1028_1_258

@[reducible] noncomputable def ec62705_1028_1_297 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_14 (ec62705_1028_1_286 q p)

@[reducible] noncomputable def ec62705_1028_1_298 :
    Nat :=
  Nat.add ec62705_1028_1_235 ec62705_1028_1_159

@[reducible] noncomputable def ec62705_1028_1_299 :
    Nat :=
  Nat.add ec62705_1028_1_120 ec62705_1028_1_250

@[reducible] noncomputable def ec62705_1028_1_300 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec62705_1028_1_289

@[reducible] noncomputable def ec62705_1028_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec62705_1028_1_10) :=
  ec62705_1028_1_32 ec62705_1028_1_107 ec62705_1028_1_179

@[reducible] noncomputable def ec62705_1028_1_302 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec62705_1028_1_293 q p)

@[reducible] noncomputable def ec62705_1028_1_303 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec62705_1028_1_297 q p)

@[reducible] noncomputable def ec62705_1028_1_304 :
    Nat :=
  ec62705_1028_1_223 ec62705_1028_1_231

@[reducible] noncomputable def ec62705_1028_1_305 :
    Nat :=
  Nat.add ec62705_1028_1_216 ec62705_1028_1_252

@[reducible] noncomputable def ec62705_1028_1_306 :
    Nat :=
  ec62705_1028_1_223 ec62705_1028_1_255

@[reducible] noncomputable def ec62705_1028_1_307 :
    Nat :=
  Nat.add ec62705_1028_1_167 ec62705_1028_1_226

@[reducible] noncomputable def ec62705_1028_1_308 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1028_1_297 q p)

@[reducible] noncomputable def ec62705_1028_1_309 :
    Nat :=
  Nat.add ec62705_1028_1_178 ec62705_1028_1_248

@[reducible] noncomputable def ec62705_1028_1_310 :
    Nat :=
  Nat.add ec62705_1028_1_204 ec62705_1028_1_254

@[reducible] noncomputable def ec62705_1028_1_311 :
    Nat :=
  Nat.add ec62705_1028_1_188 ec62705_1028_1_257

@[reducible] noncomputable def ec62705_1028_1_312 :
    Nat :=
  Nat.add ec62705_1028_1_198 ec62705_1028_1_240

@[reducible] noncomputable def ec62705_1028_1_313 :
    Nat :=
  Nat.add ec62705_1028_1_213 ec62705_1028_1_239

@[reducible] noncomputable def ec62705_1028_1_314 :
    Nat :=
  ec62705_1028_1_164 ec62705_1028_1_260

@[reducible] noncomputable def ec62705_1028_1_315 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec62705_1028_1_297 q p)

@[reducible] noncomputable def ec62705_1028_1_316 :
    Nat :=
  Nat.add ec62705_1028_1_168 ec62705_1028_1_247

@[reducible] noncomputable def ec62705_1028_1_317 :
    Nat :=
  ec62705_1028_1_20 ec62705_1028_1_298

@[reducible] noncomputable def ec62705_1028_1_318 :
    Nat :=
  Nat.add ec62705_1028_1_171 ec62705_1028_1_266

@[reducible] noncomputable def ec62705_1028_1_319 :
    Nat :=
  Nat.add ec62705_1028_1_181 ec62705_1028_1_268

@[reducible] noncomputable def ec62705_1028_1_320 :
    Nat :=
  Nat.add ec62705_1028_1_185 ec62705_1028_1_261

@[reducible] noncomputable def ec62705_1028_1_321 :
    Nat :=
  Nat.add ec62705_1028_1_220 ec62705_1028_1_270

@[reducible] noncomputable def ec62705_1028_1_322 :
    Nat :=
  Nat.add ec62705_1028_1_267 ec62705_1028_1_215

@[reducible] noncomputable def ec62705_1028_1_323 :
    Nat :=
  Nat.add ec62705_1028_1_215 ec62705_1028_1_263

@[reducible] noncomputable def ec62705_1028_1_324 :
    Nat :=
  Nat.add ec62705_1028_1_193 ec62705_1028_1_262

@[reducible] noncomputable def ec62705_1028_1_325 :
    Nat :=
  Nat.add ec62705_1028_1_273 ec62705_1028_1_169

@[reducible] noncomputable def ec62705_1028_1_326 :
    Nat :=
  Nat.add ec62705_1028_1_274 ec62705_1028_1_182

@[reducible] noncomputable def ec62705_1028_1_327 :
    Nat :=
  Nat.add ec62705_1028_1_212 ec62705_1028_1_271

@[reducible] noncomputable def ec62705_1028_1_328 :
    Nat :=
  Nat.add ec62705_1028_1_211 ec62705_1028_1_269

@[reducible] noncomputable def ec62705_1028_1_329 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec62705_1028_1_308 q p)

@[reducible] noncomputable def ec62705_1028_1_330 :
    Nat → Nat :=
  Nat.add ec62705_1028_1_322

@[reducible] noncomputable def ec62705_1028_1_331 :
    Nat :=
  ec62705_1028_1_21 ec62705_1028_1_306

@[reducible] noncomputable def ec62705_1028_1_332 :
    Nat :=
  ec62705_1028_1_0 ec62705_1028_1_305

@[reducible] noncomputable def ec62705_1028_1_333 :
    Nat :=
  ec62705_1028_1_20 ec62705_1028_1_316

@[reducible] noncomputable def ec62705_1028_1_334 :
    Nat :=
  ec62705_1028_1_21 ec62705_1028_1_304

@[reducible] noncomputable def ec62705_1028_1_335 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec62705_1028_1_297 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec62705_1028_1_336 :
    Nat :=
  ec62705_1028_1_21 ec62705_1028_1_312

@[reducible] noncomputable def ec62705_1028_1_338 :
    Nat :=
  Nat.add ec62705_1028_1_246 ec62705_1028_1_272

@[reducible] noncomputable def ec62705_1028_1_339 :
    Nat :=
  Nat.add ec62705_1028_1_236 ec62705_1028_1_265

@[reducible] noncomputable def ec62705_1028_1_340 :
    Nat :=
  ec62705_1028_1_20 ec62705_1028_1_326

@[reducible] noncomputable def ec62705_1028_1_341 :
    Nat :=
  ec62705_1028_1_0 ec62705_1028_1_327

@[reducible] noncomputable def ec62705_1028_1_342 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec62705_1028_1_324

@[reducible] noncomputable def ec62705_1028_1_343 :
    Nat :=
  ec62705_1028_1_3 ec62705_1028_1_320

@[reducible] noncomputable def ec62705_1028_1_344 :
    Nat :=
  ec62705_1028_1_3 ec62705_1028_1_325

@[reducible] noncomputable def ec62705_1028_1_345 :
    Nat :=
  ec62705_1028_1_21 ec62705_1028_1_328

@[reducible] noncomputable def ec62705_1028_1_346 :
    Nat :=
  ec62705_1028_1_0 ec62705_1028_1_321

@[reducible] noncomputable def ec62705_1028_1_347 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec62705_1028_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec62705_1028_1_35 ec62705_1028_1_22 ec62705_1028_1_285

@[reducible] noncomputable def ec62705_1028_1_348 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec62705_1028_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec62705_1028_1_30 ec62705_1028_1_25 ec62705_1028_1_287

@[reducible] noncomputable def ec62705_1028_1_349 :
    Nat :=
  Nat.add ec62705_1028_1_229 ec62705_1028_1_281

@[reducible] noncomputable def ec62705_1028_1_350 :
    Nat :=
  Nat.add ec62705_1028_1_299 ec62705_1028_1_194

@[reducible] noncomputable def ec62705_1028_1_351 :
    Nat :=
  Nat.add ec62705_1028_1_295 ec62705_1028_1_172

@[reducible] noncomputable def ec62705_1028_1_352 :
    Nat :=
  Nat.add ec62705_1028_1_296 ec62705_1028_1_218

@[reducible] noncomputable def ec62705_1028_1_353 :
    Nat :=
  Nat.add ec62705_1028_1_277 ec62705_1028_1_278

@[reducible] noncomputable def ec62705_1028_1_354 :
    Nat :=
  Nat.add ec62705_1028_1_294 ec62705_1028_1_176

@[reducible] noncomputable def ec62705_1028_1_356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec62705_1028_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec62705_1028_1_9 ec62705_1028_1_288 ec62705_1028_1_206

@[reducible] noncomputable def ec62705_1028_1_357 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) ec62705_1028_1_17) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) ec62705_1028_1_17 (ec62705_1028_1_293 q p) ec62705_1028_1_214

@[reducible] noncomputable def ec62705_1028_1_358 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec62705_1028_1_354

@[reducible] noncomputable def ec62705_1028_1_359 :
    Nat :=
  ec62705_1028_1_0 ec62705_1028_1_351

@[reducible] noncomputable def ec62705_1028_1_360 :
    Nat :=
  ec62705_1028_1_21 ec62705_1028_1_350

@[reducible] noncomputable def ec62705_1028_1_362 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 100) ec62705_1028_1_5) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 100) ec62705_1028_1_5 (ec62705_1028_1_297 q p) ec62705_1028_1_208

@[reducible] noncomputable def ec62705_1028_1_363 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec62705_1028_1_6) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec62705_1028_1_6 (ec62705_1028_1_297 q p) ec62705_1028_1_201

theorem ec62705_1028_1_364 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348

@[reducible] noncomputable def ec62705_1028_1_365 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348

theorem ec62705_1028_1_366 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348 ec62705_1028_1_78 ec62705_1028_1_348 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348

theorem ec62705_1028_1_367 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348

theorem ec62705_1028_1_369 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348

@[reducible] noncomputable def ec62705_1028_1_370 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec62705_1028_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_32 (ec62705_1028_1_308 q p) ec62705_1028_1_179

theorem ec62705_1028_1_371 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec62705_1028_1_365 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec62705_1028_1_365 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec62705_1028_1_365

theorem ec62705_1028_1_372 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_365 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_365 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec62705_1028_1_365

theorem ec62705_1028_1_373 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_365 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_365 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec62705_1028_1_365

@[reducible] noncomputable def ec62705_1028_1_374 :
    Nat :=
  Nat.add ec62705_1028_1_259 ec62705_1028_1_331

@[reducible] noncomputable def ec62705_1028_1_375 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  ec62705_1028_1_7 ec62705_1028_1_361 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956))

@[reducible] noncomputable def ec62705_1028_1_376 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec62705_1028_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec62705_1028_1_75 ec62705_1028_1_24 ec62705_1028_1_347

@[reducible] noncomputable def ec62705_1028_1_377 :
    Nat :=
  ec62705_1028_1_330 ec62705_1028_1_276

@[reducible] noncomputable def ec62705_1028_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec62705_1028_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec62705_1028_1_43 ec62705_1028_1_25 ec62705_1028_1_356

@[reducible] noncomputable def ec62705_1028_1_379 :
    Nat :=
  Nat.add ec62705_1028_1_353 ec62705_1028_1_237

@[reducible] noncomputable def ec62705_1028_1_380 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) ec62705_1028_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) ec62705_1028_1_37 (ec62705_1028_1_45 q p) (ec62705_1028_1_357 q p)

@[reducible] noncomputable def ec62705_1028_1_381 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec62705_1028_1_297 q p) ec62705_1028_1_283

@[reducible] noncomputable def ec62705_1028_1_382 :
    Nat :=
  Nat.add ec62705_1028_1_264 ec62705_1028_1_352

@[reducible] noncomputable def ec62705_1028_1_383 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_1028_1_297 q p) ec62705_1028_1_292

@[reducible] noncomputable def ec62705_1028_1_384 :
    Nat :=
  ec62705_1028_1_20 ec62705_1028_1_379

@[reducible] noncomputable def ec62705_1028_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec62705_1028_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec62705_1028_1_13 ec62705_1028_1_355 ec62705_1028_1_170

@[reducible] noncomputable def ec62705_1028_1_386 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec62705_1028_1_383 q p)

@[reducible] noncomputable def ec62705_1028_1_387 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec62705_1028_1_1) :=
  ec62705_1028_1_41 ec62705_1028_1_55 ec62705_1028_1_375

@[reducible] noncomputable def ec62705_1028_1_388 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec62705_1028_1_1) :=
  ec62705_1028_1_41 ec62705_1028_1_361 ec62705_1028_1_200

@[reducible] noncomputable def ec62705_1028_1_389 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec62705_1028_1_383 q p)

@[reducible] noncomputable def ec62705_1028_1_390 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec62705_1028_1_383 q p)

theorem ec62705_1028_1_391 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_111 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376

theorem ec62705_1028_1_392 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376

theorem ec62705_1028_1_393 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_111 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376

@[reducible] noncomputable def ec62705_1028_1_394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376

theorem ec62705_1028_1_395 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376 ec62705_1028_1_111 ec62705_1028_1_376 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376

theorem ec62705_1028_1_396 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_394 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec62705_1028_1_394 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec62705_1028_1_394

theorem ec62705_1028_1_397 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec62705_1028_1_394

theorem ec62705_1028_1_398 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_394 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec62705_1028_1_394

theorem ec62705_1028_1_399 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec62705_1028_1_394 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec62705_1028_1_394 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec62705_1028_1_394

theorem ec62705_1028_1_400 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec62705_1028_1_394 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec62705_1028_1_394 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec62705_1028_1_394 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec62705_1028_1_394

theorem ec62705_1028_1_401 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378

theorem ec62705_1028_1_402 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378

theorem ec62705_1028_1_403 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378 ec62705_1028_1_57 ec62705_1028_1_378 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378

@[reducible] noncomputable def ec62705_1028_1_404 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378

theorem ec62705_1028_1_405 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378

theorem ec62705_1028_1_406 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_404 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec62705_1028_1_404 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec62705_1028_1_404

theorem ec62705_1028_1_407 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_404 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec62705_1028_1_404

theorem ec62705_1028_1_408 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec62705_1028_1_404

theorem ec62705_1028_1_409 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec62705_1028_1_55 (ec62705_1028_1_381 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_1028_1_55 (ec62705_1028_1_381 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec62705_1028_1_55 (ec62705_1028_1_381 q p)

theorem ec62705_1028_1_410 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec62705_1028_1_44 ec62705_1028_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec62705_1028_1_44 ec62705_1028_1_385) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec62705_1028_1_44 ec62705_1028_1_385

theorem ec62705_1028_1_411 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_69 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p)

@[reducible] noncomputable def ec62705_1028_1_412 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_1028_1_55 (ec62705_1028_1_383 q p)

theorem ec62705_1028_1_413 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec62705_1028_1_44 ec62705_1028_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec62705_1028_1_44 ec62705_1028_1_385) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec62705_1028_1_44 ec62705_1028_1_385

@[reducible] noncomputable def ec62705_1028_1_414 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec62705_1028_1_44 ec62705_1028_1_385

theorem ec62705_1028_1_415 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p)

@[reducible] noncomputable def ec62705_1028_1_416 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p)

theorem ec62705_1028_1_417 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec62705_1028_1_44 ec62705_1028_1_385 ec62705_1028_1_44 ec62705_1028_1_385 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec62705_1028_1_44 ec62705_1028_1_385

theorem ec62705_1028_1_418 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_69 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p)

theorem ec62705_1028_1_419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p) ec62705_1028_1_69 (ec62705_1028_1_380 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p)

theorem ec62705_1028_1_420 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_416 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_416 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_1028_1_416 q p)

theorem ec62705_1028_1_422 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_416 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_416 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_1028_1_416 q p)

theorem ec62705_1028_1_423 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_416 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_416 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_1028_1_416 q p)

@[reducible] noncomputable def ec62705_1028_1_424 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec62705_1028_1_55 (ec62705_1028_1_381 q p)

@[reducible] noncomputable def ec62705_1028_1_425 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec62705_1028_1_28) :=
  ec62705_1028_1_71 ec62705_1028_1_23 ec62705_1028_1_387

@[reducible] noncomputable def ec62705_1028_1_426 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1028_1_424 q p)

@[reducible] noncomputable def ec62705_1028_1_427 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec62705_1028_1_424 q p)

@[reducible] noncomputable def ec62705_1028_1_428 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec62705_1028_1_424 q p)

@[reducible] noncomputable def ec62705_1028_1_429 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec62705_1028_1_424 q p)

@[reducible] noncomputable def ec62705_1028_1_430 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec62705_1028_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_71 (ec62705_1028_1_45 q p) ec62705_1028_1_388

@[reducible] noncomputable def ec62705_1028_1_431 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec62705_1028_1_426 q p)

@[reducible] noncomputable def ec62705_1028_1_432 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec62705_1028_1_29) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_70 (ec62705_1028_1_293 q p) (ec62705_1028_1_370 q p)

theorem ec62705_1028_1_433 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 ec62705_1028_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec62705_1028_1_58 ec62705_1028_1_425) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_58 d) :=
  ec62705_1028_1_153 ec62705_1028_1_425

@[reducible] noncomputable def ec62705_1028_1_434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec62705_1028_1_119 ec62705_1028_1_425

theorem ec62705_1028_1_435 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 ec62705_1028_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec62705_1028_1_58 ec62705_1028_1_425) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_58 d) :=
  ec62705_1028_1_108 ec62705_1028_1_425

theorem ec62705_1028_1_436 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 ec62705_1028_1_425 ec62705_1028_1_58 ec62705_1028_1_425 :=
  ec62705_1028_1_126 ec62705_1028_1_425

theorem ec62705_1028_1_437 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 ec62705_1028_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 ec62705_1028_1_425 d t :=
  ec62705_1028_1_118 ec62705_1028_1_425

theorem ec62705_1028_1_438 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 (ec62705_1028_1_430 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 (ec62705_1028_1_430 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_118 (ec62705_1028_1_430 q p)

theorem ec62705_1028_1_439 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 (ec62705_1028_1_430 q p) ec62705_1028_1_58 (ec62705_1028_1_430 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_126 (ec62705_1028_1_430 q p)

theorem ec62705_1028_1_440 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_434 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec62705_1028_1_434

@[reducible] noncomputable def ec62705_1028_1_441 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_119 (ec62705_1028_1_430 q p)

theorem ec62705_1028_1_442 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 (ec62705_1028_1_430 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec62705_1028_1_58 (ec62705_1028_1_430 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_58 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_108 (ec62705_1028_1_430 q p)

theorem ec62705_1028_1_443 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec62705_1028_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec62705_1028_1_434

theorem ec62705_1028_1_444 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 (ec62705_1028_1_430 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec62705_1028_1_58 (ec62705_1028_1_430 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_58 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_153 (ec62705_1028_1_430 q p)

theorem ec62705_1028_1_445 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_441 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_441 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_1028_1_441 q p)

theorem ec62705_1028_1_446 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_441 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_441 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_441 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec62705_1028_1_441 q p)

theorem ec62705_1028_1_447 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_441 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_441 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_1028_1_441 q p)

theorem ec62705_1028_1_448 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_432 q p) ec62705_1028_1_67 (ec62705_1028_1_432 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_136 (ec62705_1028_1_432 q p)

theorem ec62705_1028_1_449 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_432 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_432 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_147 (ec62705_1028_1_432 q p)

theorem ec62705_1028_1_450 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_432 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_432 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_67 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_155 (ec62705_1028_1_432 q p)

@[reducible] noncomputable def ec62705_1028_1_451 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_128 (ec62705_1028_1_432 q p)

theorem ec62705_1028_1_452 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_432 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_432 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_67 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_141 (ec62705_1028_1_432 q p)

theorem ec62705_1028_1_453 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_451 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_451 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_1028_1_451 q p)

@[reducible] noncomputable def ec62705_1028_1_454 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec62705_1028_1_18) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec62705_1028_1_18 (ec62705_1028_1_424 q p) ec62705_1028_1_175

@[reducible] noncomputable def ec62705_1028_1_455 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) ec62705_1028_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) ec62705_1028_1_4 (ec62705_1028_1_424 q p) ec62705_1028_1_177

@[reducible] noncomputable def ec62705_1028_1_456 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 852) ec62705_1028_1_8) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 852) ec62705_1028_1_8 (ec62705_1028_1_424 q p) ec62705_1028_1_189

@[reducible] noncomputable def ec62705_1028_1_457 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 596) ec62705_1028_1_12) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 596) ec62705_1028_1_12 (ec62705_1028_1_424 q p) ec62705_1028_1_210

@[reducible] noncomputable def ec62705_1028_1_458 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec62705_1028_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec62705_1028_1_16 (ec62705_1028_1_424 q p) ec62705_1028_1_199

@[reducible] noncomputable def ec62705_1028_1_459 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec62705_1028_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_32 (ec62705_1028_1_426 q p) ec62705_1028_1_179

@[reducible] noncomputable def ec62705_1028_1_460 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec62705_1028_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec62705_1028_1_15 (ec62705_1028_1_383 q p) (ec62705_1028_1_335 q p)

@[reducible] noncomputable def ec62705_1028_1_461 :
    Nat :=
  Nat.add ec62705_1028_1_349 ec62705_1028_1_384

theorem ec62705_1028_1_462 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_34 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p)

theorem ec62705_1028_1_463 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p) ec62705_1028_1_34 (ec62705_1028_1_457 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p)

theorem ec62705_1028_1_464 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_34 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p)

@[reducible] noncomputable def ec62705_1028_1_465 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p)

theorem ec62705_1028_1_466 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_465 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_465 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_465 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_1028_1_465 q p)

theorem ec62705_1028_1_467 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec62705_1028_1_33 (ec62705_1028_1_460 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec62705_1028_1_33 (ec62705_1028_1_460 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_33 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec62705_1028_1_33 (ec62705_1028_1_460 q p)

theorem ec62705_1028_1_468 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec62705_1028_1_33 (ec62705_1028_1_460 q p) ec62705_1028_1_33 (ec62705_1028_1_460 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec62705_1028_1_33 (ec62705_1028_1_460 q p)

@[reducible] noncomputable def ec62705_1028_1_469 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec62705_1028_1_33 (ec62705_1028_1_460 q p)

theorem ec62705_1028_1_470 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec62705_1028_1_33 (ec62705_1028_1_460 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec62705_1028_1_33 (ec62705_1028_1_460 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_33 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec62705_1028_1_33 (ec62705_1028_1_460 q p)

@[reducible] noncomputable def ec62705_1028_1_471 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec62705_1028_1_29) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_70 (ec62705_1028_1_426 q p) ec62705_1028_1_301

@[reducible] noncomputable def ec62705_1028_1_472 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec62705_1028_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec62705_1028_1_31 (ec62705_1028_1_383 q p) (ec62705_1028_1_363 q p)

@[reducible] noncomputable def ec62705_1028_1_473 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 100) ec62705_1028_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 100) ec62705_1028_1_38 (ec62705_1028_1_383 q p) (ec62705_1028_1_362 q p)

theorem ec62705_1028_1_474 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_67 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_155 (ec62705_1028_1_471 q p)

theorem ec62705_1028_1_475 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p) ec62705_1028_1_67 (ec62705_1028_1_471 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_136 (ec62705_1028_1_471 q p)

theorem ec62705_1028_1_476 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_147 (ec62705_1028_1_471 q p)

theorem ec62705_1028_1_477 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_67 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_141 (ec62705_1028_1_471 q p)

@[reducible] noncomputable def ec62705_1028_1_478 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_128 (ec62705_1028_1_471 q p)

theorem ec62705_1028_1_479 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_478 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_478 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_478 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_1028_1_478 q p)

theorem ec62705_1028_1_480 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_478 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_478 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_478 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_478 q p)

theorem ec62705_1028_1_481 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_478 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec62705_1028_1_478 q p)

theorem ec62705_1028_1_482 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_478 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_478 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_1028_1_478 q p)

theorem ec62705_1028_1_483 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p) ec62705_1028_1_79 (ec62705_1028_1_472 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p)

theorem ec62705_1028_1_484 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p)

theorem ec62705_1028_1_485 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p) ec62705_1028_1_63 (ec62705_1028_1_473 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p)

theorem ec62705_1028_1_486 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_79 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p)

theorem ec62705_1028_1_487 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_79 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p)

theorem ec62705_1028_1_488 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_63 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p)

@[reducible] noncomputable def ec62705_1028_1_489 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p)

theorem ec62705_1028_1_490 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_63 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p)

@[reducible] noncomputable def ec62705_1028_1_491 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p)

theorem ec62705_1028_1_492 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_478 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_478 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_1028_1_478 q p)

theorem ec62705_1028_1_493 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p)

theorem ec62705_1028_1_494 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_489 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_489 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_1028_1_489 q p)

theorem ec62705_1028_1_495 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_489 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_489 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_1028_1_489 q p)

theorem ec62705_1028_1_496 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_491 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_491 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_1028_1_491 q p)

theorem ec62705_1028_1_497 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_491 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_491 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_1028_1_491 q p)

theorem ec62705_1028_1_498 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348 ec62705_1028_1_30 ec62705_1028_1_287 :=
  ec62705_1028_1_367 ec62705_1028_1_30 ec62705_1028_1_25 ec62705_1028_1_287 ec62705_1028_1_366

@[reducible] noncomputable def ec62705_1028_1_499 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) ec62705_1028_1_42) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_61 (ec62705_1028_1_297 q p) (ec62705_1028_1_455 q p)

@[reducible] noncomputable def ec62705_1028_1_500 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec62705_1028_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_68 (ec62705_1028_1_297 q p) (ec62705_1028_1_454 q p)

@[reducible] noncomputable def ec62705_1028_1_501 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec62705_1028_1_29) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_70 (ec62705_1028_1_308 q p) (ec62705_1028_1_459 q p)

theorem ec62705_1028_1_502 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_129 (ec62705_1028_1_500 q p)

theorem ec62705_1028_1_503 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_134 (ec62705_1028_1_500 q p)

theorem ec62705_1028_1_504 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p) ec62705_1028_1_62 (ec62705_1028_1_499 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_130 (ec62705_1028_1_499 q p)

@[reducible] noncomputable def ec62705_1028_1_505 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_161 (ec62705_1028_1_500 q p)

theorem ec62705_1028_1_506 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_62 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_112 (ec62705_1028_1_499 q p)

theorem ec62705_1028_1_507 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p) ec62705_1028_1_66 (ec62705_1028_1_500 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_156 (ec62705_1028_1_500 q p)

theorem ec62705_1028_1_508 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_135 (ec62705_1028_1_499 q p)

@[reducible] noncomputable def ec62705_1028_1_509 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_122 (ec62705_1028_1_499 q p)

theorem ec62705_1028_1_510 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_62 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_158 (ec62705_1028_1_499 q p)

theorem ec62705_1028_1_511 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_109 (ec62705_1028_1_500 q p)

theorem ec62705_1028_1_512 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_509 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_509 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_1028_1_509 q p)

theorem ec62705_1028_1_513 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_505 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_505 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_505 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_1028_1_505 q p)

theorem ec62705_1028_1_514 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_505 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_505 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_1028_1_505 q p)

theorem ec62705_1028_1_515 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_505 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_505 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_1028_1_505 q p)

theorem ec62705_1028_1_516 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_509 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_509 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_509 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_1028_1_509 q p)

theorem ec62705_1028_1_517 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_509 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_509 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_1028_1_509 q p)

theorem ec62705_1028_1_518 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_501 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_501 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_147 (ec62705_1028_1_501 q p)

theorem ec62705_1028_1_519 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_501 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_501 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_67 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_155 (ec62705_1028_1_501 q p)

@[reducible] noncomputable def ec62705_1028_1_520 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_128 (ec62705_1028_1_501 q p)

theorem ec62705_1028_1_521 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_501 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_501 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_67 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_141 (ec62705_1028_1_501 q p)

theorem ec62705_1028_1_522 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_501 q p) ec62705_1028_1_67 (ec62705_1028_1_501 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_136 (ec62705_1028_1_501 q p)

theorem ec62705_1028_1_523 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_520 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_520 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_1028_1_520 q p)

theorem ec62705_1028_1_524 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_520 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_520 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_1028_1_520 q p)

@[reducible] noncomputable def ec62705_1028_1_525 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec62705_1028_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec62705_1028_1_39 (ec62705_1028_1_383 q p) (ec62705_1028_1_458 q p)

@[reducible] noncomputable def ec62705_1028_1_526 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) ec62705_1028_1_42) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_61 (ec62705_1028_1_383 q p) (ec62705_1028_1_455 q p)

@[reducible] noncomputable def ec62705_1028_1_527 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec62705_1028_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_68 (ec62705_1028_1_383 q p) (ec62705_1028_1_454 q p)

@[reducible] noncomputable def ec62705_1028_1_528 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 852) ec62705_1028_1_26) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 852) ec62705_1028_1_26 (ec62705_1028_1_383 q p) (ec62705_1028_1_456 q p)

theorem ec62705_1028_1_529 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_72 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p)

theorem ec62705_1028_1_530 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p) ec62705_1028_1_74 (ec62705_1028_1_528 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p)

theorem ec62705_1028_1_531 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p) ec62705_1028_1_62 (ec62705_1028_1_526 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_130 (ec62705_1028_1_526 q p)

theorem ec62705_1028_1_532 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p)

theorem ec62705_1028_1_533 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_62 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_112 (ec62705_1028_1_526 q p)

theorem ec62705_1028_1_534 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_135 (ec62705_1028_1_526 q p)

theorem ec62705_1028_1_535 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_62 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_158 (ec62705_1028_1_526 q p)

theorem ec62705_1028_1_536 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p) ec62705_1028_1_66 (ec62705_1028_1_527 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_156 (ec62705_1028_1_527 q p)

@[reducible] noncomputable def ec62705_1028_1_537 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_161 (ec62705_1028_1_527 q p)

theorem ec62705_1028_1_538 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p) ec62705_1028_1_72 (ec62705_1028_1_525 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p)

theorem ec62705_1028_1_539 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p)

theorem ec62705_1028_1_540 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_134 (ec62705_1028_1_527 q p)

theorem ec62705_1028_1_541 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p)

theorem ec62705_1028_1_542 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_109 (ec62705_1028_1_527 q p)

@[reducible] noncomputable def ec62705_1028_1_543 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_122 (ec62705_1028_1_526 q p)

theorem ec62705_1028_1_544 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_72 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p)

@[reducible] noncomputable def ec62705_1028_1_545 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p)

theorem ec62705_1028_1_546 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_129 (ec62705_1028_1_527 q p)

theorem ec62705_1028_1_547 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p)

@[reducible] noncomputable def ec62705_1028_1_548 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p)

theorem ec62705_1028_1_549 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_537 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_537 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_1028_1_537 q p)

theorem ec62705_1028_1_550 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_543 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_543 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_1028_1_543 q p)

theorem ec62705_1028_1_551 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_548 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_548 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_1028_1_548 q p)

theorem ec62705_1028_1_552 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_548 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_548 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_1028_1_548 q p)

theorem ec62705_1028_1_553 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_545 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_545 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_545 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_545 q p)

theorem ec62705_1028_1_554 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_543 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_543 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_1028_1_543 q p)

theorem ec62705_1028_1_555 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_545 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec62705_1028_1_545 q p)

theorem ec62705_1028_1_556 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376 ec62705_1028_1_75 ec62705_1028_1_347 :=
  ec62705_1028_1_392 ec62705_1028_1_75 ec62705_1028_1_24 ec62705_1028_1_347 ec62705_1028_1_395

theorem ec62705_1028_1_557 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec62705_1028_1_383 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec62705_1028_1_297 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec62705_1028_1_383 q p) (ec62705_1028_1_297 q p) Bool.false (nat_lit 1) (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec62705_1028_1_297 q p) ec62705_1028_1_292 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec62705_1028_1_283 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))

theorem ec62705_1028_1_558 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378 ec62705_1028_1_43 ec62705_1028_1_356 :=
  ec62705_1028_1_402 ec62705_1028_1_43 ec62705_1028_1_25 ec62705_1028_1_356 ec62705_1028_1_403

theorem ec62705_1028_1_559 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p) ec62705_1028_1_37 (ec62705_1028_1_357 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_415 q p ec62705_1028_1_37 (ec62705_1028_1_45 q p) (ec62705_1028_1_357 q p) (ec62705_1028_1_419 q p)

theorem ec62705_1028_1_560 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348 ec62705_1028_1_2 ec62705_1028_1_195 :=
  ec62705_1028_1_367 ec62705_1028_1_2 ec62705_1028_1_24 ec62705_1028_1_195 ec62705_1028_1_498

theorem ec62705_1028_1_561 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec62705_1028_1_44 ec62705_1028_1_385 ec62705_1028_1_13 ec62705_1028_1_170 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec62705_1028_1_44 ec62705_1028_1_385 ec62705_1028_1_13 ec62705_1028_1_355 ec62705_1028_1_170 ec62705_1028_1_417

theorem ec62705_1028_1_562 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 ec62705_1028_1_425 ec62705_1028_1_28 ec62705_1028_1_387 :=
  ec62705_1028_1_437 ec62705_1028_1_28 ec62705_1028_1_23 ec62705_1028_1_387 ec62705_1028_1_436

theorem ec62705_1028_1_563 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 (ec62705_1028_1_430 q p) ec62705_1028_1_28 ec62705_1028_1_388 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_438 q p ec62705_1028_1_28 (ec62705_1028_1_45 q p) ec62705_1028_1_388 (ec62705_1028_1_439 q p)

theorem ec62705_1028_1_564 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_432 q p) ec62705_1028_1_29 (ec62705_1028_1_370 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_449 q p ec62705_1028_1_29 (ec62705_1028_1_293 q p) (ec62705_1028_1_370 q p) (ec62705_1028_1_448 q p)

theorem ec62705_1028_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376 ec62705_1028_1_35 ec62705_1028_1_285 :=
  ec62705_1028_1_392 ec62705_1028_1_35 ec62705_1028_1_22 ec62705_1028_1_285 ec62705_1028_1_556

theorem ec62705_1028_1_566 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378 ec62705_1028_1_9 ec62705_1028_1_206 :=
  ec62705_1028_1_402 ec62705_1028_1_9 ec62705_1028_1_288 ec62705_1028_1_206 ec62705_1028_1_558

theorem ec62705_1028_1_567 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p) ec62705_1028_1_12 ec62705_1028_1_210 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p) ec62705_1028_1_12 (ec62705_1028_1_424 q p) ec62705_1028_1_210 (ec62705_1028_1_463 q p)

theorem ec62705_1028_1_568 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p) ec62705_1028_1_17 ec62705_1028_1_214 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_415 q p ec62705_1028_1_17 (ec62705_1028_1_293 q p) ec62705_1028_1_214 (ec62705_1028_1_559 q p)

theorem ec62705_1028_1_569 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec62705_1028_1_33 (ec62705_1028_1_460 q p) ec62705_1028_1_15 (ec62705_1028_1_335 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec62705_1028_1_33 (ec62705_1028_1_460 q p) ec62705_1028_1_15 (ec62705_1028_1_383 q p) (ec62705_1028_1_335 q p) (ec62705_1028_1_468 q p)

theorem ec62705_1028_1_570 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p) ec62705_1028_1_29 ec62705_1028_1_301 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_476 q p ec62705_1028_1_29 (ec62705_1028_1_426 q p) ec62705_1028_1_301 (ec62705_1028_1_475 q p)

theorem ec62705_1028_1_571 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376 ec62705_1028_1_11 ec62705_1028_1_207 :=
  ec62705_1028_1_392 ec62705_1028_1_11 ec62705_1028_1_23 ec62705_1028_1_207 ec62705_1028_1_565

theorem ec62705_1028_1_572 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p) ec62705_1028_1_31 (ec62705_1028_1_363 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_493 q p ec62705_1028_1_31 (ec62705_1028_1_383 q p) (ec62705_1028_1_363 q p) (ec62705_1028_1_483 q p)

theorem ec62705_1028_1_573 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p) ec62705_1028_1_38 (ec62705_1028_1_362 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_484 q p ec62705_1028_1_38 (ec62705_1028_1_383 q p) (ec62705_1028_1_362 q p) (ec62705_1028_1_485 q p)

theorem ec62705_1028_1_574 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 ec62705_1028_1_425 ec62705_1028_1_1 ec62705_1028_1_375 :=
  ec62705_1028_1_437 ec62705_1028_1_1 ec62705_1028_1_55 ec62705_1028_1_375 ec62705_1028_1_562

theorem ec62705_1028_1_575 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec62705_1028_1_58 (ec62705_1028_1_430 q p) ec62705_1028_1_1 ec62705_1028_1_200 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_438 q p ec62705_1028_1_1 ec62705_1028_1_361 ec62705_1028_1_200 (ec62705_1028_1_563 q p)

theorem ec62705_1028_1_576 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_432 q p) ec62705_1028_1_10 ec62705_1028_1_179 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_449 q p ec62705_1028_1_10 (ec62705_1028_1_308 q p) ec62705_1028_1_179 (ec62705_1028_1_564 q p)

theorem ec62705_1028_1_577 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p) ec62705_1028_1_42 (ec62705_1028_1_455 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_508 q p ec62705_1028_1_42 (ec62705_1028_1_297 q p) (ec62705_1028_1_455 q p) (ec62705_1028_1_504 q p)

theorem ec62705_1028_1_578 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p) ec62705_1028_1_36 (ec62705_1028_1_454 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_503 q p ec62705_1028_1_36 (ec62705_1028_1_297 q p) (ec62705_1028_1_454 q p) (ec62705_1028_1_507 q p)

theorem ec62705_1028_1_579 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p)) ec62705_1028_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_34 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_464 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 596)) (ec62705_1028_1_567 q p)

theorem ec62705_1028_1_580 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_501 q p) ec62705_1028_1_29 (ec62705_1028_1_459 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_518 q p ec62705_1028_1_29 (ec62705_1028_1_308 q p) (ec62705_1028_1_459 q p) (ec62705_1028_1_522 q p)

theorem ec62705_1028_1_581 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_1028_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_111 (nat_lit 1)) :=
  ec62705_1028_1_393 (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec62705_1028_1_571

theorem ec62705_1028_1_582 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p) ec62705_1028_1_42 (ec62705_1028_1_455 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_534 q p ec62705_1028_1_42 (ec62705_1028_1_383 q p) (ec62705_1028_1_455 q p) (ec62705_1028_1_531 q p)

theorem ec62705_1028_1_583 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p) ec62705_1028_1_39 (ec62705_1028_1_458 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_541 q p ec62705_1028_1_39 (ec62705_1028_1_383 q p) (ec62705_1028_1_458 q p) (ec62705_1028_1_538 q p)

theorem ec62705_1028_1_584 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p) ec62705_1028_1_36 (ec62705_1028_1_454 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_540 q p ec62705_1028_1_36 (ec62705_1028_1_383 q p) (ec62705_1028_1_454 q p) (ec62705_1028_1_536 q p)

theorem ec62705_1028_1_585 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p) ec62705_1028_1_26 (ec62705_1028_1_456 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_547 q p ec62705_1028_1_26 (ec62705_1028_1_383 q p) (ec62705_1028_1_456 q p) (ec62705_1028_1_530 q p)

theorem ec62705_1028_1_586 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p) ec62705_1028_1_10 ec62705_1028_1_179 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_476 q p ec62705_1028_1_10 ec62705_1028_1_107 ec62705_1028_1_179 (ec62705_1028_1_570 q p)

theorem ec62705_1028_1_587 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p) ec62705_1028_1_5 ec62705_1028_1_208 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_484 q p ec62705_1028_1_5 (ec62705_1028_1_297 q p) ec62705_1028_1_208 (ec62705_1028_1_573 q p)

theorem ec62705_1028_1_588 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p) ec62705_1028_1_6 ec62705_1028_1_201 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_493 q p ec62705_1028_1_6 (ec62705_1028_1_297 q p) ec62705_1028_1_201 (ec62705_1028_1_572 q p)

theorem ec62705_1028_1_589 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p) ec62705_1028_1_18 ec62705_1028_1_175 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_503 q p ec62705_1028_1_18 (ec62705_1028_1_424 q p) ec62705_1028_1_175 (ec62705_1028_1_578 q p)

theorem ec62705_1028_1_590 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p) ec62705_1028_1_4 ec62705_1028_1_177 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_508 q p ec62705_1028_1_4 (ec62705_1028_1_424 q p) ec62705_1028_1_177 (ec62705_1028_1_577 q p)

theorem ec62705_1028_1_591 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_501 q p) ec62705_1028_1_10 ec62705_1028_1_179 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_518 q p ec62705_1028_1_10 (ec62705_1028_1_426 q p) ec62705_1028_1_179 (ec62705_1028_1_580 q p)

theorem ec62705_1028_1_592 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p) ec62705_1028_1_18 ec62705_1028_1_175 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_540 q p ec62705_1028_1_18 (ec62705_1028_1_424 q p) ec62705_1028_1_175 (ec62705_1028_1_584 q p)

theorem ec62705_1028_1_593 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_1028_1_424 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_72 ec62705_1028_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_529 q p ec62705_1028_1_16 (ec62705_1028_1_424 q p) ec62705_1028_1_199 (ec62705_1028_1_583 q p)

theorem ec62705_1028_1_594 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p) ec62705_1028_1_4 ec62705_1028_1_177 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_534 q p ec62705_1028_1_4 (ec62705_1028_1_424 q p) ec62705_1028_1_177 (ec62705_1028_1_582 q p)

theorem ec62705_1028_1_595 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p) ec62705_1028_1_8 ec62705_1028_1_189 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_547 q p ec62705_1028_1_8 (ec62705_1028_1_424 q p) ec62705_1028_1_189 (ec62705_1028_1_585 q p)

theorem ec62705_1028_1_596 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p) ec62705_1028_1_16 ec62705_1028_1_199 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_541 q p ec62705_1028_1_16 (ec62705_1028_1_424 q p) ec62705_1028_1_199 (ec62705_1028_1_583 q p)

theorem ec62705_1028_1_597 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_1028_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_66 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_546 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec62705_1028_1_592 q p)

theorem ec62705_1028_1_598 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_1028_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_74 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_539 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 852)) (ec62705_1028_1_595 q p)

theorem ec62705_1028_1_599 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p)) ec62705_1028_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_72 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_544 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec62705_1028_1_596 q p)

theorem ec62705_1028_1_600 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_1028_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_62 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_533 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212)) (ec62705_1028_1_594 q p)

theorem ec62705_1028_1_601 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_545 q p) (Nat.add ec62705_1028_1_264 ec62705_1028_1_352) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_553 q p ec62705_1028_1_264 ec62705_1028_1_352 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec62705_1028_1_545 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec62705_1028_1_383 q p) (nat_lit 0) ec62705_1028_1_234 (ec62705_1028_1_555 q p) (ec62705_1028_1_544 q p ec62705_1028_1_39 (ec62705_1028_1_383 q p) (ec62705_1028_1_458 q p) (ec62705_1028_1_538 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec62705_1028_1_33 (ec62705_1028_1_460 q p) (Nat.add ec62705_1028_1_145 ec62705_1028_1_280) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec62705_1028_1_383 q p) (nat_lit 0) (ec62705_1028_1_51 ec62705_1028_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec62705_1028_1_469 q p)) (ec62705_1028_1_470 q p ec62705_1028_1_15 (ec62705_1028_1_383 q p) (ec62705_1028_1_335 q p) (ec62705_1028_1_468 q p)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_469 q p) ec62705_1028_1_145 ec62705_1028_1_280 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec62705_1028_1_469 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec62705_1028_1_297 q p) (nat_lit 0) ec62705_1028_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec62705_1028_1_469 q p)) (ec62705_1028_1_467 q p (nat_lit 1) (ec62705_1028_1_297 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec62705_1028_1_569 q p)) ((ec62705_1028_1_291 q p).2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec62705_1028_1_19 q p) ec62705_1028_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec62705_1028_1_469 q p) (ec62705_1028_1_297 q p) (ec62705_1028_1_386 q p) ec62705_1028_1_59 ec62705_1028_1_166 (ec62705_1028_1_470 q p (nat_lit 1) (ec62705_1028_1_297 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec62705_1028_1_569 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_1028_1_469 q p) (ec62705_1028_1_383 q p) ec62705_1028_1_117 (nat_lit 4) (ec62705_1028_1_467 q p ec62705_1028_1_15 (ec62705_1028_1_383 q p) (ec62705_1028_1_335 q p) (ec62705_1028_1_468 q p))) (ec62705_1028_1_557 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec62705_1028_1_545 q p) (ec62705_1028_1_412 q p) (ec62705_1028_1_424 q p) ec62705_1028_1_296 ec62705_1028_1_218 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec62705_1028_1_545 q p) ec62705_1028_1_55 (ec62705_1028_1_383 q p) ec62705_1028_1_138 ec62705_1028_1_258 (ec62705_1028_1_529 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec62705_1028_1_596 q p)) (ec62705_1028_1_529 q p ec62705_1028_1_39 (ec62705_1028_1_383 q p) (ec62705_1028_1_458 q p) (ec62705_1028_1_538 q p))) (ec62705_1028_1_544 q p ec62705_1028_1_16 (ec62705_1028_1_424 q p) ec62705_1028_1_199 (ec62705_1028_1_583 q p)) (ec62705_1028_1_409 q p))

@[reducible] noncomputable def ec62705_1028_1_619 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_545 q p

theorem ec62705_1028_1_620 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p) ec62705_1028_1_31 (ec62705_1028_1_363 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_572 q p

theorem ec62705_1028_1_621 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p)) ec62705_1028_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_34 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_579 q p

theorem ec62705_1028_1_622 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p) ec62705_1028_1_36 (ec62705_1028_1_454 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_584 q p

theorem ec62705_1028_1_623 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_548 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_548 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_551 q p

@[reducible] noncomputable def ec62705_1028_1_624 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_431 q p

theorem ec62705_1028_1_625 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p)) ec62705_1028_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_72 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_599 q p

theorem ec62705_1028_1_626 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p) ec62705_1028_1_34 (ec62705_1028_1_457 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_463 q p

theorem ec62705_1028_1_627 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p) ec62705_1028_1_5 ec62705_1028_1_208 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_587 q p

theorem ec62705_1028_1_628 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p) ec62705_1028_1_63 (ec62705_1028_1_473 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_485 q p

@[reducible] noncomputable def ec62705_1028_1_629 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_505 q p

@[reducible] noncomputable def ec62705_1028_1_630 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_548 q p

@[reducible] noncomputable def ec62705_1028_1_631 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_424 q p

@[reducible] noncomputable def ec62705_1028_1_632 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_303 q p

theorem ec62705_1028_1_633 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_79 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_487 q p

theorem ec62705_1028_1_634 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p) ec62705_1028_1_4 ec62705_1028_1_177 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_590 q p

@[reducible] noncomputable def ec62705_1028_1_635 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_426 q p

@[reducible] noncomputable def ec62705_1028_1_636 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_386 q p

@[reducible] noncomputable def ec62705_1028_1_637 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) ec62705_1028_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_455 q p

@[reducible] noncomputable def ec62705_1028_1_638 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_390 q p

@[reducible] noncomputable def ec62705_1028_1_639 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec62705_1028_1_6) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_363 q p

@[reducible] noncomputable def ec62705_1028_1_640 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_489 q p

theorem ec62705_1028_1_641 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_478 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_481 q p

@[reducible] noncomputable def ec62705_1028_1_642 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_427 q p

theorem ec62705_1028_1_643 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_1028_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_74 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_598 q p

theorem ec62705_1028_1_644 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_67 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_477 q p

theorem ec62705_1028_1_645 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p) ec62705_1028_1_38 (ec62705_1028_1_362 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_573 q p

theorem ec62705_1028_1_646 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_520 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_520 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_524 q p

@[reducible] noncomputable def ec62705_1028_1_647 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_315 q p

theorem ec62705_1028_1_648 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p) ec62705_1028_1_67 (ec62705_1028_1_471 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_475 q p

theorem ec62705_1028_1_649 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p) ec62705_1028_1_42 (ec62705_1028_1_455 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_577 q p

theorem ec62705_1028_1_650 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_63 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_490 q p

theorem ec62705_1028_1_651 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_511 q p

theorem ec62705_1028_1_652 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_62 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_535 q p

theorem ec62705_1028_1_653 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec62705_1028_1_55 (ec62705_1028_1_381 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_1028_1_55 (ec62705_1028_1_381 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_409 q p

theorem ec62705_1028_1_654 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_543 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_543 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_554 q p

theorem ec62705_1028_1_655 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p) ec62705_1028_1_74 (ec62705_1028_1_528 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_530 q p

@[reducible] noncomputable def ec62705_1028_1_656 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_543 q p

theorem ec62705_1028_1_657 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_505 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_505 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_515 q p

theorem ec62705_1028_1_658 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_502 q p

theorem ec62705_1028_1_659 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p) ec62705_1028_1_18 ec62705_1028_1_175 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_589 q p

theorem ec62705_1028_1_660 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_539 q p

theorem ec62705_1028_1_661 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_505 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_505 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_505 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_513 q p

theorem ec62705_1028_1_662 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_501 q p) ec62705_1028_1_29 (ec62705_1028_1_459 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_580 q p

@[reducible] noncomputable def ec62705_1028_1_663 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_520 q p

theorem ec62705_1028_1_664 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_478 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_478 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_492 q p

@[reducible] noncomputable def ec62705_1028_1_665 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_428 q p

theorem ec62705_1028_1_666 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_478 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_478 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_478 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_480 q p

theorem ec62705_1028_1_667 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_537 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_537 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_549 q p

theorem ec62705_1028_1_668 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_491 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_491 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_496 q p

@[reducible] noncomputable def ec62705_1028_1_669 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec62705_1028_1_18) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_454 q p

@[reducible] noncomputable def ec62705_1028_1_670 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 852) ec62705_1028_1_8) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_456 q p

theorem ec62705_1028_1_671 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p) ec62705_1028_1_66 (ec62705_1028_1_527 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_536 q p

theorem ec62705_1028_1_672 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_1028_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_66 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_597 q p

@[reducible] noncomputable def ec62705_1028_1_673 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_389 q p

theorem ec62705_1028_1_674 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p) ec62705_1028_1_66 (ec62705_1028_1_500 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_507 q p

theorem ec62705_1028_1_675 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_545 q p) (Nat.add ec62705_1028_1_264 ec62705_1028_1_352) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_601 q p

theorem ec62705_1028_1_676 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p) ec62705_1028_1_42 (ec62705_1028_1_455 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_582 q p

theorem ec62705_1028_1_677 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_62 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_533 q p

theorem ec62705_1028_1_678 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_465 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_465 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_465 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_466 q p

theorem ec62705_1028_1_679 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_546 q p

@[reducible] noncomputable def ec62705_1028_1_680 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 100) ec62705_1028_1_5) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_362 q p

theorem ec62705_1028_1_681 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_67 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_474 q p

theorem ec62705_1028_1_682 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_478 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_478 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_482 q p

theorem ec62705_1028_1_683 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p) ec62705_1028_1_10 ec62705_1028_1_179 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_586 q p

theorem ec62705_1028_1_684 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p) ec62705_1028_1_62 (ec62705_1028_1_526 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_531 q p

theorem ec62705_1028_1_685 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_34 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_462 q p

theorem ec62705_1028_1_686 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec62705_1028_1_383 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec62705_1028_1_297 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_557 q p

theorem ec62705_1028_1_687 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p) ec62705_1028_1_26 (ec62705_1028_1_456 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_585 q p

theorem ec62705_1028_1_688 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_489 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_489 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_495 q p

@[reducible] noncomputable def ec62705_1028_1_689 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec62705_1028_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_525 q p

@[reducible] noncomputable def ec62705_1028_1_690 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_429 q p

theorem ec62705_1028_1_691 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_548 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_548 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_552 q p

theorem ec62705_1028_1_692 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_543 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_543 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_550 q p

@[reducible] noncomputable def ec62705_1028_1_693 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_537 q p

theorem ec62705_1028_1_694 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_79 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_486 q p

@[reducible] noncomputable def ec62705_1028_1_695 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_412 q p

theorem ec62705_1028_1_696 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_489 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_489 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_494 q p

@[reducible] noncomputable def ec62705_1028_1_697 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_509 q p

theorem ec62705_1028_1_698 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p) ec62705_1028_1_29 ec62705_1028_1_301 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_570 q p

theorem ec62705_1028_1_699 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_509 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_509 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_517 q p

theorem ec62705_1028_1_700 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_62 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_506 q p

@[reducible] noncomputable def ec62705_1028_1_701 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_465 q p

theorem ec62705_1028_1_702 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_509 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_509 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_509 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_516 q p

theorem ec62705_1028_1_703 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_491 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_491 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_497 q p

theorem ec62705_1028_1_704 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_532 q p

theorem ec62705_1028_1_705 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_527 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_542 q p

theorem ec62705_1028_1_706 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_509 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_509 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_512 q p

theorem ec62705_1028_1_707 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p) ec62705_1028_1_6 ec62705_1028_1_201 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_588 q p

theorem ec62705_1028_1_708 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_62 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_510 q p

theorem ec62705_1028_1_709 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p) ec62705_1028_1_79 (ec62705_1028_1_472 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_483 q p

theorem ec62705_1028_1_710 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_499 q p) ec62705_1028_1_62 (ec62705_1028_1_499 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_504 q p

@[reducible] noncomputable def ec62705_1028_1_711 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_308 q p

theorem ec62705_1028_1_712 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_525 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_1028_1_424 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_72 ec62705_1028_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_593 q p

theorem ec62705_1028_1_713 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_478 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_478 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_478 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_479 q p

theorem ec62705_1028_1_714 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_501 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_501 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_67 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_519 q p

@[reducible] noncomputable def ec62705_1028_1_715 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_297 q p

theorem ec62705_1028_1_716 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212) ec62705_1028_1_62 (ec62705_1028_1_526 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_1028_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1028_1_62 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_600 q p

@[reducible] noncomputable def ec62705_1028_1_717 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_383 q p

theorem ec62705_1028_1_718 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec62705_1028_1_66 (ec62705_1028_1_500 q p) ec62705_1028_1_36 (ec62705_1028_1_454 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_578 q p

theorem ec62705_1028_1_719 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1028_1_63 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_488 q p

@[reducible] noncomputable def ec62705_1028_1_720 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_491 q p

theorem ec62705_1028_1_721 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_505 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_1028_1_505 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_514 q p

theorem ec62705_1028_1_722 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec62705_1028_1_297 q p) (ec62705_1028_1_424 q p)) → @LT.lt Real Real.instLT (ec62705_1028_1_631 q p) (ec62705_1028_1_715 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec62705_1028_1_297 q p) (ec62705_1028_1_424 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec62705_1028_1_715 q p) (ec62705_1028_1_631 q p) h

@[reducible] noncomputable def ec62705_1375_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec62705_1375_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec62705_1375_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) (nat_lit 1)

@[reducible] noncomputable def ec62705_1375_1_6 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p

@[reducible] noncomputable def ec62705_1375_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec62705_1375_1_10 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec62705_1375_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_4

@[reducible] noncomputable def ec62705_1375_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec62705_1375_1_2

@[reducible] noncomputable def ec62705_1375_1_23 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1375_1_10 q p)

@[reducible] noncomputable def ec62705_1375_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec62705_1375_1_1

@[reducible] noncomputable def ec62705_1375_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec62705_1375_1_7

@[reducible] noncomputable def ec62705_1375_1_29 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1375_1_0 (ec62705_1375_1_6 q p)

@[reducible] noncomputable def ec62705_1375_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_21

@[reducible] noncomputable def ec62705_1375_1_47 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1375_1_29 q p)

@[reducible] noncomputable def ec62705_1375_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_40

@[reducible] noncomputable def ec62705_1375_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec62705_1375_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec62705_1375_1_61 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec62705_1375_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec62705_1375_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_52

@[reducible] noncomputable def ec62705_1375_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) (nat_lit 1) ec62705_1375_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 51408))

@[reducible] noncomputable def ec62705_1375_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_62

@[reducible] noncomputable def ec62705_1375_1_69 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec62705_1375_1_20 (ec62705_1375_1_6 q p)

@[reducible] noncomputable def ec62705_1375_1_70 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1375_1_64 (ec62705_1375_1_10 q p)

@[reducible] noncomputable def ec62705_1375_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_67

@[reducible] noncomputable def ec62705_1375_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_71

@[reducible] noncomputable def ec62705_1375_1_73 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1375_1_0 (ec62705_1375_1_69 q p)

@[reducible] noncomputable def ec62705_1375_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_72

@[reducible] noncomputable def ec62705_1375_1_81 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_4 ec62705_1375_1_19 ec62705_1375_1_63

@[reducible] noncomputable def ec62705_1375_1_82 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1375_1_73 q p)

@[reducible] noncomputable def ec62705_1375_1_83 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1375_1_70 q p ec62705_1375_1_25

@[reducible] noncomputable def ec62705_1375_1_84 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1375_1_70 q p ec62705_1375_1_26

@[reducible] noncomputable def ec62705_1375_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_74

@[reducible] noncomputable def ec62705_1375_1_86 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1375_1_39 ec62705_1375_1_48 (ec62705_1375_1_29 q p)

@[reducible] noncomputable def ec62705_1375_1_88 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1375_1_83 q p)

@[reducible] noncomputable def ec62705_1375_1_89 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1375_1_84 q p)

@[reducible] noncomputable def ec62705_1375_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_85

@[reducible] noncomputable def ec62705_1375_1_95 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1375_1_8 (ec62705_1375_1_84 q p)

@[reducible] noncomputable def ec62705_1375_1_96 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1375_1_86 q p)

@[reducible] noncomputable def ec62705_1375_1_97 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1375_1_8 (ec62705_1375_1_83 q p)

@[reducible] noncomputable def ec62705_1375_1_98 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1375_1_97 q p)

@[reducible] noncomputable def ec62705_1375_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_94

@[reducible] noncomputable def ec62705_1375_1_100 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1375_1_95 q p)

@[reducible] noncomputable def ec62705_1375_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_99

@[reducible] noncomputable def ec62705_1375_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_101

@[reducible] noncomputable def ec62705_1375_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_21 ec62705_1375_1_16 ec62705_1375_1_81

@[reducible] noncomputable def ec62705_1375_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_102

@[reducible] noncomputable def ec62705_1375_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_105

@[reducible] noncomputable def ec62705_1375_1_109 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec62705_1375_1_39 (ec62705_1375_1_17 h) (ec62705_1375_1_95 q p)

@[reducible] noncomputable def ec62705_1375_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_108

@[reducible] noncomputable def ec62705_1375_1_111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec62705_1375_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec62705_1375_1_1 ec62705_1375_1_76 ec62705_1375_1_60

@[reducible] noncomputable def ec62705_1375_1_113 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1375_1_109 q p h)

@[reducible] noncomputable def ec62705_1375_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_110

@[reducible] noncomputable def ec62705_1375_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_114

@[reducible] noncomputable def ec62705_1375_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_116

@[reducible] noncomputable def ec62705_1375_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec62705_1375_1_27 ec62705_1375_1_111

@[reducible] noncomputable def ec62705_1375_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_40 ec62705_1375_1_13 ec62705_1375_1_104

@[reducible] noncomputable def ec62705_1375_1_135 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec62705_1375_1_97 q p) ec62705_1375_1_75

@[reducible] noncomputable def ec62705_1375_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec62705_1375_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec62705_1375_1_7 ec62705_1375_1_112 ec62705_1375_1_61

@[reducible] noncomputable def ec62705_1375_1_139 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1375_1_39 (ec62705_1375_1_97 q p) ec62705_1375_1_91

@[reducible] noncomputable def ec62705_1375_1_143 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_1375_1_139 q p)

@[reducible] noncomputable def ec62705_1375_1_148 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec62705_1375_1_139 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec62705_1375_1_152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec62705_1375_1_28 ec62705_1375_1_138

@[reducible] noncomputable def ec62705_1375_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_52 ec62705_1375_1_87 ec62705_1375_1_126

@[reducible] noncomputable def ec62705_1375_1_185 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec62705_1375_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec62705_1375_1_2 (ec62705_1375_1_97 q p) (ec62705_1375_1_148 q p)

@[reducible] noncomputable def ec62705_1375_1_188 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec62705_1375_1_22 (ec62705_1375_1_185 q p)

@[reducible] noncomputable def ec62705_1375_1_192 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_62 ec62705_1375_1_12 ec62705_1375_1_178

@[reducible] noncomputable def ec62705_1375_1_202 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_67 ec62705_1375_1_18 ec62705_1375_1_192

@[reducible] noncomputable def ec62705_1375_1_214 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_71) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_71 ec62705_1375_1_14 ec62705_1375_1_202

@[reducible] noncomputable def ec62705_1375_1_237 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_72) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_72 (ec62705_1375_1_113 q p h) ec62705_1375_1_214

@[reducible] noncomputable def ec62705_1375_1_245 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_74) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_74 (ec62705_1375_1_37 h) (ec62705_1375_1_237 q p h)

@[reducible] noncomputable def ec62705_1375_1_247 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_85) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_85 (ec62705_1375_1_100 q p) (ec62705_1375_1_245 q p h)

@[reducible] noncomputable def ec62705_1375_1_254 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_94) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_94 (ec62705_1375_1_98 q p) (ec62705_1375_1_247 q p h)

@[reducible] noncomputable def ec62705_1375_1_256 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_99) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_99 (ec62705_1375_1_88 q p) (ec62705_1375_1_254 q p h)

@[reducible] noncomputable def ec62705_1375_1_259 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_101) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_101 (ec62705_1375_1_89 q p) (ec62705_1375_1_256 q p h)

@[reducible] noncomputable def ec62705_1375_1_262 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_102) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_102 (ec62705_1375_1_23 q p) (ec62705_1375_1_259 q p h)

@[reducible] noncomputable def ec62705_1375_1_264 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_105) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_105 ec62705_1375_1_115 (ec62705_1375_1_262 q p h)

@[reducible] noncomputable def ec62705_1375_1_267 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_108) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_108 (ec62705_1375_1_47 q p) (ec62705_1375_1_264 q p h)

@[reducible] noncomputable def ec62705_1375_1_269 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_110) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_110 (ec62705_1375_1_82 q p) (ec62705_1375_1_267 q p h)

@[reducible] noncomputable def ec62705_1375_1_271 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_114) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_114 (ec62705_1375_1_143 q p) (ec62705_1375_1_269 q p h)

@[reducible] noncomputable def ec62705_1375_1_272 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec62705_1375_1_116) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec62705_1375_1_116 (ec62705_1375_1_96 q p) (ec62705_1375_1_271 q p h)

@[reducible] noncomputable def ec62705_1375_1_276 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51408) ec62705_1375_1_117 (ec62705_1375_1_272 q p h)

@[reducible] noncomputable def ec62705_1375_1_463 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec62705_1375_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1375_1_185 q p

@[reducible] noncomputable def ec62705_1375_1_466 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1375_1_188 q p

@[reducible] noncomputable def ec62705_1375_1_468 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1375_1_97 q p

@[reducible] noncomputable def ec62705_1375_1_469 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1375_1_139 q p

@[reducible] noncomputable def ec62705_1375_1_475 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec62705_1375_1_109 q p h

/-- Target before restricting to a band. -/
def potential (i : ℕ) (P : Plane) : ℝ :=
  p.c * i * p.psi (P 0 / i)

@[reducible] noncomputable def ec62705_2045_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec62705_2045_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec62705_2045_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec62705_2045_1_7 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p

@[reducible] noncomputable def ec62705_2045_1_9 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec62705_2045_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) (nat_lit 1)

@[reducible] noncomputable def ec62705_2045_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_10

@[reducible] noncomputable def ec62705_2045_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec62705_2045_1_6

@[reducible] noncomputable def ec62705_2045_1_24 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_9 q p)

@[reducible] noncomputable def ec62705_2045_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec62705_2045_1_2

@[reducible] noncomputable def ec62705_2045_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec62705_2045_1_3

@[reducible] noncomputable def ec62705_2045_1_40 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_2045_1_5 (ec62705_2045_1_7 q p)

@[reducible] noncomputable def ec62705_2045_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_21

@[reducible] noncomputable def ec62705_2045_1_49 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_40 q p)

@[reducible] noncomputable def ec62705_2045_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_48

@[reducible] noncomputable def ec62705_2045_1_56 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec62705_2045_1_17 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec62705_2045_1_61 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec62705_2045_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec62705_2045_1_62 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec62705_2045_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec62705_2045_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) (nat_lit 1) ec62705_2045_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1239632))

@[reducible] noncomputable def ec62705_2045_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_54

@[reducible] noncomputable def ec62705_2045_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_64

@[reducible] noncomputable def ec62705_2045_1_71 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_2045_1_66 (ec62705_2045_1_9 q p)

@[reducible] noncomputable def ec62705_2045_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_69

@[reducible] noncomputable def ec62705_2045_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_72

@[reducible] noncomputable def ec62705_2045_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_73

@[reducible] noncomputable def ec62705_2045_1_81 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_2045_1_71 q p ec62705_2045_1_22

@[reducible] noncomputable def ec62705_2045_1_82 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_2045_1_71 q p ec62705_2045_1_25

@[reducible] noncomputable def ec62705_2045_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_79

@[reducible] noncomputable def ec62705_2045_1_87 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_81 q p)

@[reducible] noncomputable def ec62705_2045_1_88 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_82 q p)

@[reducible] noncomputable def ec62705_2045_1_89 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @Inv.inv Real Real.instInv (ec62705_2045_1_82 q p)

@[reducible] noncomputable def ec62705_2045_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_83

@[reducible] noncomputable def ec62705_2045_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_90

@[reducible] noncomputable def ec62705_2045_1_92 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_89 q p)

@[reducible] noncomputable def ec62705_2045_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_91

@[reducible] noncomputable def ec62705_2045_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_93

@[reducible] noncomputable def ec62705_2045_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_95

@[reducible] noncomputable def ec62705_2045_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_98

@[reducible] noncomputable def ec62705_2045_1_102 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_43 (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)

@[reducible] noncomputable def ec62705_2045_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_101

@[reducible] noncomputable def ec62705_2045_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec62705_2045_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec62705_2045_1_6 ec62705_2045_1_76 ec62705_2045_1_61

@[reducible] noncomputable def ec62705_2045_1_106 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_102 q p i)

@[reducible] noncomputable def ec62705_2045_1_107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_10 ec62705_2045_1_85 ec62705_2045_1_63

@[reducible] noncomputable def ec62705_2045_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_103

@[reducible] noncomputable def ec62705_2045_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_108

@[reducible] noncomputable def ec62705_2045_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110

@[reducible] noncomputable def ec62705_2045_1_117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec62705_2045_1_23 ec62705_2045_1_104

@[reducible] noncomputable def ec62705_2045_1_123 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec62705_2045_1_2) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec62705_2045_1_2 (ec62705_2045_1_97 q) (ec62705_2045_1_56 q)

@[reducible] noncomputable def ec62705_2045_1_127 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_43 (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q)

@[reducible] noncomputable def ec62705_2045_1_131 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_127 q p i)

@[reducible] noncomputable def ec62705_2045_1_141 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec62705_2045_1_26 (ec62705_2045_1_123 q)

@[reducible] noncomputable def ec62705_2045_1_142 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec62705_2045_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec62705_2045_1_3 ec62705_2045_1_105 ec62705_2045_1_62

@[reducible] noncomputable def ec62705_2045_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec62705_2045_1_27 ec62705_2045_1_142

@[reducible] noncomputable def ec62705_2045_1_161 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_21) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_21 (ec62705_2045_1_87 q p) ec62705_2045_1_107

@[reducible] noncomputable def ec62705_2045_1_179 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_48) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_48 (ec62705_2045_1_24 q p) (ec62705_2045_1_161 q p)

@[reducible] noncomputable def ec62705_2045_1_208 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_54 (ec62705_2045_1_131 q p i) (ec62705_2045_1_179 q p)

@[reducible] noncomputable def ec62705_2045_1_222 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_64 (ec62705_2045_1_106 q p i) (ec62705_2045_1_208 q p i)

@[reducible] noncomputable def ec62705_2045_1_225 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_69) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_69 (ec62705_2045_1_34 q) (ec62705_2045_1_222 q p i)

@[reducible] noncomputable def ec62705_2045_1_233 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_72) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_72 (ec62705_2045_1_92 q p) (ec62705_2045_1_225 q p i)

@[reducible] noncomputable def ec62705_2045_1_235 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_73) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_73 (ec62705_2045_1_31 i) (ec62705_2045_1_233 q p i)

@[reducible] noncomputable def ec62705_2045_1_238 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_79) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_79 (ec62705_2045_1_88 q p) (ec62705_2045_1_235 q p i)

@[reducible] noncomputable def ec62705_2045_1_242 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_83) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_83 ec62705_2045_1_109 (ec62705_2045_1_238 q p i)

@[reducible] noncomputable def ec62705_2045_1_244 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_90) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_90 (ec62705_2045_1_49 q p) (ec62705_2045_1_242 q p i)

@[reducible] noncomputable def ec62705_2045_1_246 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_91) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_91 (ec62705_2045_1_100 q) (ec62705_2045_1_244 q p i)

@[reducible] noncomputable def ec62705_2045_1_247 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_93) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_93 ec62705_2045_1_18 (ec62705_2045_1_246 q p i)

@[reducible] noncomputable def ec62705_2045_1_248 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_95) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_95 ec62705_2045_1_19 (ec62705_2045_1_247 q p i)

@[reducible] noncomputable def ec62705_2045_1_250 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_98) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_98 ec62705_2045_1_12 (ec62705_2045_1_248 q p i)

@[reducible] noncomputable def ec62705_2045_1_251 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_101) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_101 ec62705_2045_1_14 (ec62705_2045_1_250 q p i)

@[reducible] noncomputable def ec62705_2045_1_252 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_103) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_103 ec62705_2045_1_15 (ec62705_2045_1_251 q p i)

@[reducible] noncomputable def ec62705_2045_1_254 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) ec62705_2045_1_108) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) ec62705_2045_1_108 ec62705_2045_1_13 (ec62705_2045_1_252 q p i)

@[reducible] noncomputable def ec62705_2045_1_259 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)

@[reducible] noncomputable def ec62705_2045_1_425 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_2045_1_81 q p

@[reducible] noncomputable def ec62705_2045_1_426 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_127 q p i

@[reducible] noncomputable def ec62705_2045_1_429 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_102 q p i

@[reducible] noncomputable def ec62705_3523_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) (nat_lit 1)

theorem ec62705_3523_1_1 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

@[reducible] noncomputable def ec62705_3523_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec62705_3523_1_6 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec62705_3523_1_13 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_3523_1_6 q p)

@[reducible] noncomputable def ec62705_3523_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec62705_3523_1_5

@[reducible] noncomputable def ec62705_3523_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_0

@[reducible] noncomputable def ec62705_3523_1_19 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_3523_1_15

@[reducible] noncomputable def ec62705_3523_1_20 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_3523_1_15

@[reducible] noncomputable def ec62705_3523_1_22 :
    Nat :=
  ec62705_3523_1_19 (nat_lit 1)

@[reducible] noncomputable def ec62705_3523_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_17

@[reducible] noncomputable def ec62705_3523_1_24 :
    Nat :=
  ec62705_3523_1_20 (nat_lit 1)

@[reducible] noncomputable def ec62705_3523_1_25 :
    Nat :=
  ec62705_3523_1_19 ec62705_3523_1_5

@[reducible] noncomputable def ec62705_3523_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_23

@[reducible] noncomputable def ec62705_3523_1_27 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_3523_1_22

@[reducible] noncomputable def ec62705_3523_1_28 :
    Nat :=
  Nat.mul (nat_lit 10000) ec62705_3523_1_24

@[reducible] noncomputable def ec62705_3523_1_29 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec62705_3523_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec62705_3523_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_26

@[reducible] noncomputable def ec62705_3523_1_31 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) (nat_lit 1) ec62705_3523_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7473392))

@[reducible] noncomputable def ec62705_3523_1_33 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec62705_3523_1_27

@[reducible] noncomputable def ec62705_3523_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_30

@[reducible] noncomputable def ec62705_3523_1_36 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_32 (ec62705_3523_1_6 q p)

@[reducible] noncomputable def ec62705_3523_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_34

@[reducible] noncomputable def ec62705_3523_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_37

@[reducible] noncomputable def ec62705_3523_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_38

@[reducible] noncomputable def ec62705_3523_1_41 :
    Nat :=
  Nat.add ec62705_3523_1_28 ec62705_3523_1_25

@[reducible] noncomputable def ec62705_3523_1_42 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_36 q p ec62705_3523_1_12

@[reducible] noncomputable def ec62705_3523_1_43 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_36 q p ec62705_3523_1_14

@[reducible] noncomputable def ec62705_3523_1_44 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_36 q p ec62705_3523_1_16

@[reducible] noncomputable def ec62705_3523_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_39

@[reducible] noncomputable def ec62705_3523_1_47 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_3523_1_42 q p)

@[reducible] noncomputable def ec62705_3523_1_48 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_3523_1_44 q p)

@[reducible] noncomputable def ec62705_3523_1_49 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_3523_1_43 q p)

@[reducible] noncomputable def ec62705_3523_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_45

@[reducible] noncomputable def ec62705_3523_1_51 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @Inv.inv Real Real.instInv (ec62705_3523_1_44 q p)

@[reducible] noncomputable def ec62705_3523_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_50

@[reducible] noncomputable def ec62705_3523_1_53 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_3523_1_51 q p)

@[reducible] noncomputable def ec62705_3523_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_52

@[reducible] noncomputable def ec62705_3523_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_3523_1_54

@[reducible] noncomputable def ec62705_3523_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_3523_1_54

@[reducible] noncomputable def ec62705_3523_1_58 :
    Nat :=
  ec62705_3523_1_56 (nat_lit 1)

@[reducible] noncomputable def ec62705_3523_1_59 :
    Nat :=
  ec62705_3523_1_55 (nat_lit 1)

@[reducible] noncomputable def ec62705_3523_1_60 :
    Nat :=
  ec62705_3523_1_56 ec62705_3523_1_0

@[reducible] noncomputable def ec62705_3523_1_61 :
    Nat :=
  ec62705_3523_1_55 ec62705_3523_1_0

@[reducible] noncomputable def ec62705_3523_1_62 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_3523_1_59

@[reducible] noncomputable def ec62705_3523_1_63 :
    Nat :=
  ec62705_3523_1_55 ec62705_3523_1_17

@[reducible] noncomputable def ec62705_3523_1_64 :
    Nat :=
  Nat.mul (nat_lit 594) ec62705_3523_1_60

@[reducible] noncomputable def ec62705_3523_1_65 :
    Nat :=
  ec62705_3523_1_56 ec62705_3523_1_17

@[reducible] noncomputable def ec62705_3523_1_66 :
    Nat :=
  ec62705_3523_1_2 ec62705_3523_1_62

@[reducible] noncomputable def ec62705_3523_1_67 :
    Nat :=
  ec62705_3523_1_55 ec62705_3523_1_23

@[reducible] noncomputable def ec62705_3523_1_68 :
    Nat :=
  ec62705_3523_1_56 ec62705_3523_1_23

@[reducible] noncomputable def ec62705_3523_1_70 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_3523_1_67

@[reducible] noncomputable def ec62705_3523_1_71 :
    Nat :=
  Nat.mul (nat_lit 6000) ec62705_3523_1_68

@[reducible] noncomputable def ec62705_3523_1_72 :
    Nat :=
  ec62705_3523_1_56 ec62705_3523_1_26

@[reducible] noncomputable def ec62705_3523_1_73 :
    Nat :=
  ec62705_3523_1_55 ec62705_3523_1_26

@[reducible] noncomputable def ec62705_3523_1_74 :
    Nat :=
  Nat.mul (nat_lit 60) ec62705_3523_1_68

@[reducible] noncomputable def ec62705_3523_1_75 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) ec62705_3523_1_0 ec62705_3523_1_46 ec62705_3523_1_31

@[reducible] noncomputable def ec62705_3523_1_77 :
    Nat :=
  ec62705_3523_1_56 ec62705_3523_1_30

@[reducible] noncomputable def ec62705_3523_1_78 :
    Nat :=
  ec62705_3523_1_55 ec62705_3523_1_30

@[reducible] noncomputable def ec62705_3523_1_79 :
    Nat :=
  ec62705_3523_1_56 ec62705_3523_1_34

@[reducible] noncomputable def ec62705_3523_1_80 :
    Nat :=
  ec62705_3523_1_55 ec62705_3523_1_34

@[reducible] noncomputable def ec62705_3523_1_81 :
    Nat :=
  ec62705_3523_1_56 ec62705_3523_1_37

@[reducible] noncomputable def ec62705_3523_1_82 :
    Nat :=
  ec62705_3523_1_55 ec62705_3523_1_37

@[reducible] noncomputable def ec62705_3523_1_83 :
    Nat :=
  ec62705_3523_1_55 ec62705_3523_1_38

@[reducible] noncomputable def ec62705_3523_1_84 :
    Nat :=
  ec62705_3523_1_56 ec62705_3523_1_38

@[reducible] noncomputable def ec62705_3523_1_85 :
    Nat :=
  ec62705_3523_1_55 ec62705_3523_1_39

@[reducible] noncomputable def ec62705_3523_1_86 :
    Nat :=
  ec62705_3523_1_56 ec62705_3523_1_39

@[reducible] noncomputable def ec62705_3523_1_87 :
    Nat :=
  ec62705_3523_1_55 ec62705_3523_1_45

@[reducible] noncomputable def ec62705_3523_1_88 :
    Nat :=
  ec62705_3523_1_56 ec62705_3523_1_45

@[reducible] noncomputable def ec62705_3523_1_89 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_3523_1_51 q p) (ec62705_3523_1_43 q p)

@[reducible] noncomputable def ec62705_3523_1_90 :
    Nat :=
  ec62705_3523_1_56 ec62705_3523_1_50

@[reducible] noncomputable def ec62705_3523_1_91 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_3523_1_88

@[reducible] noncomputable def ec62705_3523_1_92 :
    Nat :=
  ec62705_3523_1_55 ec62705_3523_1_50

@[reducible] noncomputable def ec62705_3523_1_93 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec62705_3523_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec62705_3523_1_5 ec62705_3523_1_69 ec62705_3523_1_29

@[reducible] noncomputable def ec62705_3523_1_94 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_3523_1_89 q p)

@[reducible] noncomputable def ec62705_3523_1_95 :
    Nat :=
  ec62705_3523_1_55 ec62705_3523_1_52

@[reducible] noncomputable def ec62705_3523_1_96 :
    Nat :=
  ec62705_3523_1_56 ec62705_3523_1_52

@[reducible] noncomputable def ec62705_3523_1_97 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_3523_1_96

@[reducible] noncomputable def ec62705_3523_1_98 :
    Nat :=
  Nat.mul (nat_lit 256) ec62705_3523_1_95

theorem ec62705_3523_1_99 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec62705_3523_1_15 ec62705_3523_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec62705_3523_1_15 ec62705_3523_1_93) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_3523_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec62705_3523_1_15 ec62705_3523_1_93

@[reducible] noncomputable def ec62705_3523_1_100 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec62705_3523_1_15 ec62705_3523_1_93

theorem ec62705_3523_1_101 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec62705_3523_1_15 ec62705_3523_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec62705_3523_1_15 ec62705_3523_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_3523_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec62705_3523_1_15 ec62705_3523_1_93

theorem ec62705_3523_1_102 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec62705_3523_1_15 ec62705_3523_1_93 ec62705_3523_1_15 ec62705_3523_1_93 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec62705_3523_1_15 ec62705_3523_1_93

@[reducible] noncomputable def ec62705_3523_1_103 :
    Nat :=
  Nat.add ec62705_3523_1_58 ec62705_3523_1_61

@[reducible] noncomputable def ec62705_3523_1_104 :
    Nat :=
  ec62705_3523_1_2 ec62705_3523_1_103

@[reducible] noncomputable def ec62705_3523_1_105 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_17) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) ec62705_3523_1_17 (ec62705_3523_1_47 q p) ec62705_3523_1_75

@[reducible] noncomputable def ec62705_3523_1_106 :
    Nat :=
  Nat.add ec62705_3523_1_71 ec62705_3523_1_63

@[reducible] noncomputable def ec62705_3523_1_107 :
    Nat :=
  Nat.add ec62705_3523_1_65 ec62705_3523_1_73

@[reducible] noncomputable def ec62705_3523_1_108 :
    Nat :=
  ec62705_3523_1_3 ec62705_3523_1_107

@[reducible] noncomputable def ec62705_3523_1_109 :
    Nat :=
  ec62705_3523_1_3 ec62705_3523_1_106

@[reducible] noncomputable def ec62705_3523_1_110 :
    Nat :=
  Nat.add ec62705_3523_1_79 ec62705_3523_1_70

@[reducible] noncomputable def ec62705_3523_1_111 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_23) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) ec62705_3523_1_23 (ec62705_3523_1_13 q p) (ec62705_3523_1_105 q p)

@[reducible] noncomputable def ec62705_3523_1_112 :
    Nat :=
  Nat.add ec62705_3523_1_60 ec62705_3523_1_87

@[reducible] noncomputable def ec62705_3523_1_113 :
    Nat :=
  Nat.add ec62705_3523_1_74 ec62705_3523_1_82

@[reducible] noncomputable def ec62705_3523_1_114 :
    Nat :=
  Nat.add ec62705_3523_1_84 ec62705_3523_1_67

@[reducible] noncomputable def ec62705_3523_1_115 :
    Nat :=
  Nat.add ec62705_3523_1_78 ec62705_3523_1_80

@[reducible] noncomputable def ec62705_3523_1_116 :
    Nat :=
  ec62705_3523_1_3 ec62705_3523_1_110

@[reducible] noncomputable def ec62705_3523_1_117 :
    Nat :=
  Nat.add ec62705_3523_1_77 ec62705_3523_1_81

@[reducible] noncomputable def ec62705_3523_1_118 :
    Nat :=
  ec62705_3523_1_3 ec62705_3523_1_113

@[reducible] noncomputable def ec62705_3523_1_119 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 193791)) ec62705_3523_1_112

@[reducible] noncomputable def ec62705_3523_1_120 :
    Nat :=
  ec62705_3523_1_4 ec62705_3523_1_114

@[reducible] noncomputable def ec62705_3523_1_121 :
    Nat :=
  ec62705_3523_1_3 ec62705_3523_1_117

@[reducible] noncomputable def ec62705_3523_1_122 :
    Nat :=
  Nat.add ec62705_3523_1_64 ec62705_3523_1_98

@[reducible] noncomputable def ec62705_3523_1_123 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 756)) ec62705_3523_1_122

@[reducible] noncomputable def ec62705_3523_1_124 :
    Nat :=
  Nat.add ec62705_3523_1_86 ec62705_3523_1_83

@[reducible] noncomputable def ec62705_3523_1_125 :
    Nat :=
  ec62705_3523_1_4 ec62705_3523_1_124

@[reducible] noncomputable def ec62705_3523_1_126 :
    Nat :=
  Nat.add ec62705_3523_1_66 ec62705_3523_1_104

@[reducible] noncomputable def ec62705_3523_1_127 :
    Nat :=
  Nat.add ec62705_3523_1_91 ec62705_3523_1_90

@[reducible] noncomputable def ec62705_3523_1_128 :
    Nat :=
  Nat.add ec62705_3523_1_97 ec62705_3523_1_92

@[reducible] noncomputable def ec62705_3523_1_129 :
    Nat :=
  ec62705_3523_1_4 ec62705_3523_1_128

@[reducible] noncomputable def ec62705_3523_1_130 :
    Nat :=
  Nat.add ec62705_3523_1_72 ec62705_3523_1_115

@[reducible] noncomputable def ec62705_3523_1_131 :
    Nat :=
  ec62705_3523_1_3 ec62705_3523_1_130

@[reducible] noncomputable def ec62705_3523_1_132 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_26) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) ec62705_3523_1_26 (ec62705_3523_1_94 q p) (ec62705_3523_1_111 q p)

@[reducible] noncomputable def ec62705_3523_1_133 :
    Nat :=
  Nat.add ec62705_3523_1_127 ec62705_3523_1_85

@[reducible] noncomputable def ec62705_3523_1_134 :
    Nat :=
  ec62705_3523_1_4 ec62705_3523_1_133

@[reducible] noncomputable def ec62705_3523_1_135 :
    Nat :=
  Nat.add ec62705_3523_1_109 ec62705_3523_1_121

@[reducible] noncomputable def ec62705_3523_1_136 :
    Nat :=
  Nat.add ec62705_3523_1_116 ec62705_3523_1_118

theorem ec62705_3523_1_137 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec62705_3523_1_15 ec62705_3523_1_93 ec62705_3523_1_5 ec62705_3523_1_29 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec62705_3523_1_15 ec62705_3523_1_93 ec62705_3523_1_5 ec62705_3523_1_69 ec62705_3523_1_29 ec62705_3523_1_102

@[reducible] noncomputable def ec62705_3523_1_138 :
    Nat :=
  Nat.add ec62705_3523_1_108 ec62705_3523_1_126

@[reducible] noncomputable def ec62705_3523_1_139 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_30) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) ec62705_3523_1_30 (ec62705_3523_1_53 q p) (ec62705_3523_1_132 q p)

@[reducible] noncomputable def ec62705_3523_1_140 :
    Nat :=
  Nat.add ec62705_3523_1_129 ec62705_3523_1_123

@[reducible] noncomputable def ec62705_3523_1_141 :
    Nat :=
  Nat.add ec62705_3523_1_120 ec62705_3523_1_131

@[reducible] noncomputable def ec62705_3523_1_142 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_34) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) ec62705_3523_1_34 (ec62705_3523_1_49 q p) (ec62705_3523_1_139 q p)

@[reducible] noncomputable def ec62705_3523_1_143 :
    Nat :=
  Nat.add ec62705_3523_1_134 ec62705_3523_1_119

@[reducible] noncomputable def ec62705_3523_1_144 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) ec62705_3523_1_37 (ec62705_3523_1_48 q p) (ec62705_3523_1_142 q p)

@[reducible] noncomputable def ec62705_3523_1_145 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) ec62705_3523_1_38 ec62705_3523_1_76 (ec62705_3523_1_144 q p)

@[reducible] noncomputable def ec62705_3523_1_146 :
    Nat :=
  Nat.add ec62705_3523_1_135 ec62705_3523_1_136

@[reducible] noncomputable def ec62705_3523_1_147 :
    Nat :=
  Nat.add ec62705_3523_1_125 ec62705_3523_1_143

@[reducible] noncomputable def ec62705_3523_1_148 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) ec62705_3523_1_39 ec62705_3523_1_8 (ec62705_3523_1_145 q p)

@[reducible] noncomputable def ec62705_3523_1_149 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_45) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) ec62705_3523_1_45 ec62705_3523_1_9 (ec62705_3523_1_148 q p)

@[reducible] noncomputable def ec62705_3523_1_150 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_50) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) ec62705_3523_1_50 ec62705_3523_1_7 (ec62705_3523_1_149 q p)

@[reducible] noncomputable def ec62705_3523_1_151 :
    Nat :=
  Nat.add ec62705_3523_1_140 ec62705_3523_1_141

@[reducible] noncomputable def ec62705_3523_1_152 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) ec62705_3523_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) ec62705_3523_1_52 ec62705_3523_1_10 (ec62705_3523_1_150 q p)

@[reducible] noncomputable def ec62705_3523_1_153 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p)

theorem ec62705_3523_1_154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_3523_1_54 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p)

theorem ec62705_3523_1_155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p)

theorem ec62705_3523_1_156 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7473392) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7473392) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7473392) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_3523_1_54 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p)

theorem ec62705_3523_1_157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) ec62705_3523_1_54 (ec62705_3523_1_152 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p)

theorem ec62705_3523_1_159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_3523_1_153 q p)

theorem ec62705_3523_1_160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_3523_1_153 q p)

theorem ec62705_3523_1_162 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec62705_3523_1_153 q p)

@[reducible] noncomputable def ec62705_3523_1_167 :
    Nat :=
  Nat.add ec62705_3523_1_138 ec62705_3523_1_146

@[reducible] noncomputable def ec62705_3523_1_168 :
    Nat :=
  Nat.add ec62705_3523_1_147 ec62705_3523_1_151

theorem ec62705_3523_1_169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) ec62705_3523_1_52 (ec62705_3523_1_150 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_155 q p ec62705_3523_1_52 ec62705_3523_1_10 (ec62705_3523_1_150 q p) (ec62705_3523_1_157 q p)

theorem ec62705_3523_1_170 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_3523_1_69 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec62705_3523_1_15 ec62705_3523_1_93 (Nat.add ec62705_3523_1_33 ec62705_3523_1_41) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_3523_1_69 (nat_lit 0) (ec62705_3523_1_20 ec62705_3523_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec62705_3523_1_100) (ec62705_3523_1_101 ec62705_3523_1_5 ec62705_3523_1_69 ec62705_3523_1_29 ec62705_3523_1_102) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec62705_3523_1_100 ec62705_3523_1_33 ec62705_3523_1_41 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec62705_3523_1_100 ec62705_3523_1_27 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec62705_3523_1_100 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_3523_1_21 (nat_lit 0) ec62705_3523_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec62705_3523_1_100) (ec62705_3523_1_99 (nat_lit 1) ec62705_3523_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec62705_3523_1_137) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec62705_3523_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec62705_3523_1_21) ec62705_3523_1_69 ec62705_3523_1_28 ec62705_3523_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec62705_3523_1_100 ec62705_3523_1_21 ec62705_3523_1_24 (nat_lit 10000) (ec62705_3523_1_101 (nat_lit 1) ec62705_3523_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec62705_3523_1_137)) (ec62705_3523_1_99 ec62705_3523_1_5 ec62705_3523_1_69 ec62705_3523_1_29 ec62705_3523_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec62705_3523_1_69 ec62705_3523_1_21 Bool.false (nat_lit 10000) (nat_lit 0) ec62705_3523_1_57)))

theorem ec62705_3523_1_171 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) ec62705_3523_1_50 (ec62705_3523_1_149 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_155 q p ec62705_3523_1_50 ec62705_3523_1_7 (ec62705_3523_1_149 q p) (ec62705_3523_1_169 q p)

theorem ec62705_3523_1_172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) ec62705_3523_1_45 (ec62705_3523_1_148 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_155 q p ec62705_3523_1_45 ec62705_3523_1_9 (ec62705_3523_1_148 q p) (ec62705_3523_1_171 q p)

theorem ec62705_3523_1_173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) ec62705_3523_1_39 (ec62705_3523_1_145 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_155 q p ec62705_3523_1_39 ec62705_3523_1_8 (ec62705_3523_1_145 q p) (ec62705_3523_1_172 q p)

theorem ec62705_3523_1_174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) ec62705_3523_1_38 (ec62705_3523_1_144 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_155 q p ec62705_3523_1_38 ec62705_3523_1_76 (ec62705_3523_1_144 q p) (ec62705_3523_1_173 q p)

theorem ec62705_3523_1_175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) ec62705_3523_1_37 (ec62705_3523_1_142 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_155 q p ec62705_3523_1_37 (ec62705_3523_1_48 q p) (ec62705_3523_1_142 q p) (ec62705_3523_1_174 q p)

theorem ec62705_3523_1_176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) ec62705_3523_1_34 (ec62705_3523_1_139 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_155 q p ec62705_3523_1_34 (ec62705_3523_1_49 q p) (ec62705_3523_1_139 q p) (ec62705_3523_1_175 q p)

theorem ec62705_3523_1_177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) ec62705_3523_1_30 (ec62705_3523_1_132 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_155 q p ec62705_3523_1_30 (ec62705_3523_1_53 q p) (ec62705_3523_1_132 q p) (ec62705_3523_1_176 q p)

theorem ec62705_3523_1_178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) ec62705_3523_1_26 (ec62705_3523_1_111 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_155 q p ec62705_3523_1_26 (ec62705_3523_1_94 q p) (ec62705_3523_1_111 q p) (ec62705_3523_1_177 q p)

theorem ec62705_3523_1_180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p)) (ec62705_3523_1_13 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_3523_1_54 ec62705_3523_1_23) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_156 q p ec62705_3523_1_23 (ec62705_3523_1_13 q p) (ec62705_3523_1_105 q p) (ec62705_3523_1_178 q p)

theorem ec62705_3523_1_202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec62705_3523_1_76 (ec62705_3523_1_13 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_84 ec62705_3523_1_67) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_162 q p ec62705_3523_1_76 (ec62705_3523_1_13 q p) ec62705_3523_1_84 ec62705_3523_1_67 (ec62705_3523_1_154 q p ec62705_3523_1_38 ec62705_3523_1_76 (ec62705_3523_1_144 q p) (ec62705_3523_1_173 q p)) (ec62705_3523_1_180 q p)

theorem ec62705_3523_1_207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_84 ec62705_3523_1_67) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_202 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec62705_3523_1_69 (ec62705_3523_1_6 q p) (ec62705_3523_1_1 q p) ec62705_3523_1_170)

theorem ec62705_3523_1_211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.mul (Nat.succ (nat_lit 48447)) ec62705_3523_1_114) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_160 q p ec62705_3523_1_114 Bool.false (nat_lit 48447) (ec62705_3523_1_207 q p)

@[reducible] noncomputable def ec62705_3523_1_235 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_42 q p

@[reducible] noncomputable def ec62705_3523_1_236 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_89 q p

@[reducible] noncomputable def ec62705_3523_1_238 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_6 q p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Tagged
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tags on regions in the plane

To propagate tags in the pulse circuit we want to reuse *the same*
induction and geometry as in probe-depth and knowledge propagation.
This means we want a calculus for regions of the **plane**, even
though tags are needed for momenta in the compactification.

We define `Tagged A i x U` for an arbitrary region `U` in the plane.
For regions described by linear constraints we can recover statements
in terms of the compactification; `Tracks U u` relates membership
in `U` to a test `u` on a (compactified) momentum `P`, via eventual
agreement along the rigid approximation filter converging to `P`.

* `Tracks.tagged_iff`: `Tagged A i x U` then means precisely passing the tag
  on all (compactified) momenta satisfying `u`.
* `Tagged.mul`: a product rule to show `Tagged A ...` on such a region.
  All the required geometric checks are in the plane. This works
  because rigid approximation respects *simultaneous* realizability
  in the plane of a momentum-addition triple.
* `Window.tracks_band`: a band has a test `u` as above, given by
  the same inequalities on the now extended horizontal coordinate.

For background on rigid approximation, see `Clock.Geometry.Rigid`.
-/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open Filter Set
open OAI.NumberTheory.Transcendence.Tensor

variable {k : Type} [Field k] {m : ℕ}

/-- Pass tag `i` at every momentum where `U` occurs frequently
along rigid approximation. -/
def Tagged (A : SpectralAlgebra k m) (i : ℕ) (x : A) (U : Set Plane) : Prop :=
  ∀ P : Momentum, ∀ᶠ p in P.rigid, p ∈ U → A.Pass i x P

/-- Rigid-approximation compatibility of a region and a test. -/
def Tracks (U : Set Plane) (u : Momentum → Prop) : Prop :=
  ∀ P : Momentum, ∀ᶠ p in P.rigid, p ∈ U ↔ u P

variable {A : SpectralAlgebra k m} {i j : ℕ} {x y : A} {U V W : Set Plane} {u v : Momentum → Prop}

lemma Tracks.of_stable (hu : Momentum.Stable u)
    (h : ∀ p, p ∈ U ↔ u (Momentum.of p)) : Tracks U u :=
  fun P => (hu P).mono fun p hp => (h p).trans hp

lemma Tracks.inter (hu : Tracks U u) (hv : Tracks V v) :
    Tracks (U ∩ V) (fun P => u P ∧ v P) :=
  fun P => ((hu P).and (hv P)).mono fun _ hp => and_congr hp.1 hp.2

lemma Tracks.tagged_iff (h : Tracks U u) :
    Tagged A i x U ↔ ∀ P, u P → A.Pass i x P := by
  constructor
  · intro ht P hu
    obtain ⟨_, hp, hp'⟩ := ((h P).and (ht P)).exists
    exact hp' (hp.mpr hu)
  · intro ht P
    exact (h P).mono fun _ hp hmem => ht P (hp.mp hmem)

lemma Tagged.subset (h : Tagged A i x U) (hv : V ⊆ U) :
    Tagged A i x V :=
  fun P => (h P).mono fun _ hp hmem => hp (hv hmem)

lemma Tagged.union (h : Tagged A i x U) (h' : Tagged A i x V) :
    Tagged A i x (U ∪ V) :=
  fun P => ((h P).and (h' P)).mono fun _ hp hmem => Or.elim hmem hp.1 hp.2

/-- A recipe to reach the joint tag of a product on a target `W` away from the origin:
use a tag of each operand, known respectively on `U` and `V`. If the operand tags
are at the cutoff outside `X` and `Y` respectively, only decompositions with momenta
in `X` and `Y` need to be treated. -/
lemma Tagged.mul {X Y : Set Plane} {w : Momentum → Prop}
    (hx : Tagged A i x U) (hy : Tagged A j y V)
    (hx' : Tagged A m x Xᶜ) (hy' : Tagged A m y Yᶜ)
    (hw : Tracks W w) (hne : (0 : Plane) ∉ W)
    (hgeom : ∀ p q : Plane, p + q ∈ W → p ∈ X → q ∈ Y → p ∈ U ∧ q ∈ V) :
    Tagged A (i + j) (x * y) W := by
  rw [hw.tagged_iff]
  intro P hp hfail
  obtain ⟨Px, Py, a, b, hadd, ha, hb, _, _, hab⟩ := A.product hfail
  have hwP := (hw P).mono fun _ h => h.mpr hp
  have hn : Px ≠ 0 ∨ Py ≠ 0 := by
    by_contra! h
    rw [h.1, h.2, Momentum.sumsTo_zero_right] at hadd
    rw [hadd, ← Momentum.of_zero, Momentum.rigid_of, eventually_pure] at hwP
    exact hne hwP
  -- Realize with simultaneous implications giving cutoff tags
  -- outside X,Y and target tags on U,V.
  obtain ⟨p, q, ⟨hX, hU⟩, ⟨hY, hV⟩, hW⟩ :=
    hadd.realize ((hx' Px).and (hx Px)) ((hy' Py).and (hy Py)) hwP
  obtain ⟨hp', hq'⟩ := hgeom p q hW
    (of_not_not fun h => hX h (A.spec_subset_last _ ha))
    (of_not_not fun h => hY h (A.spec_subset_last _ hb))
  -- The factor tags have to fit in budgets a,b.
  have hi : i ≤ a := le_of_not_gt fun h => hU hp' (A.spec_mono h ha)
  have hj : j ≤ b := le_of_not_gt fun h => hV hq' (A.spec_mono h hb)
  exact (add_le_add hi hj).not_gt (hab hn)

lemma Window.tracks_band {q : ℕ} {p : Params q} (w : Window p)
    {i : ℕ} (hi : 0 < i) (h : ℕ) :
    Tracks (w.band i h) (fun P => ∃ s : ℝ, P.s = s ∧ s / i ∈ w.trims h) := by
  let L := (w.left + h * (p.B ^ 8)⁻¹) * i
  let R := (w.right - h * (p.B ^ 8)⁻¹) * i
  have hreal (s : ℝ) :
      s / i ∈ w.trims h ↔ ((L : EReal) ≤ s ∧ (s : EReal) ≤ R) := by
    simp only [EReal.coe_le_coe_iff]
    exact and_congr (le_div_iff₀ (by positivity)) (div_le_iff₀ (by positivity))
  intro P
  filter_upwards [Momentum.stableObs_s.ge L P, Momentum.stableObs_s.le R P] with z hl hr
  change ((L : EReal) ≤ (Momentum.of z).s ↔ _) at hl
  change ((Momentum.of z).s ≤ (R : EReal) ↔ _) at hr
  change z 0 / i ∈ w.trims h ↔ _
  rw [hreal, ← Momentum.of_s, hl, hr]
  constructor
  · rintro ⟨hl, hr⟩
    have e : (P.s.toReal : EReal) = P.s :=
      EReal.coe_toReal
        (lt_of_le_of_lt hr (EReal.coe_lt_top _)).ne
        (lt_of_lt_of_le (EReal.bot_lt_coe _) hl).ne'
    exact ⟨_, e.symm, (hreal _).mpr (e.symm ▸ ⟨hl, hr⟩)⟩
  · rintro ⟨s, hs, hb⟩
    rw [hs]
    exact (hreal s).mp hb

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Localize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Localize a high seed's first factors

Re-split each distinct shared first factor, separately in each lane.
For estimates we can simply fix a sufficiently large, polynomial, fan
parameter; the width after this step only has to be polylog in multiplicity
(note we don't change the observable, whose width must remain polylog
in **precision**).
-/

noncomputable section

/-!
## Fan for re-splitting a seed's first packet

Its middle bin isolates the open sector containing the original angle.
This serves the same purpose as the fan in "Localizing the bits" (line 8317);
the two sector cuts suffice since we also cut first along the vertical.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector

open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Fan with one middle sector. -/
def fan (I : ClockSector) : Fan 1 where
  x := EuclideanSpace.single 0 1
  y := EuclideanSpace.single 1 1
  x_ne_zero := by
    intro h
    simpa using congrArg (fun p : Plane ↦ p 0) h
  diff_ne r := by
    intro h
    simpa using congrArg (fun p : Plane ↦ p 1) h
  cut := ![I.lo, I.hi]
  mono i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [I.sep.le]

end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector

/-!
## Separating anchor and output

Purely planar obstruction to a contribution from the discard pieces when re-splitting a
seed's bit packet, as in the argument immediately after (a:bitanchor). We measure separation
by a multiple of the linear functional `Iy.lo * s - r`, avoiding slope division in the
addition step.
-/

/-!
## Re-splitting preserves the seed's geometric payload

The localized first factor uses only the middle piece. This is safe because the product
of any discarded piece with the anchor has spectrum missing all endpoints, by separation
(`pass_mul_y`). Cf. (a:bitanchor).
-/

/-!
## Precision for re-splitting

Numerical bounds used to strengthen a high seed's wall.
-/

/-! ## Production of localized seeds -/
end
end


