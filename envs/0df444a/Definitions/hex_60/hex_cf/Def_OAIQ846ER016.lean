-- Prove2me | Definitions.hex_60.hex_cf.Def_OAIQ846ER016
-- name    : OAIQ846ER016
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:56:27.218654+00:00
-- url     : https://prove2.me/theorems/60cf2e49-3671-5f60-bd2b-f4fb57a6942c
-- title:
--   Definitions bundle OAIQ846ER016 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1160 declarations of OpenAI's Lean: 1140 definitions and 20 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.charge`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.finish`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.pull`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Vec`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_1`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_11`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_12`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_122`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_138`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_14`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_144`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_146`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_159`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_16`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_166`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_167`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_17`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_176`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_178`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_179`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_180`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_182`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_183`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_19`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_191`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_196`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_197`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_20`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_202`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_204`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_22`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_23`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_272`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_295`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_296`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_297`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_298`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_299`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_3`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_30` and 1100 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ExtendedRiemannHypothesis_Read_Certificates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Read/Certificates.lean), [`ExtendedRiemannHypothesis_Resonance_Propagate_LowBand`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/LowBand.lean), [`ExtendedRiemannHypothesis_Resonance_Secant_Accounting`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Secant/Accounting.lean), [`ExtendedRiemannHypothesis_Resonance_Seed_Bank`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Bank.lean), [`ExtendedRiemannHypothesis_Resonance_Tangent_Grades`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Grades.lean), [`ExtendedRiemannHypothesis_Resonance_Tangent_Locate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Locate.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean).
--
--   **Imports.** It imports the bundles `OAIQ846ER003`, `OAIQ846ER004`, `OAIQ846ER005`, `OAIQ846ER007`, `OAIQ846ER008` and `OAIQ846ER009` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER027`, `OAIQ846ER028`, `OAIQ846ER029`, `OAIQ846ER030`, `OAIQ846ER033` and `OAIQ846ER034`; the statement `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.price_secant_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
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
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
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
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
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
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UnitInterval
import Definitions.hex_a0.hex_16.Def_OAIQ846ER003
import Definitions.hex_3e.hex_63.Def_OAIQ846ER004
import Definitions.hex_3a.hex_dc.Def_OAIQ846ER005
import Definitions.hex_db.hex_5d.Def_OAIQ846ER007
import Definitions.hex_1b.hex_51.Def_OAIQ846ER008
import Definitions.hex_b0.hex_49.Def_OAIQ846ER009

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Certificates
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable {E D : Type}

namespace Knows
variable {V : View Plane E} {q : ℕ}
  {G : Type} [AddCommGroup G] {x y : E → G} {f g h : Plane → ℝ}

lemma at_zero : V.Knows q x 0 :=
  .of_holds ∅ (by simp) (fun _ => Or.inl le_rfl)

end Knows
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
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

theorem L_bound (hx : 0 ≤ x) : 65536 * L b x < x + 1048576 := by
  rcases eq_or_lt_of_le hx with h|h
  · simp [← h, L_eq]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ 17 by positivity)
  rw [Real.log_div h.ne' (by norm_num), Real.log_pow] at hlog
  rw [L_eq]
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (den_pos _)).mpr
  push_cast at hlog
  nlinarith [den_ge b, Real.log_two_lt_d9]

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_LowBand
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The low-digit window

Across powers up to degree k=m we will stay near horizontal
momentum 1/k per degree. The regularity assumptions on the scale
data ensure the low input gets a tag throughout the window.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ}

theorem ec75964_910_1_343 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_910_1_62 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p)

theorem ec75964_910_1_346 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_910_1_62 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p)

theorem ec75964_910_1_387 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 288230376151711736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 288230376151711736) ec75964_910_1_69 (ec75964_910_1_351 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 288230376151711736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 288230376151711736) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 288230376151711736) ec75964_910_1_69 (ec75964_910_1_351 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_910_1_69 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 288230376151711736) ec75964_910_1_69 (ec75964_910_1_351 q p)

theorem ec75964_910_1_393 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_910_1_391 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_910_1_391 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_910_1_391 q p)

theorem ec75964_910_1_395 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_910_1_391 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_910_1_391 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_391 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_910_1_391 q p)

theorem ec75964_910_1_396 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_391 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_391 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_391 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_910_1_391 q p)

theorem ec75964_910_1_425 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_910_1_114 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p)

theorem ec75964_910_1_428 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_910_1_114 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p)

theorem ec75964_910_1_430 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_427 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_427 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_427 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_910_1_427 q p)

theorem ec75964_910_1_526 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_427 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_427 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_427 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_430 q p

theorem ec75964_910_1_529 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_910_1_391 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_910_1_391 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_393 q p

theorem ec75964_910_1_536 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_910_1_62 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_343 q p

theorem ec75964_910_1_538 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_910_1_62 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_346 q p

theorem ec75964_910_1_539 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_910_1_114 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_428 q p

theorem ec75964_910_1_544 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_910_1_391 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_910_1_391 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_391 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_395 q p

theorem ec75964_910_1_547 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 288230376151711736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 288230376151711736) ec75964_910_1_69 (ec75964_910_1_351 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 288230376151711736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 288230376151711736) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 288230376151711736) ec75964_910_1_69 (ec75964_910_1_351 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_910_1_69 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_387 q p

theorem ec75964_910_1_553 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_391 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_391 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_391 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_396 q p

theorem ec75964_910_1_555 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_910_1_114 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_425 q p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Accounting
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integration for the two-cost comparison

We change variables (vertical reflection and scaling) so that the
conditioning cost cancels against part of the saving on the
completion side, and integrate a homogeneous majorant for their
sum plus the gain. This implements the crucial D₀ cancellation in
the manuscript without needing a symbol for D₀.

Use the two-cost comparison to get a lower bound for E(c(1+σ)). An affine
line which goes through this bound and the upper bound for E(c) also gives
a lower bound further right, by convexity.
-/

noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

/-!
## Majorant estimate

The majorant only needs two errors relative to mirror data, near the
vertical and the diagonal. The latter costs O(c²): this precision is
possible because the excess here is itself O(c).
-/

/-! ## Cancellation and gain -/

/-! ## Combining -/

/-- Bound for conditioning cost increment, per lane. -/
@[expose] def charge : ℝ := ∫ P, bill p P ∂radial

/-- Allowance per lane for completion to an exact copy. Like `charge` this matches
the integrals (ordinary Lean Bochner integrals) in the probe-rule hypotheses.
Here we only need an upper bound, so e.g. won't repeat an integrability
check for the completion deficit itself; note it's nonnegative measurable
and we give an integrable majorant. -/
@[expose] def finish : ℝ := ∫ P in shell p, deficit p P ∂radial

/-! ## Price secant -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Bank
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# High seed: geometric payload

An interface for items 1–4 of Definition a:seed. See also the high digit circuit
(a:clock). The eventual upgrade uses the following variant.

* No signs: absorb negatives into anchor `y` and product `w`. Scramble acts before
  summing packets.
* Open sectors and endpoints. Instead of a holding cell for `w` with support bounds,
  we request virtual localization to endpoints (`localize`) and the projected product
  rule there (`agree`). This is convenient when re-splitting `x`.
* Record sector *overlap* in the right half-plane, not an integral bound.
* Sizes/counts are polynomial (in `m`, width polylog) where needed. No size restrictions
  on holding cells; no `w` width bounds.
* Two stages, via the parameter `Z` for wall height: the bank from the last multiplication
  and the bank after re-splitting the shared factors `x` with larger `Z`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace SeedBank

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} (S : SeedBank K n E)

/-- Pull signals to different labels. -/
def pull {E' : Type} (f : E' → E) : SeedBank K n E' :=
  { S with
    x i j := S.x i j ∘ f
    y i j := S.y i j ∘ f
    w i j := S.w i j ∘ f
    perm i := S.perm i ∘ f }

end SeedBank

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

@[reducible] noncomputable def ec95076_3317_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec95076_3317_1_1

@[reducible] noncomputable def ec95076_3317_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec95076_3317_1_2

@[reducible] noncomputable def ec95076_3317_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_3317_1_0

@[reducible] noncomputable def ec95076_3317_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_17

@[reducible] noncomputable def ec95076_3317_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec95076_3317_1_16

@[reducible] noncomputable def ec95076_3317_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec95076_3317_1_20

@[reducible] noncomputable def ec95076_3317_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec95076_3317_1_32

@[reducible] noncomputable def ec95076_3317_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec95076_3317_1_31

@[reducible] noncomputable def ec95076_3317_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_30

@[reducible] noncomputable def ec95076_3317_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec95076_3317_1_37

@[reducible] noncomputable def ec95076_3317_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_40

@[reducible] noncomputable def ec95076_3317_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_48

@[reducible] noncomputable def ec95076_3317_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_56

@[reducible] noncomputable def ec95076_3317_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_60

@[reducible] noncomputable def ec95076_3317_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_70

@[reducible] noncomputable def ec95076_3317_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_73

@[reducible] noncomputable def ec95076_3317_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_80

@[reducible] noncomputable def ec95076_3317_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_93

@[reducible] noncomputable def ec95076_3317_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_95

@[reducible] noncomputable def ec95076_3317_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_3317_1_22 ec95076_3317_1_166

@[reducible] noncomputable def ec95076_3317_1_174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131152) ec95076_3317_1_30 ec95076_3317_1_13 ec95076_3317_1_156

@[reducible] noncomputable def ec95076_3317_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131152) ec95076_3317_1_40 ec95076_3317_1_11 ec95076_3317_1_174

@[reducible] noncomputable def ec95076_3317_1_199 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec95076_3317_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec95076_3317_1_1 (ec95076_3317_1_159 q p) (ec95076_3317_1_132 q p l i P)

@[reducible] noncomputable def ec95076_3317_1_200 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131152) ec95076_3317_1_48 ec95076_3317_1_14 ec95076_3317_1_185

@[reducible] noncomputable def ec95076_3317_1_205 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_3317_1_176 q p l i P) (ec95076_3317_1_117 q p l i P)

@[reducible] noncomputable def ec95076_3317_1_211 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec95076_3317_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec95076_3317_1_20 (ec95076_3317_1_164 q p) (ec95076_3317_1_167 q p l i P)

@[reducible] noncomputable def ec95076_3317_1_214 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_56) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131152) ec95076_3317_1_56 (ec95076_3317_1_89 q p) ec95076_3317_1_200

@[reducible] noncomputable def ec95076_3317_1_216 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec95076_3317_1_32) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec95076_3317_1_32 (ec95076_3317_1_92 q p) (ec95076_3317_1_211 q p l i P)

@[reducible] noncomputable def ec95076_3317_1_219 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131152) ec95076_3317_1_60 (ec95076_3317_1_18 q p) (ec95076_3317_1_214 q p)

@[reducible] noncomputable def ec95076_3317_1_222 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P)

@[reducible] noncomputable def ec95076_3317_1_228 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec95076_3317_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec95076_3317_1_16 (ec95076_3317_1_179 q p l i P) (ec95076_3317_1_199 q p l i P)

@[reducible] noncomputable def ec95076_3317_1_235 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec95076_3317_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec95076_3317_1_31 (ec95076_3317_1_79 q p) (ec95076_3317_1_228 q p l i P)

@[reducible] noncomputable def ec95076_3317_1_236 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_70) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131152) ec95076_3317_1_70 (ec95076_3317_1_96 q p) (ec95076_3317_1_219 q p)

@[reducible] noncomputable def ec95076_3317_1_237 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_73) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131152) ec95076_3317_1_73 (ec95076_3317_1_87 q p) (ec95076_3317_1_236 q p)

@[reducible] noncomputable def ec95076_3317_1_238 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec95076_3317_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec95076_3317_1_37 (ec95076_3317_1_176 q p l i P) (ec95076_3317_1_235 q p l i P)

@[reducible] noncomputable def ec95076_3317_1_242 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P)

@[reducible] noncomputable def ec95076_3317_1_248 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_80) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131152) ec95076_3317_1_80 (ec95076_3317_1_90 q p) (ec95076_3317_1_237 q p)

@[reducible] noncomputable def ec95076_3317_1_249 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_93) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131152) ec95076_3317_1_93 (ec95076_3317_1_165 q p) (ec95076_3317_1_248 q p)

@[reducible] noncomputable def ec95076_3317_1_251 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) ec95076_3317_1_95) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131152) ec95076_3317_1_95 ec95076_3317_1_133 (ec95076_3317_1_249 q p)

@[reducible] noncomputable def ec95076_3317_1_256 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p)

@[reducible] noncomputable def ec95076_3317_1_350 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_159 q p

@[reducible] noncomputable def ec95076_3317_1_351 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_79 q p

@[reducible] noncomputable def ec95076_3317_1_353 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_179 q p l i P

@[reducible] noncomputable def ec95076_3317_1_355 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec95076_3317_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_228 q p l i P

@[reducible] noncomputable def ec95076_3317_1_356 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec95076_3317_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_199 q p l i P

@[reducible] noncomputable def ec95076_3317_1_361 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_242 q p l i P

@[reducible] noncomputable def ec95076_3317_1_362 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_176 q p l i P

@[reducible] noncomputable def ec95076_4471_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec95076_4471_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec95076_4471_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec95076_4471_1_4 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p

@[reducible] noncomputable def ec95076_4471_1_5 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec95076_4471_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) (nat_lit 1)

@[reducible] noncomputable def ec95076_4471_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec95076_4471_1_2

@[reducible] noncomputable def ec95076_4471_1_16 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_4471_1_5 q p)

@[reducible] noncomputable def ec95076_4471_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_4471_1_1

@[reducible] noncomputable def ec95076_4471_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_4471_1_0

@[reducible] noncomputable def ec95076_4471_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_8

@[reducible] noncomputable def ec95076_4471_1_34 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_4471_1_7 (ec95076_4471_1_4 q p)

@[reducible] noncomputable def ec95076_4471_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_20

@[reducible] noncomputable def ec95076_4471_1_43 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_4471_1_34 q p)

@[reducible] noncomputable def ec95076_4471_1_45 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec95076_4471_1_10 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec95076_4471_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_41

@[reducible] noncomputable def ec95076_4471_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec95076_4471_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec95076_4471_1_56 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec95076_4471_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec95076_4471_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_50

@[reducible] noncomputable def ec95076_4471_1_58 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) (nat_lit 1) ec95076_4471_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14480))

@[reducible] noncomputable def ec95076_4471_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_57

@[reducible] noncomputable def ec95076_4471_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_63

@[reducible] noncomputable def ec95076_4471_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_65

@[reducible] noncomputable def ec95076_4471_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_66

@[reducible] noncomputable def ec95076_4471_1_74 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_4471_1_62 (ec95076_4471_1_5 q p) ec95076_4471_1_21

@[reducible] noncomputable def ec95076_4471_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_71

@[reducible] noncomputable def ec95076_4471_1_78 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_4471_1_74 q p)

@[reducible] noncomputable def ec95076_4471_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_76

@[reducible] noncomputable def ec95076_4471_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_79

@[reducible] noncomputable def ec95076_4471_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_80

@[reducible] noncomputable def ec95076_4471_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_81

@[reducible] noncomputable def ec95076_4471_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_4471_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec95076_4471_1_1 ec95076_4471_1_72 ec95076_4471_1_56

@[reducible] noncomputable def ec95076_4471_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) ec95076_4471_1_8 ec95076_4471_1_75 ec95076_4471_1_58

@[reducible] noncomputable def ec95076_4471_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_4471_1_17 ec95076_4471_1_96

@[reducible] noncomputable def ec95076_4471_1_113 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec95076_4471_1_2) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec95076_4471_1_2 (ec95076_4471_1_86 q) (ec95076_4471_1_45 q)

@[reducible] noncomputable def ec95076_4471_1_121 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec95076_4471_1_15 (ec95076_4471_1_113 q)

@[reducible] noncomputable def ec95076_4471_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_4471_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec95076_4471_1_0 ec95076_4471_1_98 ec95076_4471_1_55

@[reducible] noncomputable def ec95076_4471_1_134 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec95076_4471_1_21 → Real) P (@OfNat.ofNat (Fin ec95076_4471_1_21) (nat_lit 0) (@Fin.instOfNat ec95076_4471_1_21 (@Nat.instNeZeroSucc ec95076_4471_1_22) (nat_lit 0)))) (ec95076_4471_1_12 i))

@[reducible] noncomputable def ec95076_4471_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_4471_1_19 ec95076_4471_1_126

@[reducible] noncomputable def ec95076_4471_1_141 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_4471_1_134 q p i P)

@[reducible] noncomputable def ec95076_4471_1_143 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) ec95076_4471_1_20 (ec95076_4471_1_78 q p) ec95076_4471_1_101

@[reducible] noncomputable def ec95076_4471_1_147 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_4471_1_39 (ec95076_4471_1_12 i) (ec95076_4471_1_134 q p i P)

@[reducible] noncomputable def ec95076_4471_1_148 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_4471_1_147 q p i P)

@[reducible] noncomputable def ec95076_4471_1_153 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_41) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) ec95076_4471_1_41 (ec95076_4471_1_16 q p) (ec95076_4471_1_143 q p)

@[reducible] noncomputable def ec95076_4471_1_177 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_50) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) ec95076_4471_1_50 (ec95076_4471_1_148 q p i P) (ec95076_4471_1_153 q p)

@[reducible] noncomputable def ec95076_4471_1_182 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_57) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) ec95076_4471_1_57 (ec95076_4471_1_28 i) (ec95076_4471_1_177 q p i P)

@[reducible] noncomputable def ec95076_4471_1_188 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_63) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) ec95076_4471_1_63 (ec95076_4471_1_141 q p i P) (ec95076_4471_1_182 q p i P)

@[reducible] noncomputable def ec95076_4471_1_189 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_65) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) ec95076_4471_1_65 (ec95076_4471_1_33 q) (ec95076_4471_1_188 q p i P)

@[reducible] noncomputable def ec95076_4471_1_190 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_66) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) ec95076_4471_1_66 (ec95076_4471_1_43 q p) (ec95076_4471_1_189 q p i P)

@[reducible] noncomputable def ec95076_4471_1_192 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_71) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) ec95076_4471_1_71 (ec95076_4471_1_89 q) (ec95076_4471_1_190 q p i P)

@[reducible] noncomputable def ec95076_4471_1_193 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_76) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) ec95076_4471_1_76 ec95076_4471_1_11 (ec95076_4471_1_192 q p i P)

@[reducible] noncomputable def ec95076_4471_1_194 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_79) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) ec95076_4471_1_79 ec95076_4471_1_14 (ec95076_4471_1_193 q p i P)

@[reducible] noncomputable def ec95076_4471_1_196 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_80) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) ec95076_4471_1_80 ec95076_4471_1_9 (ec95076_4471_1_194 q p i P)

@[reducible] noncomputable def ec95076_4471_1_198 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14480) ec95076_4471_1_81) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14480) ec95076_4471_1_81 ec95076_4471_1_13 (ec95076_4471_1_196 q p i P)

@[reducible] noncomputable def ec95076_4471_1_201 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14480) ec95076_4471_1_82 (ec95076_4471_1_198 q p i P)

@[reducible] noncomputable def ec95076_4471_1_291 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_4471_1_5 q p

@[reducible] noncomputable def ec95076_4471_1_292 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_4471_1_74 q p

@[reducible] noncomputable def ec95076_4471_1_293 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_4471_1_147 q p i P

@[reducible] noncomputable def ec95076_4471_1_294 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_4471_1_134 q p i P

@[reducible] noncomputable def ec95076_5935_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_3 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p

@[reducible] noncomputable def ec95076_5935_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_28 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_32 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_35 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec95076_5935_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_5935_1_2

@[reducible] noncomputable def ec95076_5935_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_5935_1_39

@[reducible] noncomputable def ec95076_5935_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_21

@[reducible] noncomputable def ec95076_5935_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_31

@[reducible] noncomputable def ec95076_5935_1_56 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec95076_5935_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_5935_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec95076_5935_1_25

@[reducible] noncomputable def ec95076_5935_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_20

@[reducible] noncomputable def ec95076_5935_1_59 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_5935_1_0 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_5935_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec95076_5935_1_0

@[reducible] noncomputable def ec95076_5935_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_5935_1_4

@[reducible] noncomputable def ec95076_5935_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_9

@[reducible] noncomputable def ec95076_5935_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_5935_1_5

@[reducible] noncomputable def ec95076_5935_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec95076_5935_1_7

@[reducible] noncomputable def ec95076_5935_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec95076_5935_1_30

@[reducible] noncomputable def ec95076_5935_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_5935_1_0

@[reducible] noncomputable def ec95076_5935_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_5935_1_25

@[reducible] noncomputable def ec95076_5935_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec95076_5935_1_11

@[reducible] noncomputable def ec95076_5935_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_5935_1_33

@[reducible] noncomputable def ec95076_5935_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_5935_1_22

@[reducible] noncomputable def ec95076_5935_1_74 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_35 q p)

@[reducible] noncomputable def ec95076_5935_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_5935_1_10

@[reducible] noncomputable def ec95076_5935_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_42

@[reducible] noncomputable def ec95076_5935_1_91 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P

@[reducible] noncomputable def ec95076_5935_1_93 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_24 (ec95076_5935_1_3 q p)

@[reducible] noncomputable def ec95076_5935_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_5935_1_75

@[reducible] noncomputable def ec95076_5935_1_103 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec95076_5935_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_5935_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec95076_5935_1_67

@[reducible] noncomputable def ec95076_5935_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_5935_1_63

@[reducible] noncomputable def ec95076_5935_1_106 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_5935_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_5935_1_66) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec95076_5935_1_66

@[reducible] noncomputable def ec95076_5935_1_109 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec95076_5935_1_74 q p)

@[reducible] noncomputable def ec95076_5935_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_5935_1_70

@[reducible] noncomputable def ec95076_5935_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_5935_1_60

@[reducible] noncomputable def ec95076_5935_1_113 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_91 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_54

@[reducible] noncomputable def ec95076_5935_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_55

@[reducible] noncomputable def ec95076_5935_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_57

@[reducible] noncomputable def ec95076_5935_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_5935_1_52

@[reducible] noncomputable def ec95076_5935_1_121 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_5935_1_74 q p)

@[reducible] noncomputable def ec95076_5935_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_5935_1_66

@[reducible] noncomputable def ec95076_5935_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec95076_5935_1_65

@[reducible] noncomputable def ec95076_5935_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_5935_1_53

@[reducible] noncomputable def ec95076_5935_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_78

@[reducible] noncomputable def ec95076_5935_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_5935_1_67

@[reducible] noncomputable def ec95076_5935_1_132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec95076_5935_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_5935_1_67

@[reducible] noncomputable def ec95076_5935_1_133 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec95076_5935_1_74 q p)

@[reducible] noncomputable def ec95076_5935_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_62

@[reducible] noncomputable def ec95076_5935_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec95076_5935_1_69

@[reducible] noncomputable def ec95076_5935_1_152 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_93 q p)

@[reducible] noncomputable def ec95076_5935_1_154 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_91 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_137

@[reducible] noncomputable def ec95076_5935_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec95076_5935_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_5935_1_131

@[reducible] noncomputable def ec95076_5935_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_5935_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_5935_1_122

@[reducible] noncomputable def ec95076_5935_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec95076_5935_1_123

@[reducible] noncomputable def ec95076_5935_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_128

@[reducible] noncomputable def ec95076_5935_1_189 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec95076_5935_1_50 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec95076_5935_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_116

@[reducible] noncomputable def ec95076_5935_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_117

@[reducible] noncomputable def ec95076_5935_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_118

@[reducible] noncomputable def ec95076_5935_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_5935_1_124

@[reducible] noncomputable def ec95076_5935_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_5935_1_102

@[reducible] noncomputable def ec95076_5935_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468))

@[reducible] noncomputable def ec95076_5935_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 189104))

@[reducible] noncomputable def ec95076_5935_1_229 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9556))

@[reducible] noncomputable def ec95076_5935_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248))

@[reducible] noncomputable def ec95076_5935_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_172

@[reducible] noncomputable def ec95076_5935_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_194

@[reducible] noncomputable def ec95076_5935_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_195

@[reducible] noncomputable def ec95076_5935_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_196

@[reducible] noncomputable def ec95076_5935_1_235 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3203956059262040591875178496))

@[reducible] noncomputable def ec95076_5935_1_236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3223299056843315395765993472))

@[reducible] noncomputable def ec95076_5935_1_237 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1601978250991949180452208640))

@[reducible] noncomputable def ec95076_5935_1_239 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_113 q p l i P (ec95076_5935_1_50 q)

@[reducible] noncomputable def ec95076_5935_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312))

@[reducible] noncomputable def ec95076_5935_1_247 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532))

@[reducible] noncomputable def ec95076_5935_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec95076_5935_1_249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec95076_5935_1_32 ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec95076_5935_1_251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  ec95076_5935_1_28 ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956))

@[reducible] noncomputable def ec95076_5935_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_184

@[reducible] noncomputable def ec95076_5935_1_262 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (i : Nat) ↦ ec95076_5935_1_32 (ec95076_5935_1_100 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec95076_5935_1_263 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec95076_5935_1_266 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 313200))

@[reducible] noncomputable def ec95076_5935_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_256

@[reducible] noncomputable def ec95076_5935_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_232

@[reducible] noncomputable def ec95076_5935_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_233

@[reducible] noncomputable def ec95076_5935_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_231

@[reducible] noncomputable def ec95076_5935_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_234

@[reducible] noncomputable def ec95076_5935_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_300

@[reducible] noncomputable def ec95076_5935_1_323 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_276 (ec95076_5935_1_35 q p)

@[reducible] noncomputable def ec95076_5935_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_295

@[reducible] noncomputable def ec95076_5935_1_329 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_299

@[reducible] noncomputable def ec95076_5935_1_333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_307

@[reducible] noncomputable def ec95076_5935_1_335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_303

@[reducible] noncomputable def ec95076_5935_1_339 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_125 (ec95076_5935_1_91 q p l i P) (ec95076_5935_1_50 q)

@[reducible] noncomputable def ec95076_5935_1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_326

@[reducible] noncomputable def ec95076_5935_1_342 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_265 i (ec95076_5935_1_91 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_348 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_329

@[reducible] noncomputable def ec95076_5935_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_335

@[reducible] noncomputable def ec95076_5935_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_320

@[reducible] noncomputable def ec95076_5935_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_333

@[reducible] noncomputable def ec95076_5935_1_355 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_342 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_351

@[reducible] noncomputable def ec95076_5935_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_340

@[reducible] noncomputable def ec95076_5935_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_348

@[reducible] noncomputable def ec95076_5935_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_353

@[reducible] noncomputable def ec95076_5935_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_349

@[reducible] noncomputable def ec95076_5935_1_370 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_339 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_371 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_5935_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec95076_5935_1_5 ec95076_5935_1_44 ec95076_5935_1_244

@[reducible] noncomputable def ec95076_5935_1_372 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_323 q p ec95076_5935_1_77

@[reducible] noncomputable def ec95076_5935_1_373 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_5935_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_5935_1_10 ec95076_5935_1_45 ec95076_5935_1_222

@[reducible] noncomputable def ec95076_5935_1_374 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_323 q p ec95076_5935_1_79

@[reducible] noncomputable def ec95076_5935_1_375 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_323 q p ec95076_5935_1_73

@[reducible] noncomputable def ec95076_5935_1_377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_358

@[reducible] noncomputable def ec95076_5935_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_366

@[reducible] noncomputable def ec95076_5935_1_379 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_5935_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) ec95076_5935_1_2 (ec95076_5935_1_74 q p) ec95076_5935_1_230

@[reducible] noncomputable def ec95076_5935_1_382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_364

@[reducible] noncomputable def ec95076_5935_1_383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_363

@[reducible] noncomputable def ec95076_5935_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_367

@[reducible] noncomputable def ec95076_5935_1_386 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_9) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_9 (ec95076_5935_1_74 q p) ec95076_5935_1_224

@[reducible] noncomputable def ec95076_5935_1_387 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (ec95076_5935_1_342 q p l i P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec95076_5935_1_389 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_375 q p)

@[reducible] noncomputable def ec95076_5935_1_390 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_372 q p)

@[reducible] noncomputable def ec95076_5935_1_392 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_32 (ec95076_5935_1_342 q p l i P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec95076_5935_1_393 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec95076_5935_1_339 q p l i P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec95076_5935_1_394 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_374 q p)

@[reducible] noncomputable def ec95076_5935_1_395 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_32 (ec95076_5935_1_339 q p l i P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec95076_5935_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_383

@[reducible] noncomputable def ec95076_5935_1_400 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_394 q p)

@[reducible] noncomputable def ec95076_5935_1_401 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_23 (ec95076_5935_1_375 q p)

@[reducible] noncomputable def ec95076_5935_1_402 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_389 q p)

@[reducible] noncomputable def ec95076_5935_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_382

@[reducible] noncomputable def ec95076_5935_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_378

@[reducible] noncomputable def ec95076_5935_1_409 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_23 (ec95076_5935_1_372 q p)

@[reducible] noncomputable def ec95076_5935_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_377

@[reducible] noncomputable def ec95076_5935_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_385

@[reducible] noncomputable def ec95076_5935_1_416 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_5935_1_390 q p)

@[reducible] noncomputable def ec95076_5935_1_417 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_401 q p)

@[reducible] noncomputable def ec95076_5935_1_418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_5935_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) ec95076_5935_1_39 ec95076_5935_1_163 ec95076_5935_1_229

@[reducible] noncomputable def ec95076_5935_1_423 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_5935_1_401 q p)

@[reducible] noncomputable def ec95076_5935_1_424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_411

@[reducible] noncomputable def ec95076_5935_1_425 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_397

@[reducible] noncomputable def ec95076_5935_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_412

@[reducible] noncomputable def ec95076_5935_1_428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_406

@[reducible] noncomputable def ec95076_5935_1_431 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec95076_5935_1_409 q p)

@[reducible] noncomputable def ec95076_5935_1_432 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_409 q p)

@[reducible] noncomputable def ec95076_5935_1_433 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_401 q p)

@[reducible] noncomputable def ec95076_5935_1_434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_407

@[reducible] noncomputable def ec95076_5935_1_435 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_114 i (ec95076_5935_1_370 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_434

@[reducible] noncomputable def ec95076_5935_1_440 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_5935_1_432 q p)

@[reducible] noncomputable def ec95076_5935_1_441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_426

@[reducible] noncomputable def ec95076_5935_1_444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_428

@[reducible] noncomputable def ec95076_5935_1_445 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_424

@[reducible] noncomputable def ec95076_5935_1_446 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_425

@[reducible] noncomputable def ec95076_5935_1_448 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_107 (ec95076_5935_1_374 q p)

@[reducible] noncomputable def ec95076_5935_1_449 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec95076_5935_1_38 (ec95076_5935_1_387 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_455 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_32 (ec95076_5935_1_401 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec95076_5935_1_457 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_265 i (ec95076_5935_1_339 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_459 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) (ec95076_5935_1_401 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec95076_5935_1_460 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_445

@[reducible] noncomputable def ec95076_5935_1_461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_444

@[reducible] noncomputable def ec95076_5935_1_462 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_441

@[reducible] noncomputable def ec95076_5935_1_466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_446

@[reducible] noncomputable def ec95076_5935_1_468 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_439

@[reducible] noncomputable def ec95076_5935_1_473 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_457 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_480 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_113 q p l i P (ec95076_5935_1_417 q p)

@[reducible] noncomputable def ec95076_5935_1_481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_466

@[reducible] noncomputable def ec95076_5935_1_482 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_461

@[reducible] noncomputable def ec95076_5935_1_483 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_5935_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_5935_1_75 ec95076_5935_1_48 ec95076_5935_1_373

@[reducible] noncomputable def ec95076_5935_1_484 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_5935_1_63) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec95076_5935_1_63 ec95076_5935_1_46 ec95076_5935_1_371

@[reducible] noncomputable def ec95076_5935_1_485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_460

@[reducible] noncomputable def ec95076_5935_1_486 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_468

@[reducible] noncomputable def ec95076_5935_1_487 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_400 q p (ec95076_5935_1_154 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_488 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_462

@[reducible] noncomputable def ec95076_5935_1_489 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec95076_5935_1_11) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec95076_5935_1_11 (ec95076_5935_1_50 q) (ec95076_5935_1_393 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_490 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_5935_1_25) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_56 (ec95076_5935_1_50 q) (ec95076_5935_1_395 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_494 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_448 q p (ec95076_5935_1_91 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_481

@[reducible] noncomputable def ec95076_5935_1_497 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_488

@[reducible] noncomputable def ec95076_5935_1_498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_482

@[reducible] noncomputable def ec95076_5935_1_499 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_5935_1_25) :=
  fun (q i : Nat) ↦ ec95076_5935_1_56 (ec95076_5935_1_347 q i) (ec95076_5935_1_262 i)

@[reducible] noncomputable def ec95076_5935_1_502 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_485

@[reducible] noncomputable def ec95076_5935_1_503 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_342 q p l i P) (ec95076_5935_1_327 q i)

@[reducible] noncomputable def ec95076_5935_1_504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_486

@[reducible] noncomputable def ec95076_5935_1_508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_498

@[reducible] noncomputable def ec95076_5935_1_512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_504

@[reducible] noncomputable def ec95076_5935_1_513 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_494 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_514 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_495

@[reducible] noncomputable def ec95076_5935_1_520 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_502

@[reducible] noncomputable def ec95076_5935_1_521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_5935_1_25) :=
  ec95076_5935_1_56 ec95076_5935_1_359 ec95076_5935_1_249

@[reducible] noncomputable def ec95076_5935_1_522 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec95076_5935_1_91 q p l i P) (ec95076_5935_1_401 q p)

@[reducible] noncomputable def ec95076_5935_1_524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_514

@[reducible] noncomputable def ec95076_5935_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_520

@[reducible] noncomputable def ec95076_5935_1_528 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_5935_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec95076_5935_1_33 ec95076_5935_1_376 ec95076_5935_1_263

@[reducible] noncomputable def ec95076_5935_1_530 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_508

@[reducible] noncomputable def ec95076_5935_1_531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_512

@[reducible] noncomputable def ec95076_5935_1_533 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_5935_1_522 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_534 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_20 (ec95076_5935_1_389 q p) ec95076_5935_1_237

@[reducible] noncomputable def ec95076_5935_1_535 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_42) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_42 (ec95076_5935_1_389 q p) ec95076_5935_1_266

@[reducible] noncomputable def ec95076_5935_1_536 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_21) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_21 (ec95076_5935_1_389 q p) ec95076_5935_1_235

@[reducible] noncomputable def ec95076_5935_1_541 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_31 (ec95076_5935_1_389 q p) ec95076_5935_1_236

@[reducible] noncomputable def ec95076_5935_1_543 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_524

@[reducible] noncomputable def ec95076_5935_1_547 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_527

@[reducible] noncomputable def ec95076_5935_1_552 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec95076_5935_1_104 ec95076_5935_1_484

@[reducible] noncomputable def ec95076_5935_1_561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_547

@[reducible] noncomputable def ec95076_5935_1_565 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_5935_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) ec95076_5935_1_4 (ec95076_5935_1_432 q p) ec95076_5935_1_247

@[reducible] noncomputable def ec95076_5935_1_576 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_543

@[reducible] noncomputable def ec95076_5935_1_578 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec95076_5935_1_58 → Real) P (@OfNat.ofNat (Fin ec95076_5935_1_58) (nat_lit 0) (@Fin.instOfNat ec95076_5935_1_58 (@Nat.instNeZeroSucc ec95076_5935_1_80) (nat_lit 0)))

@[reducible] noncomputable def ec95076_5935_1_580 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec95076_5935_1_132 ec95076_5935_1_521

@[reducible] noncomputable def ec95076_5935_1_582 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_5935_1_25) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_56 (ec95076_5935_1_327 q i) (ec95076_5935_1_392 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_587 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_576

@[reducible] noncomputable def ec95076_5935_1_592 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  ec95076_5935_1_28 ec95076_5935_1_537 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956))

@[reducible] noncomputable def ec95076_5935_1_593 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_561

@[reducible] noncomputable def ec95076_5935_1_595 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_5935_1_67) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_103 (ec95076_5935_1_91 q p l i P) (ec95076_5935_1_490 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_598 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec95076_5935_1_69) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec95076_5935_1_69 (ec95076_5935_1_91 q p l i P) (ec95076_5935_1_489 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_599 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec95076_5935_1_7) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec95076_5935_1_7 (ec95076_5935_1_479 q) (ec95076_5935_1_189 q)

@[reducible] noncomputable def ec95076_5935_1_601 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_5935_1_102) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_5935_1_102 ec95076_5935_1_44 ec95076_5935_1_483

@[reducible] noncomputable def ec95076_5935_1_621 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_5935_1_67) :=
  fun (q i : Nat) ↦ ec95076_5935_1_103 (ec95076_5935_1_83 q) (ec95076_5935_1_499 q i)

@[reducible] noncomputable def ec95076_5935_1_622 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @abs Real Real.lattice Real.instAddGroup (ec95076_5935_1_578 P)

@[reducible] noncomputable def ec95076_5935_1_623 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_622 P)

@[reducible] noncomputable def ec95076_5935_1_639 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_5935_1_622 P)

@[reducible] noncomputable def ec95076_5935_1_640 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_400 q p (ec95076_5935_1_433 q p)

@[reducible] noncomputable def ec95076_5935_1_641 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_622 P)

@[reducible] noncomputable def ec95076_5935_1_642 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_5935_1_70) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec95076_5935_1_70 ec95076_5935_1_46 ec95076_5935_1_528

@[reducible] noncomputable def ec95076_5935_1_645 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_62) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_62 ec95076_5935_1_376 (ec95076_5935_1_386 q p)

@[reducible] noncomputable def ec95076_5935_1_646 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_641 P)

@[reducible] noncomputable def ec95076_5935_1_656 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_432 q p) ec95076_5935_1_408

@[reducible] noncomputable def ec95076_5935_1_657 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_107 ec95076_5935_1_359 (ec95076_5935_1_401 q p)

@[reducible] noncomputable def ec95076_5935_1_661 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_448 q p (ec95076_5935_1_401 q p)

@[reducible] noncomputable def ec95076_5935_1_662 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_55) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_55 (ec95076_5935_1_74 q p) (ec95076_5935_1_541 q p)

@[reducible] noncomputable def ec95076_5935_1_663 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_57) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_57 (ec95076_5935_1_74 q p) (ec95076_5935_1_534 q p)

@[reducible] noncomputable def ec95076_5935_1_664 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_5935_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) ec95076_5935_1_52 (ec95076_5935_1_390 q p) (ec95076_5935_1_379 q p)

@[reducible] noncomputable def ec95076_5935_1_667 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_78) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_78 (ec95076_5935_1_74 q p) (ec95076_5935_1_535 q p)

@[reducible] noncomputable def ec95076_5935_1_668 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec95076_5935_1_641 P)

@[reducible] noncomputable def ec95076_5935_1_669 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_54 (ec95076_5935_1_74 q p) (ec95076_5935_1_536 q p)

@[reducible] noncomputable def ec95076_5935_1_677 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec95076_5935_1_64 (ec95076_5935_1_599 q)

@[reducible] noncomputable def ec95076_5935_1_678 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_661 q p)

@[reducible] noncomputable def ec95076_5935_1_684 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_657 q p)

@[reducible] noncomputable def ec95076_5935_1_691 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_5935_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec95076_5935_1_22 ec95076_5935_1_523 ec95076_5935_1_248

@[reducible] noncomputable def ec95076_5935_1_692 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_5935_1_661 q p)

@[reducible] noncomputable def ec95076_5935_1_694 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_5935_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) ec95076_5935_1_53 ec95076_5935_1_376 ec95076_5935_1_418

@[reducible] noncomputable def ec95076_5935_1_703 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_714 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_175 (ec95076_5935_1_595 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_719 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_5935_1_0) :=
  ec95076_5935_1_59 ec95076_5935_1_537 ec95076_5935_1_251

@[reducible] noncomputable def ec95076_5935_1_721 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_5935_1_0) :=
  ec95076_5935_1_59 ec95076_5935_1_96 ec95076_5935_1_592

@[reducible] noncomputable def ec95076_5935_1_726 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_623 P ec95076_5935_1_144

@[reducible] noncomputable def ec95076_5935_1_738 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_5935_1_204 ec95076_5935_1_601

@[reducible] noncomputable def ec95076_5935_1_740 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q i : Nat) ↦ ec95076_5935_1_175 (ec95076_5935_1_621 q i)

@[reducible] noncomputable def ec95076_5935_1_759 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec95076_5935_1_110 ec95076_5935_1_642

@[reducible] noncomputable def ec95076_5935_1_773 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_5935_1_72 ec95076_5935_1_691

@[reducible] noncomputable def ec95076_5935_1_790 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73248) ec95076_5935_1_119 (ec95076_5935_1_664 q p)

@[reducible] noncomputable def ec95076_5935_1_812 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_448 q p (ec95076_5935_1_522 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_825 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_5935_1_812 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_832 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_5935_1_66) :=
  ec95076_5935_1_106 ec95076_5935_1_45 ec95076_5935_1_721

@[reducible] noncomputable def ec95076_5935_1_840 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_137) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_137 (ec95076_5935_1_154 q p l i P) (ec95076_5935_1_645 q p)

@[reducible] noncomputable def ec95076_5935_1_841 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_5935_1_66) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_106 (ec95076_5935_1_74 q p) ec95076_5935_1_719

@[reducible] noncomputable def ec95076_5935_1_857 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec95076_5935_1_30) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec95076_5935_1_30 (ec95076_5935_1_522 q p l i P) (ec95076_5935_1_459 q p)

@[reducible] noncomputable def ec95076_5935_1_864 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_623 P (ec95076_5935_1_409 q p)

@[reducible] noncomputable def ec95076_5935_1_867 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_5935_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) ec95076_5935_1_60 (ec95076_5935_1_390 q p) (ec95076_5935_1_565 q p)

@[reducible] noncomputable def ec95076_5935_1_876 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_646 P ec95076_5935_1_414

@[reducible] noncomputable def ec95076_5935_1_877 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_646 P ec95076_5935_1_398

@[reducible] noncomputable def ec95076_5935_1_890 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec95076_5935_1_179 ec95076_5935_1_832

@[reducible] noncomputable def ec95076_5935_1_893 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_179 (ec95076_5935_1_841 q p)

@[reducible] noncomputable def ec95076_5935_1_905 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_125 (ec95076_5935_1_622 P) (ec95076_5935_1_409 q p)

@[reducible] noncomputable def ec95076_5935_1_914 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_5935_1_67) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_103 (ec95076_5935_1_457 q p l i P) (ec95076_5935_1_582 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_923 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8532) ec95076_5935_1_111 (ec95076_5935_1_867 q p)

@[reducible] noncomputable def ec95076_5935_1_929 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_128) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_128 ec95076_5935_1_376 (ec95076_5935_1_667 q p)

@[reducible] noncomputable def ec95076_5935_1_930 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_118) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_118 ec95076_5935_1_376 (ec95076_5935_1_663 q p)

@[reducible] noncomputable def ec95076_5935_1_932 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_116) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_116 ec95076_5935_1_376 (ec95076_5935_1_669 q p)

@[reducible] noncomputable def ec95076_5935_1_933 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_117) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_117 ec95076_5935_1_376 (ec95076_5935_1_662 q p)

@[reducible] noncomputable def ec95076_5935_1_940 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_5935_1_25) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_56 (ec95076_5935_1_657 q p) (ec95076_5935_1_455 q p)

@[reducible] noncomputable def ec95076_5935_1_955 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_678 q p)

@[reducible] noncomputable def ec95076_5935_1_959 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_175 (ec95076_5935_1_914 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_966 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_5935_1_124) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) ec95076_5935_1_124 (ec95076_5935_1_432 q p) ec95076_5935_1_694

@[reducible] noncomputable def ec95076_5935_1_974 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_132 (ec95076_5935_1_940 q p)

@[reducible] noncomputable def ec95076_5935_1_986 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9556) ec95076_5935_1_201 (ec95076_5935_1_966 q p)

@[reducible] noncomputable def ec95076_5935_1_988 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_184) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_184 (ec95076_5935_1_83 q) (ec95076_5935_1_929 q p)

@[reducible] noncomputable def ec95076_5935_1_1034 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_172) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_172 (ec95076_5935_1_513 q p l i P) (ec95076_5935_1_840 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1071 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_195) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_195 (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_933 q p)

@[reducible] noncomputable def ec95076_5935_1_1073 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_196) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_196 (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_930 q p)

@[reducible] noncomputable def ec95076_5935_1_1075 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_194) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_194 (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_932 q p)

@[reducible] noncomputable def ec95076_5935_1_1076 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec95076_5935_1_65) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec95076_5935_1_65 (ec95076_5935_1_657 q p) (ec95076_5935_1_857 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1119 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec95076_5935_1_123) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec95076_5935_1_123 (ec95076_5935_1_91 q p l i P) (ec95076_5935_1_1076 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1133 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec95076_5935_1_182 (ec95076_5935_1_1119 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1158 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_256) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_256 (ec95076_5935_1_692 q p) (ec95076_5935_1_988 q p)

@[reducible] noncomputable def ec95076_5935_1_1160 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_231) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_231 ec95076_5935_1_537 (ec95076_5935_1_1034 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1183 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_232) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_232 (ec95076_5935_1_622 P) (ec95076_5935_1_1075 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1185 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_303) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_303 (ec95076_5935_1_152 q p) (ec95076_5935_1_1160 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1187 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_233) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_233 (ec95076_5935_1_661 q p) (ec95076_5935_1_1071 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1188 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_234) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_234 (ec95076_5935_1_661 q p) (ec95076_5935_1_1073 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1207 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_300) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_300 (ec95076_5935_1_154 q p l i P) (ec95076_5935_1_1187 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1213 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_295) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_295 ec95076_5935_1_537 (ec95076_5935_1_1158 q p)

@[reducible] noncomputable def ec95076_5935_1_1234 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_326) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_326 (ec95076_5935_1_152 q p) (ec95076_5935_1_1213 q p)

@[reducible] noncomputable def ec95076_5935_1_1237 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_307) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_307 (ec95076_5935_1_622 P) (ec95076_5935_1_1188 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1238 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_299) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_299 (ec95076_5935_1_692 q p) (ec95076_5935_1_1183 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1239 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_335) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_335 (ec95076_5935_1_641 P) (ec95076_5935_1_1185 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1248 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_320) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_320 (ec95076_5935_1_622 P) (ec95076_5935_1_1207 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1257 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_349) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_349 (ec95076_5935_1_473 q p l i P) (ec95076_5935_1_1239 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1262 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_340) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_340 (ec95076_5935_1_641 P) (ec95076_5935_1_1234 q p)

@[reducible] noncomputable def ec95076_5935_1_1269 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_333) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_333 (ec95076_5935_1_692 q p) (ec95076_5935_1_1237 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1271 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_367) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_367 ec95076_5935_1_45 (ec95076_5935_1_1257 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1272 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_351) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_351 (ec95076_5935_1_513 q p l i P) (ec95076_5935_1_1248 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1273 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_329) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_329 (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_1238 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1279 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_385) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_385 (ec95076_5935_1_100 i) (ec95076_5935_1_1271 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1280 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_363) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_363 (ec95076_5935_1_491 q) (ec95076_5935_1_1262 q p P)

@[reducible] noncomputable def ec95076_5935_1_1289 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_353) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_353 ec95076_5935_1_537 (ec95076_5935_1_1269 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1292 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_358) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_358 ec95076_5935_1_537 (ec95076_5935_1_1272 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1293 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_348) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_348 ec95076_5935_1_537 (ec95076_5935_1_1273 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1294 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_412) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_412 (ec95076_5935_1_370 q p l i P) (ec95076_5935_1_1279 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1295 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_383) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_383 (ec95076_5935_1_473 q p l i P) (ec95076_5935_1_1280 q p P)

@[reducible] noncomputable def ec95076_5935_1_1300 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_426) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_426 ec95076_5935_1_48 (ec95076_5935_1_1294 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1304 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_397) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_397 (ec95076_5935_1_100 i) (ec95076_5935_1_1295 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1306 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_366) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_366 (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_1289 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1308 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_441) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_441 ec95076_5935_1_44 (ec95076_5935_1_1300 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1310 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_377) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_377 (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_1292 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1311 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_425) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_425 ec95076_5935_1_45 (ec95076_5935_1_1304 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1312 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_364) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_364 (ec95076_5935_1_905 q p P) (ec95076_5935_1_1293 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1313 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_462) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_462 ec95076_5935_1_46 (ec95076_5935_1_1308 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1317 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_446) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_446 (ec95076_5935_1_370 q p l i P) (ec95076_5935_1_1311 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1321 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 189104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 189104) ec95076_5935_1_488) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 189104) ec95076_5935_1_488 (ec95076_5935_1_394 q p) (ec95076_5935_1_1313 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1323 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_382) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_382 (ec95076_5935_1_641 P) (ec95076_5935_1_1312 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1324 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_378) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_378 (ec95076_5935_1_905 q p P) (ec95076_5935_1_1306 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1326 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_466) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_466 ec95076_5935_1_47 (ec95076_5935_1_1317 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1329 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_411) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_411 (ec95076_5935_1_905 q p P) (ec95076_5935_1_1310 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1330 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_406) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_406 ec95076_5935_1_45 (ec95076_5935_1_1323 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1331 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_407) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_407 ec95076_5935_1_45 (ec95076_5935_1_1324 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1333 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 189104) ec95076_5935_1_497 (ec95076_5935_1_1321 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1347 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_481) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_481 ec95076_5935_1_48 (ec95076_5935_1_1326 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1349 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_428) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_428 ec95076_5935_1_48 (ec95076_5935_1_1330 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1350 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_434) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_434 ec95076_5935_1_48 (ec95076_5935_1_1331 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1352 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_495) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_495 ec95076_5935_1_44 (ec95076_5935_1_1347 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1355 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_424) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_424 (ec95076_5935_1_641 P) (ec95076_5935_1_1329 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1357 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_444) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_444 ec95076_5935_1_44 (ec95076_5935_1_1349 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1359 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_439) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_439 ec95076_5935_1_44 (ec95076_5935_1_1350 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1360 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_514) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_514 ec95076_5935_1_43 (ec95076_5935_1_1352 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1362 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_461) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_461 ec95076_5935_1_46 (ec95076_5935_1_1357 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1363 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_468) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_468 ec95076_5935_1_46 (ec95076_5935_1_1359 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1367 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_524) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_524 ec95076_5935_1_46 (ec95076_5935_1_1360 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1368 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_445) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_445 (ec95076_5935_1_684 q p) (ec95076_5935_1_1355 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1370 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_482) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_482 (ec95076_5935_1_394 q p) (ec95076_5935_1_1362 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1371 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_486) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_486 (ec95076_5935_1_394 q p) (ec95076_5935_1_1363 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1372 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_460) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_460 ec95076_5935_1_45 (ec95076_5935_1_1368 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1373 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_543) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_543 (ec95076_5935_1_394 q p) (ec95076_5935_1_1367 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1375 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_498) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_498 (ec95076_5935_1_409 q p) (ec95076_5935_1_1370 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1376 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_504) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_504 (ec95076_5935_1_409 q p) (ec95076_5935_1_1371 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1377 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_485) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_485 ec95076_5935_1_48 (ec95076_5935_1_1372 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1380 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_502) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_502 ec95076_5935_1_44 (ec95076_5935_1_1377 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1381 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 313200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 313200) ec95076_5935_1_576) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 313200) ec95076_5935_1_576 (ec95076_5935_1_433 q p) (ec95076_5935_1_1373 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1382 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3203956059262040591875178496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3203956059262040591875178496) ec95076_5935_1_508) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3203956059262040591875178496) ec95076_5935_1_508 (ec95076_5935_1_433 q p) (ec95076_5935_1_1375 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1383 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) ec95076_5935_1_512) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) ec95076_5935_1_512 (ec95076_5935_1_433 q p) (ec95076_5935_1_1376 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1384 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_520) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_520 ec95076_5935_1_46 (ec95076_5935_1_1380 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1385 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 313200) ec95076_5935_1_587 (ec95076_5935_1_1381 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1400 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3203956059262040591875178496) ec95076_5935_1_530 (ec95076_5935_1_1382 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1418 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1431 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_527) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_527 (ec95076_5935_1_394 q p) (ec95076_5935_1_1384 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1436 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_547) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_547 (ec95076_5935_1_409 q p) (ec95076_5935_1_1431 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1441 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) ec95076_5935_1_561) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) ec95076_5935_1_561 (ec95076_5935_1_433 q p) (ec95076_5935_1_1436 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1443 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_2312 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_393 q p l i P

@[reducible] noncomputable def ec95076_5935_1_2313 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_703 q p l i P

@[reducible] noncomputable def ec95076_5935_1_2314 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec95076_5935_1_11) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_489 q p l i P

@[reducible] noncomputable def ec95076_5935_1_2318 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_91 q p l i P

@[reducible] noncomputable def ec95076_5935_1_2320 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_339 q p l i P

@[reducible] noncomputable def ec95076_5935_1_2324 :
    (q : Nat) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p) → Nat → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_494 q p l i P

@[reducible] noncomputable def ec95076_6915_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 964) (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20672) (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488) (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_6 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec95076_6915_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188) (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_9 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p

@[reducible] noncomputable def ec95076_6915_1_10 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) ec95076_6915_1_0 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_6915_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec95076_6915_1_0

@[reducible] noncomputable def ec95076_6915_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_6915_1_2

@[reducible] noncomputable def ec95076_6915_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20672) ec95076_6915_1_3

@[reducible] noncomputable def ec95076_6915_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188) ec95076_6915_1_7

@[reducible] noncomputable def ec95076_6915_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) ec95076_6915_1_5

@[reducible] noncomputable def ec95076_6915_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_6915_1_0

@[reducible] noncomputable def ec95076_6915_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 964) ec95076_6915_1_1

@[reducible] noncomputable def ec95076_6915_1_22 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_6915_1_6 q p)

@[reducible] noncomputable def ec95076_6915_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488) ec95076_6915_1_4

@[reducible] noncomputable def ec95076_6915_1_26 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @Nat.cast Real Real.instNatCast (ec95076_6915_1_9 q p)

@[reducible] noncomputable def ec95076_6915_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) ec95076_6915_1_18

@[reducible] noncomputable def ec95076_6915_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 964) ec95076_6915_1_20

@[reducible] noncomputable def ec95076_6915_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188) ec95076_6915_1_16

@[reducible] noncomputable def ec95076_6915_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20672) ec95076_6915_1_15

@[reducible] noncomputable def ec95076_6915_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_6915_1_19

@[reducible] noncomputable def ec95076_6915_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488) ec95076_6915_1_23

@[reducible] noncomputable def ec95076_6915_1_50 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_6915_1_26 q p)

@[reducible] noncomputable def ec95076_6915_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20672) ec95076_6915_1_38

@[reducible] noncomputable def ec95076_6915_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec95076_6915_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec95076_6915_1_80 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 964) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 964) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 964) (nat_lit 1) ec95076_6915_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 964))

@[reducible] noncomputable def ec95076_6915_1_81 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488) (nat_lit 1) ec95076_6915_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 488))

@[reducible] noncomputable def ec95076_6915_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec95076_6915_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec95076_6915_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) ec95076_6915_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))

@[reducible] noncomputable def ec95076_6915_1_116 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_91 (ec95076_6915_1_6 q p)

@[reducible] noncomputable def ec95076_6915_1_126 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_116 q p ec95076_6915_1_11

@[reducible] noncomputable def ec95076_6915_1_127 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_116 q p ec95076_6915_1_17

@[reducible] noncomputable def ec95076_6915_1_128 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_116 q p ec95076_6915_1_12

@[reducible] noncomputable def ec95076_6915_1_130 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_6915_1_128 q p)

@[reducible] noncomputable def ec95076_6915_1_131 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_6915_1_127 q p)

@[reducible] noncomputable def ec95076_6915_1_132 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_6915_1_126 q p)

@[reducible] noncomputable def ec95076_6915_1_133 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_8 (ec95076_6915_1_126 q p)

@[reducible] noncomputable def ec95076_6915_1_138 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_8 (ec95076_6915_1_128 q p)

@[reducible] noncomputable def ec95076_6915_1_139 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_6915_1_133 q p)

@[reducible] noncomputable def ec95076_6915_1_141 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_6915_1_138 q p)

@[reducible] noncomputable def ec95076_6915_1_152 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188) (nat_lit 1) (ec95076_6915_1_141 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 188))

@[reducible] noncomputable def ec95076_6915_1_153 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20672) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20672) (nat_lit 1) (ec95076_6915_1_141 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20672))

@[reducible] noncomputable def ec95076_6915_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_6915_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec95076_6915_1_2 ec95076_6915_1_122 ec95076_6915_1_78

@[reducible] noncomputable def ec95076_6915_1_158 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) ec95076_6915_1_5) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) ec95076_6915_1_5 (ec95076_6915_1_130 q p) ec95076_6915_1_88

@[reducible] noncomputable def ec95076_6915_1_159 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 964) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 964) ec95076_6915_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 964) ec95076_6915_1_1 (ec95076_6915_1_132 q p) ec95076_6915_1_80

@[reducible] noncomputable def ec95076_6915_1_160 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_6915_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_10 (ec95076_6915_1_131 q p) ec95076_6915_1_83

@[reducible] noncomputable def ec95076_6915_1_161 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488) ec95076_6915_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488) ec95076_6915_1_4 (ec95076_6915_1_139 q p) ec95076_6915_1_81

@[reducible] noncomputable def ec95076_6915_1_162 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20672) ec95076_6915_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20672) ec95076_6915_1_3 ec95076_6915_1_24 (ec95076_6915_1_153 q p)

@[reducible] noncomputable def ec95076_6915_1_163 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188) ec95076_6915_1_7) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188) ec95076_6915_1_7 ec95076_6915_1_24 (ec95076_6915_1_152 q p)

@[reducible] noncomputable def ec95076_6915_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_6915_1_13 ec95076_6915_1_156

@[reducible] noncomputable def ec95076_6915_1_169 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_6915_1_19) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec95076_6915_1_19 (ec95076_6915_1_22 q p) (ec95076_6915_1_160 q p)

@[reducible] noncomputable def ec95076_6915_1_170 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 964) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 964) ec95076_6915_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 964) ec95076_6915_1_20 (ec95076_6915_1_22 q p) (ec95076_6915_1_159 q p)

@[reducible] noncomputable def ec95076_6915_1_171 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) ec95076_6915_1_18) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) ec95076_6915_1_18 (ec95076_6915_1_22 q p) (ec95076_6915_1_158 q p)

@[reducible] noncomputable def ec95076_6915_1_172 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec95076_6915_1_138 q p) (ec95076_6915_1_126 q p)

@[reducible] noncomputable def ec95076_6915_1_173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_6915_1_0) :=
  ec95076_6915_1_10 ec95076_6915_1_157 ec95076_6915_1_83

@[reducible] noncomputable def ec95076_6915_1_174 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_6915_1_138 q p) (ec95076_6915_1_133 q p)

@[reducible] noncomputable def ec95076_6915_1_175 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_6915_1_174 q p)

@[reducible] noncomputable def ec95076_6915_1_182 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p)

@[reducible] noncomputable def ec95076_6915_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_6915_1_19 ec95076_6915_1_173

@[reducible] noncomputable def ec95076_6915_1_184 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p)

@[reducible] noncomputable def ec95076_6915_1_194 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p)

@[reducible] noncomputable def ec95076_6915_1_197 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488) ec95076_6915_1_23) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488) ec95076_6915_1_23 (ec95076_6915_1_132 q p) (ec95076_6915_1_161 q p)

@[reducible] noncomputable def ec95076_6915_1_198 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188) ec95076_6915_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188) ec95076_6915_1_16 (ec95076_6915_1_130 q p) (ec95076_6915_1_163 q p)

@[reducible] noncomputable def ec95076_6915_1_199 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20672) ec95076_6915_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20672) ec95076_6915_1_15 (ec95076_6915_1_139 q p) (ec95076_6915_1_162 q p)

@[reducible] noncomputable def ec95076_6915_1_200 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p)

@[reducible] noncomputable def ec95076_6915_1_209 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p)

@[reducible] noncomputable def ec95076_6915_1_212 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20672) ec95076_6915_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20672) ec95076_6915_1_38 (ec95076_6915_1_175 q p) (ec95076_6915_1_199 q p)

@[reducible] noncomputable def ec95076_6915_1_216 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p)

@[reducible] noncomputable def ec95076_6915_1_243 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_127 q p

@[reducible] noncomputable def ec95076_6915_1_245 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_6915_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_160 q p

@[reducible] noncomputable def ec95076_6915_1_247 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_141 q p

@[reducible] noncomputable def ec95076_6915_1_248 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_139 q p

@[reducible] noncomputable def ec95076_6915_1_249 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_131 q p

@[reducible] noncomputable def ec95076_6915_1_251 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_22 q p

@[reducible] noncomputable def ec95076_6915_1_255 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_6 q p

@[reducible] noncomputable def ec95076_6915_1_256 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_174 q p

@[reducible] noncomputable def ec95076_6915_1_259 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_216 q p

@[reducible] noncomputable def ec95076_6915_1_260 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20672) ec95076_6915_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_199 q p

@[reducible] noncomputable def ec95076_6915_1_262 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_175 q p

@[reducible] noncomputable def ec95076_6915_1_263 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_184 q p

@[reducible] noncomputable def ec95076_7715_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272264) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25548) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_19 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec95076_7715_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25532) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352192) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9140128) (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_7715_1_25

@[reducible] noncomputable def ec95076_7715_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_12

@[reducible] noncomputable def ec95076_7715_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_7715_1_8

@[reducible] noncomputable def ec95076_7715_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272264) ec95076_7715_1_2

@[reducible] noncomputable def ec95076_7715_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352192) ec95076_7715_1_22

@[reducible] noncomputable def ec95076_7715_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_7715_1_15

@[reducible] noncomputable def ec95076_7715_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) ec95076_7715_1_13

@[reducible] noncomputable def ec95076_7715_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_7715_1_6

@[reducible] noncomputable def ec95076_7715_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_4

@[reducible] noncomputable def ec95076_7715_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_1

@[reducible] noncomputable def ec95076_7715_1_48 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_7715_1_6 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_7715_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec95076_7715_1_6

@[reducible] noncomputable def ec95076_7715_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25548) ec95076_7715_1_16

@[reducible] noncomputable def ec95076_7715_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9140128) ec95076_7715_1_28

@[reducible] noncomputable def ec95076_7715_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_7715_1_14

@[reducible] noncomputable def ec95076_7715_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_7715_1_18

@[reducible] noncomputable def ec95076_7715_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_7715_1_7

@[reducible] noncomputable def ec95076_7715_1_57 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_19 q p)

@[reducible] noncomputable def ec95076_7715_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25532) ec95076_7715_1_21

@[reducible] noncomputable def ec95076_7715_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_7715_1_3

@[reducible] noncomputable def ec95076_7715_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_7715_1_53

@[reducible] noncomputable def ec95076_7715_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25532) ec95076_7715_1_58

@[reducible] noncomputable def ec95076_7715_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_7715_1_33

@[reducible] noncomputable def ec95076_7715_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) ec95076_7715_1_42

@[reducible] noncomputable def ec95076_7715_1_75 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec95076_7715_1_57 q p)

@[reducible] noncomputable def ec95076_7715_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_46

@[reducible] noncomputable def ec95076_7715_1_79 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120) (ec95076_7715_1_57 q p)

@[reducible] noncomputable def ec95076_7715_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_34

@[reducible] noncomputable def ec95076_7715_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_7715_1_60

@[reducible] noncomputable def ec95076_7715_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_7715_1_56

@[reducible] noncomputable def ec95076_7715_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_7715_1_43

@[reducible] noncomputable def ec95076_7715_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352192) ec95076_7715_1_40

@[reducible] noncomputable def ec95076_7715_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25548) ec95076_7715_1_50

@[reducible] noncomputable def ec95076_7715_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9140128) ec95076_7715_1_52

@[reducible] noncomputable def ec95076_7715_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272264) ec95076_7715_1_39

@[reducible] noncomputable def ec95076_7715_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_7715_1_41

@[reducible] noncomputable def ec95076_7715_1_91 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec95076_7715_1_57 q p)

@[reducible] noncomputable def ec95076_7715_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_44

@[reducible] noncomputable def ec95076_7715_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_7715_1_35

@[reducible] noncomputable def ec95076_7715_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_92

@[reducible] noncomputable def ec95076_7715_1_124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_7715_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_7715_1_84

@[reducible] noncomputable def ec95076_7715_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352192) ec95076_7715_1_85

@[reducible] noncomputable def ec95076_7715_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_80

@[reducible] noncomputable def ec95076_7715_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25548) ec95076_7715_1_86

@[reducible] noncomputable def ec95076_7715_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_78

@[reducible] noncomputable def ec95076_7715_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272264) ec95076_7715_1_88

@[reducible] noncomputable def ec95076_7715_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_7715_1_73

@[reducible] noncomputable def ec95076_7715_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_7715_1_90

@[reducible] noncomputable def ec95076_7715_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_121

@[reducible] noncomputable def ec95076_7715_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248))

@[reducible] noncomputable def ec95076_7715_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25532) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25532) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25532))

@[reducible] noncomputable def ec95076_7715_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9556))

@[reducible] noncomputable def ec95076_7715_1_176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec95076_7715_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 789776))

@[reducible] noncomputable def ec95076_7715_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352192) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352192) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4352192))

@[reducible] noncomputable def ec95076_7715_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25548) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25548) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25548))

@[reducible] noncomputable def ec95076_7715_1_187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680564733841876927369471072632565661696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680564733841876927369471072632565661696) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680564733841876927369471072632565661696))

@[reducible] noncomputable def ec95076_7715_1_189 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532))

@[reducible] noncomputable def ec95076_7715_1_195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272264) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272264) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 272264))

@[reducible] noncomputable def ec95076_7715_1_198 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312))

@[reducible] noncomputable def ec95076_7715_1_203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9140128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9140128) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9140128) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9140128))

@[reducible] noncomputable def ec95076_7715_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec95076_7715_1_207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956))

@[reducible] noncomputable def ec95076_7715_1_210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50990672))

@[reducible] noncomputable def ec95076_7715_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468))

@[reducible] noncomputable def ec95076_7715_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_129

@[reducible] noncomputable def ec95076_7715_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_135

@[reducible] noncomputable def ec95076_7715_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_170

@[reducible] noncomputable def ec95076_7715_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_213

@[reducible] noncomputable def ec95076_7715_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_212

@[reducible] noncomputable def ec95076_7715_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_235

@[reducible] noncomputable def ec95076_7715_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_256

@[reducible] noncomputable def ec95076_7715_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_232

@[reducible] noncomputable def ec95076_7715_1_295 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_218 (ec95076_7715_1_19 q p)

@[reducible] noncomputable def ec95076_7715_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_278

@[reducible] noncomputable def ec95076_7715_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_282

@[reducible] noncomputable def ec95076_7715_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_311

@[reducible] noncomputable def ec95076_7715_1_329 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_304

@[reducible] noncomputable def ec95076_7715_1_331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_7715_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec95076_7715_1_8 ec95076_7715_1_30 ec95076_7715_1_198

@[reducible] noncomputable def ec95076_7715_1_333 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_295 q p ec95076_7715_1_59

@[reducible] noncomputable def ec95076_7715_1_334 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_295 q p ec95076_7715_1_38

@[reducible] noncomputable def ec95076_7715_1_335 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_295 q p ec95076_7715_1_36

@[reducible] noncomputable def ec95076_7715_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_7715_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_7715_1_15 ec95076_7715_1_32 ec95076_7715_1_211

@[reducible] noncomputable def ec95076_7715_1_337 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_295 q p ec95076_7715_1_49

@[reducible] noncomputable def ec95076_7715_1_338 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_7715_1_6) :=
  ec95076_7715_1_48 ec95076_7715_1_32 ec95076_7715_1_207

@[reducible] noncomputable def ec95076_7715_1_339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_329

@[reducible] noncomputable def ec95076_7715_1_342 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Fin ec95076_7715_1_45 → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec95076_7715_1_45 → Real) P

@[reducible] noncomputable def ec95076_7715_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_325

@[reducible] noncomputable def ec95076_7715_1_346 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_7715_1_6) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_48 (ec95076_7715_1_57 q p) ec95076_7715_1_207

@[reducible] noncomputable def ec95076_7715_1_347 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_7715_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) ec95076_7715_1_3 (ec95076_7715_1_57 q p) ec95076_7715_1_171

@[reducible] noncomputable def ec95076_7715_1_348 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_337 q p)

@[reducible] noncomputable def ec95076_7715_1_349 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_334 q p)

@[reducible] noncomputable def ec95076_7715_1_350 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_335 q p)

@[reducible] noncomputable def ec95076_7715_1_352 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_333 q p)

@[reducible] noncomputable def ec95076_7715_1_356 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_20 (ec95076_7715_1_334 q p)

@[reducible] noncomputable def ec95076_7715_1_361 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_20 (ec95076_7715_1_337 q p)

@[reducible] noncomputable def ec95076_7715_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_345

@[reducible] noncomputable def ec95076_7715_1_363 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_20 (ec95076_7715_1_335 q p)

@[reducible] noncomputable def ec95076_7715_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_339

@[reducible] noncomputable def ec95076_7715_1_366 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_7715_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) ec95076_7715_1_25 ec95076_7715_1_118 ec95076_7715_1_175

@[reducible] noncomputable def ec95076_7715_1_367 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_7715_1_352 q p)

@[reducible] noncomputable def ec95076_7715_1_368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272264) ec95076_7715_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272264) ec95076_7715_1_2 ec95076_7715_1_118 ec95076_7715_1_195

@[reducible] noncomputable def ec95076_7715_1_369 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_7715_1_349 q p)

@[reducible] noncomputable def ec95076_7715_1_370 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_7715_1_350 q p)

@[reducible] noncomputable def ec95076_7715_1_374 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_361 q p)

@[reducible] noncomputable def ec95076_7715_1_375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_362

@[reducible] noncomputable def ec95076_7715_1_378 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_356 q p)

@[reducible] noncomputable def ec95076_7715_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_364

@[reducible] noncomputable def ec95076_7715_1_380 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_363 q p)

@[reducible] noncomputable def ec95076_7715_1_385 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec95076_7715_1_356 q p)

@[reducible] noncomputable def ec95076_7715_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_375

@[reducible] noncomputable def ec95076_7715_1_388 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_7715_1_378 q p)

@[reducible] noncomputable def ec95076_7715_1_391 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219488) (nat_lit 1) (ec95076_7715_1_350 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 219488))

@[reducible] noncomputable def ec95076_7715_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_379

@[reducible] noncomputable def ec95076_7715_1_413 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_387

@[reducible] noncomputable def ec95076_7715_1_418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_399

@[reducible] noncomputable def ec95076_7715_1_432 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_7715_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec95076_7715_1_35 ec95076_7715_1_31 ec95076_7715_1_331

@[reducible] noncomputable def ec95076_7715_1_434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_7715_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_7715_1_41 ec95076_7715_1_29 ec95076_7715_1_336

@[reducible] noncomputable def ec95076_7715_1_435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_418

@[reducible] noncomputable def ec95076_7715_1_447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_435

@[reducible] noncomputable def ec95076_7715_1_454 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_447

@[reducible] noncomputable def ec95076_7715_1_462 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_1 ec95076_7715_1_344 ec95076_7715_1_210

@[reducible] noncomputable def ec95076_7715_1_463 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_7715_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec95076_7715_1_14 ec95076_7715_1_344 ec95076_7715_1_176

@[reducible] noncomputable def ec95076_7715_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) ec95076_7715_1_4 ec95076_7715_1_344 ec95076_7715_1_180

@[reducible] noncomputable def ec95076_7715_1_468 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) ec95076_7715_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219488) ec95076_7715_1_13 ec95076_7715_1_66 (ec95076_7715_1_391 q p)

@[reducible] noncomputable def ec95076_7715_1_469 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25548) ec95076_7715_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25548) ec95076_7715_1_16 (ec95076_7715_1_350 q p) ec95076_7715_1_184

@[reducible] noncomputable def ec95076_7715_1_470 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9140128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9140128) ec95076_7715_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9140128) ec95076_7715_1_28 (ec95076_7715_1_352 q p) ec95076_7715_1_203

@[reducible] noncomputable def ec95076_7715_1_477 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec95076_7715_1_94 ec95076_7715_1_432

@[reducible] noncomputable def ec95076_7715_1_485 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_7715_1_7) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) ec95076_7715_1_7 (ec95076_7715_1_378 q p) ec95076_7715_1_189

@[reducible] noncomputable def ec95076_7715_1_496 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_342 P (@ec95076_7715_1_83 (nat_lit 0) (@ec95076_7715_1_221 (nat_lit 0)))

@[reducible] noncomputable def ec95076_7715_1_501 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_7715_1_90) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_7715_1_90 ec95076_7715_1_30 ec95076_7715_1_434

@[reducible] noncomputable def ec95076_7715_1_502 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_496 P)

@[reducible] noncomputable def ec95076_7715_1_506 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_7715_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_7715_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec95076_7715_1_43 ec95076_7715_1_471

@[reducible] noncomputable def ec95076_7715_1_518 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_7715_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec95076_7715_1_53 ec95076_7715_1_31 ec95076_7715_1_463

@[reducible] noncomputable def ec95076_7715_1_519 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_7715_1_378 q p) ec95076_7715_1_360

@[reducible] noncomputable def ec95076_7715_1_526 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) ec95076_7715_1_42) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219488) ec95076_7715_1_42 (ec95076_7715_1_57 q p) (ec95076_7715_1_468 q p)

@[reducible] noncomputable def ec95076_7715_1_528 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9140128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9140128) ec95076_7715_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9140128) ec95076_7715_1_52 (ec95076_7715_1_57 q p) (ec95076_7715_1_470 q p)

@[reducible] noncomputable def ec95076_7715_1_531 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_7715_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) ec95076_7715_1_60 (ec95076_7715_1_349 q p) (ec95076_7715_1_347 q p)

@[reducible] noncomputable def ec95076_7715_1_537 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_7715_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec95076_7715_1_18 ec95076_7715_1_460 ec95076_7715_1_205

@[reducible] noncomputable def ec95076_7715_1_538 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272264) ec95076_7715_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272264) ec95076_7715_1_39 ec95076_7715_1_344 ec95076_7715_1_368

@[reducible] noncomputable def ec95076_7715_1_539 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_7715_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) ec95076_7715_1_33 ec95076_7715_1_344 ec95076_7715_1_366

@[reducible] noncomputable def ec95076_7715_1_540 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec95076_7715_1_361 q p) (ec95076_7715_1_335 q p)

@[reducible] noncomputable def ec95076_7715_1_549 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_7715_1_143 ec95076_7715_1_501

@[reducible] noncomputable def ec95076_7715_1_550 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_77 (ec95076_7715_1_361 q p) (ec95076_7715_1_363 q p))

@[reducible] noncomputable def ec95076_7715_1_564 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec95076_7715_1_71 ec95076_7715_1_518

@[reducible] noncomputable def ec95076_7715_1_581 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9140128) ec95076_7715_1_87 (ec95076_7715_1_528 q p)

@[reducible] noncomputable def ec95076_7715_1_586 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 219488) ec95076_7715_1_74 (ec95076_7715_1_526 q p)

@[reducible] noncomputable def ec95076_7715_1_587 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_7715_1_54 ec95076_7715_1_537

@[reducible] noncomputable def ec95076_7715_1_599 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73248) ec95076_7715_1_81 (ec95076_7715_1_531 q p)

@[reducible] noncomputable def ec95076_7715_1_620 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_7715_1_43) :=
  ec95076_7715_1_506 ec95076_7715_1_338

@[reducible] noncomputable def ec95076_7715_1_623 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_7715_1_43) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_506 (ec95076_7715_1_346 q p)

@[reducible] noncomputable def ec95076_7715_1_625 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_7715_1_350 q p) (ec95076_7715_1_502 P)

@[reducible] noncomputable def ec95076_7715_1_629 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_77 (ec95076_7715_1_335 q p) (ec95076_7715_1_496 P)

@[reducible] noncomputable def ec95076_7715_1_636 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_7715_1_56) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) ec95076_7715_1_56 (ec95076_7715_1_349 q p) (ec95076_7715_1_485 q p)

@[reducible] noncomputable def ec95076_7715_1_639 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_629 q p P)

@[reducible] noncomputable def ec95076_7715_1_643 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_7715_1_639 q p P)

@[reducible] noncomputable def ec95076_7715_1_648 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec95076_7715_1_124 ec95076_7715_1_620

@[reducible] noncomputable def ec95076_7715_1_652 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_124 (ec95076_7715_1_623 q p)

@[reducible] noncomputable def ec95076_7715_1_663 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8532) ec95076_7715_1_82 (ec95076_7715_1_636 q p)

@[reducible] noncomputable def ec95076_7715_1_671 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) ec95076_7715_1_44 ec95076_7715_1_471 ec95076_7715_1_466

@[reducible] noncomputable def ec95076_7715_1_677 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_7715_1_73) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) ec95076_7715_1_73 (ec95076_7715_1_378 q p) ec95076_7715_1_539

@[reducible] noncomputable def ec95076_7715_1_679 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25548) ec95076_7715_1_50) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25548) ec95076_7715_1_50 (ec95076_7715_1_502 P) (ec95076_7715_1_469 q p)

@[reducible] noncomputable def ec95076_7715_1_687 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9556) ec95076_7715_1_141 (ec95076_7715_1_677 q p)

@[reducible] noncomputable def ec95076_7715_1_728 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec95076_7715_1_77 (@Neg.neg Real Real.instNeg (ec95076_7715_1_335 q p)) (ec95076_7715_1_496 P)) (ec95076_7715_1_342 P (@ec95076_7715_1_83 (nat_lit 1) (@ec95076_7715_1_221 (nat_lit 1)))))

@[reducible] noncomputable def ec95076_7715_1_731 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_728 q p P)

@[reducible] noncomputable def ec95076_7715_1_732 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_7715_1_731 q p P)

@[reducible] noncomputable def ec95076_7715_1_740 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25532) ec95076_7715_1_21) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25532) ec95076_7715_1_21 (ec95076_7715_1_731 q p P) ec95076_7715_1_172

@[reducible] noncomputable def ec95076_7715_1_746 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_7715_1_352 q p) (ec95076_7715_1_731 q p P)

@[reducible] noncomputable def ec95076_7715_1_747 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_77 (ec95076_7715_1_333 q p) (ec95076_7715_1_728 q p P)

@[reducible] noncomputable def ec95076_7715_1_749 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real → Prop :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec95076_7715_1_747 q p P)

@[reducible] noncomputable def ec95076_7715_1_750 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_747 q p P)

@[reducible] noncomputable def ec95076_7715_1_752 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_92) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) ec95076_7715_1_92 (ec95076_7715_1_639 q p P) ec95076_7715_1_671

@[reducible] noncomputable def ec95076_7715_1_759 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25548) ec95076_7715_1_86) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25548) ec95076_7715_1_86 (ec95076_7715_1_639 q p P) (ec95076_7715_1_679 q p P)

@[reducible] noncomputable def ec95076_7715_1_760 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352192) ec95076_7715_1_22) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352192) ec95076_7715_1_22 (ec95076_7715_1_750 q p P) ec95076_7715_1_183

@[reducible] noncomputable def ec95076_7715_1_765 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25548) ec95076_7715_1_134 (ec95076_7715_1_759 q p P)

@[reducible] noncomputable def ec95076_7715_1_775 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_77 (ec95076_7715_1_540 q p) (ec95076_7715_1_728 q p P)

@[reducible] noncomputable def ec95076_7715_1_777 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_7715_1_775 q p P)

@[reducible] noncomputable def ec95076_7715_1_778 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_7715_1_775 q p P)

@[reducible] noncomputable def ec95076_7715_1_780 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_121) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) ec95076_7715_1_121 (ec95076_7715_1_350 q p) (ec95076_7715_1_752 q p P)

@[reducible] noncomputable def ec95076_7715_1_783 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352192) ec95076_7715_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352192) ec95076_7715_1_40 (ec95076_7715_1_352 q p) (ec95076_7715_1_760 q p P)

@[reducible] noncomputable def ec95076_7715_1_786 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_7715_1_778 q p P) ec95076_7715_1_365

@[reducible] noncomputable def ec95076_7715_1_788 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272264) ec95076_7715_1_88) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272264) ec95076_7715_1_88 (ec95076_7715_1_750 q p P) ec95076_7715_1_538

@[reducible] noncomputable def ec95076_7715_1_790 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25532) ec95076_7715_1_58) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25532) ec95076_7715_1_58 (ec95076_7715_1_639 q p P) (ec95076_7715_1_740 q p P)

@[reducible] noncomputable def ec95076_7715_1_794 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 272264) ec95076_7715_1_138 (ec95076_7715_1_788 q p P)

@[reducible] noncomputable def ec95076_7715_1_801 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_46) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_46 (ec95076_7715_1_778 q p P) ec95076_7715_1_462

@[reducible] noncomputable def ec95076_7715_1_803 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25532) ec95076_7715_1_72 (ec95076_7715_1_790 q p P)

@[reducible] noncomputable def ec95076_7715_1_811 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_89 (ec95076_7715_1_496 P) (ec95076_7715_1_775 q p P)

@[reducible] noncomputable def ec95076_7715_1_815 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_170) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) ec95076_7715_1_170 (ec95076_7715_1_502 P) (ec95076_7715_1_780 q p P)

@[reducible] noncomputable def ec95076_7715_1_816 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680564733841876927369471072632565661696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_12) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_12 (ec95076_7715_1_811 q p P) ec95076_7715_1_187

@[reducible] noncomputable def ec95076_7715_1_823 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_89 (ec95076_7715_1_811 q p P) (ec95076_7715_1_356 q p)

@[reducible] noncomputable def ec95076_7715_1_825 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680564733841876927369471072632565661696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_34) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_34 (ec95076_7715_1_356 q p) (ec95076_7715_1_816 q p P)

@[reducible] noncomputable def ec95076_7715_1_828 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_78) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_78 (ec95076_7715_1_550 q p) (ec95076_7715_1_801 q p P)

@[reducible] noncomputable def ec95076_7715_1_834 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680564733841876927369471072632565661696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_80) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_80 (ec95076_7715_1_496 P) (ec95076_7715_1_825 q p P)

@[reducible] noncomputable def ec95076_7715_1_835 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_135) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_135 (ec95076_7715_1_374 q p) (ec95076_7715_1_828 q p P)

@[reducible] noncomputable def ec95076_7715_1_837 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352192) ec95076_7715_1_85) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352192) ec95076_7715_1_85 (ec95076_7715_1_731 q p P) (ec95076_7715_1_783 q p P)

@[reducible] noncomputable def ec95076_7715_1_841 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4352192) ec95076_7715_1_128 (ec95076_7715_1_837 q p P)

@[reducible] noncomputable def ec95076_7715_1_848 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_213) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_213 (ec95076_7715_1_380 q p) (ec95076_7715_1_835 q p P)

@[reducible] noncomputable def ec95076_7715_1_851 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_235) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_235 (ec95076_7715_1_348 q p) (ec95076_7715_1_848 q p P)

@[reducible] noncomputable def ec95076_7715_1_853 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_232) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) ec95076_7715_1_232 (ec95076_7715_1_750 q p P) (ec95076_7715_1_815 q p P)

@[reducible] noncomputable def ec95076_7715_1_856 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_282) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) ec95076_7715_1_282 ec95076_7715_1_32 (ec95076_7715_1_853 q p P)

@[reducible] noncomputable def ec95076_7715_1_858 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_278) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_278 ec95076_7715_1_471 (ec95076_7715_1_851 q p P)

@[reducible] noncomputable def ec95076_7715_1_859 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_311) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) ec95076_7715_1_311 (ec95076_7715_1_352 q p) (ec95076_7715_1_856 q p P)

@[reducible] noncomputable def ec95076_7715_1_860 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_304) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_304 (ec95076_7715_1_350 q p) (ec95076_7715_1_858 q p P)

@[reducible] noncomputable def ec95076_7715_1_861 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_325) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) ec95076_7715_1_325 ec95076_7715_1_29 (ec95076_7715_1_859 q p P)

@[reducible] noncomputable def ec95076_7715_1_863 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680564733841876927369471072632565661696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_129) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_129 (ec95076_7715_1_775 q p P) (ec95076_7715_1_834 q p P)

@[reducible] noncomputable def ec95076_7715_1_868 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_345) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) ec95076_7715_1_345 (ec95076_7715_1_731 q p P) (ec95076_7715_1_861 q p P)

@[reducible] noncomputable def ec95076_7715_1_871 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_329) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_329 (ec95076_7715_1_750 q p P) (ec95076_7715_1_860 q p P)

@[reducible] noncomputable def ec95076_7715_1_873 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_362) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) ec95076_7715_1_362 ec95076_7715_1_30 (ec95076_7715_1_868 q p P)

@[reducible] noncomputable def ec95076_7715_1_874 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680564733841876927369471072632565661696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_212) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_212 (ec95076_7715_1_747 q p P) (ec95076_7715_1_863 q p P)

@[reducible] noncomputable def ec95076_7715_1_875 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_339) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_339 ec95076_7715_1_32 (ec95076_7715_1_871 q p P)

@[reducible] noncomputable def ec95076_7715_1_876 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_375) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) ec95076_7715_1_375 (ec95076_7715_1_57 q p) (ec95076_7715_1_873 q p P)

@[reducible] noncomputable def ec95076_7715_1_878 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_364) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_364 (ec95076_7715_1_352 q p) (ec95076_7715_1_875 q p P)

@[reducible] noncomputable def ec95076_7715_1_879 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) ec95076_7715_1_387) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) ec95076_7715_1_387 ec95076_7715_1_31 (ec95076_7715_1_876 q p P)

@[reducible] noncomputable def ec95076_7715_1_882 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P)

@[reducible] noncomputable def ec95076_7715_1_895 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_379) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_379 (ec95076_7715_1_731 q p P) (ec95076_7715_1_878 q p P)

@[reducible] noncomputable def ec95076_7715_1_896 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_399) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_399 ec95076_7715_1_29 (ec95076_7715_1_895 q p P)

@[reducible] noncomputable def ec95076_7715_1_898 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_418) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_418 ec95076_7715_1_30 (ec95076_7715_1_896 q p P)

@[reducible] noncomputable def ec95076_7715_1_899 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680564733841876927369471072632565661696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_256) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_256 (ec95076_7715_1_823 q p P) (ec95076_7715_1_874 q p P)

@[reducible] noncomputable def ec95076_7715_1_903 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)

@[reducible] noncomputable def ec95076_7715_1_912 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_435) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_435 (ec95076_7715_1_57 q p) (ec95076_7715_1_898 q p P)

@[reducible] noncomputable def ec95076_7715_1_914 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50990672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50990672) ec95076_7715_1_447) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50990672) ec95076_7715_1_447 ec95076_7715_1_31 (ec95076_7715_1_912 q p P)

@[reducible] noncomputable def ec95076_7715_1_916 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50990672) ec95076_7715_1_454 (ec95076_7715_1_914 q p P)

@[reducible] noncomputable def ec95076_7715_1_1307 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_352 q p

@[reducible] noncomputable def ec95076_7715_1_1312 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_639 q p P

@[reducible] noncomputable def ec95076_7715_1_1313 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352192) ec95076_7715_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_783 q p P

@[reducible] noncomputable def ec95076_7715_1_1317 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_732 q p P

@[reducible] noncomputable def ec95076_7715_1_1319 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_731 q p P

@[reducible] noncomputable def ec95076_7715_1_1326 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_794 q p P

@[reducible] noncomputable def ec95076_7715_1_1327 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_777 q p P

@[reducible] noncomputable def ec95076_7715_1_1330 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real → Prop :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_749 q p P

@[reducible] noncomputable def ec95076_7715_1_1331 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_629 q p P

@[reducible] noncomputable def ec95076_7715_1_1332 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_841 q p P

@[reducible] noncomputable def ec95076_7715_1_1334 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_823 q p P

@[reducible] noncomputable def ec95076_7715_1_1342 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_747 q p P

@[reducible] noncomputable def ec95076_7715_1_1343 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_728 q p P

@[reducible] noncomputable def ec95076_7715_1_1344 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_750 q p P

@[reducible] noncomputable def ec95076_8674_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec95076_8674_1_3 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec95076_8674_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) (nat_lit 1)

@[reducible] noncomputable def ec95076_8674_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_5

@[reducible] noncomputable def ec95076_8674_1_22 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_8674_1_3 q p)

@[reducible] noncomputable def ec95076_8674_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_8674_1_0

@[reducible] noncomputable def ec95076_8674_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_15

@[reducible] noncomputable def ec95076_8674_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_31

@[reducible] noncomputable def ec95076_8674_1_38 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec95076_8674_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec95076_8674_1_39 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) (nat_lit 1) ec95076_8674_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94928))

@[reducible] noncomputable def ec95076_8674_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_35

@[reducible] noncomputable def ec95076_8674_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_40

@[reducible] noncomputable def ec95076_8674_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_43

@[reducible] noncomputable def ec95076_8674_1_46 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_41 (ec95076_8674_1_3 q p)

@[reducible] noncomputable def ec95076_8674_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_45

@[reducible] noncomputable def ec95076_8674_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_47

@[reducible] noncomputable def ec95076_8674_1_51 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_46 q p ec95076_8674_1_18

@[reducible] noncomputable def ec95076_8674_1_52 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_46 q p ec95076_8674_1_21

@[reducible] noncomputable def ec95076_8674_1_53 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_46 q p ec95076_8674_1_16

@[reducible] noncomputable def ec95076_8674_1_54 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_46 q p ec95076_8674_1_19

@[reducible] noncomputable def ec95076_8674_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_49

@[reducible] noncomputable def ec95076_8674_1_58 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_8674_1_53 q p)

@[reducible] noncomputable def ec95076_8674_1_59 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_8674_1_51 q p)

@[reducible] noncomputable def ec95076_8674_1_60 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_8674_1_52 q p)

@[reducible] noncomputable def ec95076_8674_1_61 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_8674_1_54 q p)

@[reducible] noncomputable def ec95076_8674_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_56

@[reducible] noncomputable def ec95076_8674_1_63 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_1 (ec95076_8674_1_52 q p)

@[reducible] noncomputable def ec95076_8674_1_64 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_1 (ec95076_8674_1_53 q p)

@[reducible] noncomputable def ec95076_8674_1_65 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_1 (ec95076_8674_1_51 q p)

@[reducible] noncomputable def ec95076_8674_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_5 ec95076_8674_1_32 ec95076_8674_1_39

@[reducible] noncomputable def ec95076_8674_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_62

@[reducible] noncomputable def ec95076_8674_1_68 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_8674_1_63 q p)

@[reducible] noncomputable def ec95076_8674_1_69 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_8674_1_65 q p)

@[reducible] noncomputable def ec95076_8674_1_70 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_8674_1_64 q p)

@[reducible] noncomputable def ec95076_8674_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_67

@[reducible] noncomputable def ec95076_8674_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_71

@[reducible] noncomputable def ec95076_8674_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_73

@[reducible] noncomputable def ec95076_8674_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_74

@[reducible] noncomputable def ec95076_8674_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_75

@[reducible] noncomputable def ec95076_8674_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_76

@[reducible] noncomputable def ec95076_8674_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_78

@[reducible] noncomputable def ec95076_8674_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_80

@[reducible] noncomputable def ec95076_8674_1_82 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec95076_8674_1_14 → Real) P (@OfNat.ofNat (Fin ec95076_8674_1_14) (nat_lit 0) (@Fin.instOfNat ec95076_8674_1_14 (@Nat.instNeZeroSucc ec95076_8674_1_20) (nat_lit 0)))

@[reducible] noncomputable def ec95076_8674_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_81

@[reducible] noncomputable def ec95076_8674_1_84 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_8674_1_82 P)

@[reducible] noncomputable def ec95076_8674_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_8674_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec95076_8674_1_0 ec95076_8674_1_77 ec95076_8674_1_38

@[reducible] noncomputable def ec95076_8674_1_100 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_33 (ec95076_8674_1_63 q p) (ec95076_8674_1_53 q p)

@[reducible] noncomputable def ec95076_8674_1_103 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_28 (ec95076_8674_1_63 q p) (ec95076_8674_1_64 q p)

@[reducible] noncomputable def ec95076_8674_1_104 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_15 (ec95076_8674_1_58 q p) ec95076_8674_1_66

@[reducible] noncomputable def ec95076_8674_1_107 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_1 (ec95076_8674_1_100 q p)

@[reducible] noncomputable def ec95076_8674_1_111 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_8674_1_103 q p)

@[reducible] noncomputable def ec95076_8674_1_114 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_8674_1_107 q p)

@[reducible] noncomputable def ec95076_8674_1_115 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_8674_1_23 ec95076_8674_1_99

@[reducible] noncomputable def ec95076_8674_1_134 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_8674_1_28 (ec95076_8674_1_54 q p) (ec95076_8674_1_82 P)

@[reducible] noncomputable def ec95076_8674_1_139 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_8674_1_134 q p P)

@[reducible] noncomputable def ec95076_8674_1_157 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_33 (ec95076_8674_1_65 q p) (ec95076_8674_1_100 q p)

@[reducible] noncomputable def ec95076_8674_1_159 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_28 (ec95076_8674_1_65 q p) (ec95076_8674_1_107 q p)

@[reducible] noncomputable def ec95076_8674_1_161 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_8674_1_159 q p)

@[reducible] noncomputable def ec95076_8674_1_163 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_31 ec95076_8674_1_79 (ec95076_8674_1_104 q p)

@[reducible] noncomputable def ec95076_8674_1_180 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_35) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_35 ec95076_8674_1_55 (ec95076_8674_1_163 q p)

@[reducible] noncomputable def ec95076_8674_1_190 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_40 ec95076_8674_1_12 (ec95076_8674_1_180 q p)

@[reducible] noncomputable def ec95076_8674_1_201 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_43) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_43 ec95076_8674_1_11 (ec95076_8674_1_190 q p)

@[reducible] noncomputable def ec95076_8674_1_205 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_45) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_45 ec95076_8674_1_8 (ec95076_8674_1_201 q p)

@[reducible] noncomputable def ec95076_8674_1_208 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_47 ec95076_8674_1_9 (ec95076_8674_1_205 q p)

@[reducible] noncomputable def ec95076_8674_1_220 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_49) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_49 (ec95076_8674_1_139 q p P) (ec95076_8674_1_208 q p)

@[reducible] noncomputable def ec95076_8674_1_223 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_56) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_56 (ec95076_8674_1_61 q p) (ec95076_8674_1_220 q p P)

@[reducible] noncomputable def ec95076_8674_1_225 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_62) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_62 (ec95076_8674_1_84 P) (ec95076_8674_1_223 q p P)

@[reducible] noncomputable def ec95076_8674_1_229 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_67) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_67 (ec95076_8674_1_161 q p) (ec95076_8674_1_225 q p P)

@[reducible] noncomputable def ec95076_8674_1_231 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_71) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_71 (ec95076_8674_1_69 q p) (ec95076_8674_1_229 q p P)

@[reducible] noncomputable def ec95076_8674_1_234 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_73) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_73 (ec95076_8674_1_114 q p) (ec95076_8674_1_231 q p P)

@[reducible] noncomputable def ec95076_8674_1_235 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_74) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_74 (ec95076_8674_1_22 q p) (ec95076_8674_1_234 q p P)

@[reducible] noncomputable def ec95076_8674_1_236 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_75) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_75 (ec95076_8674_1_59 q p) (ec95076_8674_1_235 q p P)

@[reducible] noncomputable def ec95076_8674_1_237 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_76) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_76 (ec95076_8674_1_111 q p) (ec95076_8674_1_236 q p P)

@[reducible] noncomputable def ec95076_8674_1_238 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_78) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_78 (ec95076_8674_1_68 q p) (ec95076_8674_1_237 q p P)

@[reducible] noncomputable def ec95076_8674_1_241 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_80) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_80 (ec95076_8674_1_70 q p) (ec95076_8674_1_238 q p P)

@[reducible] noncomputable def ec95076_8674_1_242 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94928) ec95076_8674_1_81) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94928) ec95076_8674_1_81 (ec95076_8674_1_60 q p) (ec95076_8674_1_241 q p P)

@[reducible] noncomputable def ec95076_8674_1_246 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94928) ec95076_8674_1_83 (ec95076_8674_1_242 q p P)

@[reducible] noncomputable def ec95076_8674_1_442 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_107 q p

@[reducible] noncomputable def ec95076_8674_1_443 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_159 q p

@[reducible] noncomputable def ec95076_8674_1_444 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_8674_1_103 q p

@[reducible] noncomputable def ec95076_8674_1_448 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_8674_1_134 q p P

/-! ### The degree-zero controller -/

@[reducible] noncomputable def ec95076_9675_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) (nat_lit 1)

@[reducible] noncomputable def ec95076_9675_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)

@[reducible] noncomputable def ec95076_9675_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) (nat_lit 1)

@[reducible] noncomputable def ec95076_9675_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)

@[reducible] noncomputable def ec95076_9675_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)

@[reducible] noncomputable def ec95076_9675_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1124048) (nat_lit 1)

@[reducible] noncomputable def ec95076_9675_1_8 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec95076_9675_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec95076_9675_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec95076_9675_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25532) (nat_lit 1)

@[reducible] noncomputable def ec95076_9675_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) (nat_lit 1)

@[reducible] noncomputable def ec95076_9675_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec95076_9675_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) ec95076_9675_1_14

@[reducible] noncomputable def ec95076_9675_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) ec95076_9675_1_2

@[reducible] noncomputable def ec95076_9675_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_9675_1_5

@[reducible] noncomputable def ec95076_9675_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_9675_1_9

@[reducible] noncomputable def ec95076_9675_1_27 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_9675_1_8 q p)

@[reducible] noncomputable def ec95076_9675_1_28 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_9675_1_5 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_9675_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec95076_9675_1_5

@[reducible] noncomputable def ec95076_9675_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_9675_1_15

@[reducible] noncomputable def ec95076_9675_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_9675_1_6

@[reducible] noncomputable def ec95076_9675_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) ec95076_9675_1_4

@[reducible] noncomputable def ec95076_9675_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_9675_1_10

@[reducible] noncomputable def ec95076_9675_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_9675_1_3

@[reducible] noncomputable def ec95076_9675_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25532) ec95076_9675_1_12

@[reducible] noncomputable def ec95076_9675_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1124048) ec95076_9675_1_7

@[reducible] noncomputable def ec95076_9675_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) ec95076_9675_1_21

@[reducible] noncomputable def ec95076_9675_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25532) ec95076_9675_1_35

@[reducible] noncomputable def ec95076_9675_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_9675_1_25

@[reducible] noncomputable def ec95076_9675_1_50 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_9675_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_9675_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec95076_9675_1_25

@[reducible] noncomputable def ec95076_9675_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_9675_1_34

@[reducible] noncomputable def ec95076_9675_1_55 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec95076_9675_1_27 q p)

@[reducible] noncomputable def ec95076_9675_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_9675_1_30

@[reducible] noncomputable def ec95076_9675_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) ec95076_9675_1_32

@[reducible] noncomputable def ec95076_9675_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) ec95076_9675_1_24

@[reducible] noncomputable def ec95076_9675_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1124048) ec95076_9675_1_36

@[reducible] noncomputable def ec95076_9675_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_9675_1_29

@[reducible] noncomputable def ec95076_9675_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_9675_1_52

@[reducible] noncomputable def ec95076_9675_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_9675_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_9675_1_48

@[reducible] noncomputable def ec95076_9675_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1124048) ec95076_9675_1_59

@[reducible] noncomputable def ec95076_9675_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) (nat_lit 1) ec95076_9675_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312))

@[reducible] noncomputable def ec95076_9675_1_115 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) (nat_lit 1) ec95076_9675_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468))

@[reducible] noncomputable def ec95076_9675_1_118 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76756) (nat_lit 1) ec95076_9675_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76756))

@[reducible] noncomputable def ec95076_9675_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec95076_9675_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec95076_9675_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec95076_9675_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec95076_9675_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) (nat_lit 1) ec95076_9675_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956))

@[reducible] noncomputable def ec95076_9675_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec95076_9675_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec95076_9675_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219488) (nat_lit 1) ec95076_9675_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 219488))

@[reducible] noncomputable def ec95076_9675_1_145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1124048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1124048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1124048) (nat_lit 1) ec95076_9675_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1124048))

@[reducible] noncomputable def ec95076_9675_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25532) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25532) (nat_lit 1) ec95076_9675_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25532))

@[reducible] noncomputable def ec95076_9675_1_186 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_9675_1_151 (ec95076_9675_1_8 q p)

@[reducible] noncomputable def ec95076_9675_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_9675_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_9675_1_3 ec95076_9675_1_17 ec95076_9675_1_115

@[reducible] noncomputable def ec95076_9675_1_206 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_9675_1_186 q p ec95076_9675_1_22

@[reducible] noncomputable def ec95076_9675_1_207 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_9675_1_186 q p ec95076_9675_1_23

@[reducible] noncomputable def ec95076_9675_1_208 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_9675_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec95076_9675_1_6 ec95076_9675_1_16 ec95076_9675_1_113

@[reducible] noncomputable def ec95076_9675_1_210 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_9675_1_5) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_9675_1_28 (ec95076_9675_1_27 q p) ec95076_9675_1_130

@[reducible] noncomputable def ec95076_9675_1_212 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_9675_1_207 q p)

@[reducible] noncomputable def ec95076_9675_1_213 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_9675_1_206 q p)

@[reducible] noncomputable def ec95076_9675_1_214 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_9675_1_1 (ec95076_9675_1_206 q p)

@[reducible] noncomputable def ec95076_9675_1_215 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_9675_1_1 (ec95076_9675_1_207 q p)

@[reducible] noncomputable def ec95076_9675_1_216 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_9675_1_212 q p)

@[reducible] noncomputable def ec95076_9675_1_217 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec95076_9675_1_213 q p)

@[reducible] noncomputable def ec95076_9675_1_222 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_9675_1_214 q p)

@[reducible] noncomputable def ec95076_9675_1_226 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_9675_1_215 q p)

@[reducible] noncomputable def ec95076_9675_1_233 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec95076_9675_1_222 q p)

@[reducible] noncomputable def ec95076_9675_1_234 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_9675_1_226 q p)

@[reducible] noncomputable def ec95076_9675_1_236 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82388) (nat_lit 1) (ec95076_9675_1_213 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 82388))

@[reducible] noncomputable def ec95076_9675_1_251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_9675_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec95076_9675_1_30 ec95076_9675_1_19 ec95076_9675_1_208

@[reducible] noncomputable def ec95076_9675_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_9675_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_9675_1_34 ec95076_9675_1_18 ec95076_9675_1_205

@[reducible] noncomputable def ec95076_9675_1_259 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_9675_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec95076_9675_1_9 ec95076_9675_1_200 ec95076_9675_1_129

@[reducible] noncomputable def ec95076_9675_1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_9675_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec95076_9675_1_15 ec95076_9675_1_209 ec95076_9675_1_138

@[reducible] noncomputable def ec95076_9675_1_263 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) ec95076_9675_1_14) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219488) ec95076_9675_1_14 (ec95076_9675_1_212 q p) ec95076_9675_1_144

@[reducible] noncomputable def ec95076_9675_1_264 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25532) ec95076_9675_1_12) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25532) ec95076_9675_1_12 (ec95076_9675_1_212 q p) ec95076_9675_1_146

@[reducible] noncomputable def ec95076_9675_1_265 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) ec95076_9675_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76756) ec95076_9675_1_4 (ec95076_9675_1_213 q p) ec95076_9675_1_118

@[reducible] noncomputable def ec95076_9675_1_267 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) ec95076_9675_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82388) ec95076_9675_1_2 ec95076_9675_1_45 (ec95076_9675_1_236 q p)

@[reducible] noncomputable def ec95076_9675_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec95076_9675_1_56 ec95076_9675_1_251

@[reducible] noncomputable def ec95076_9675_1_280 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_9675_1_26 ec95076_9675_1_259

@[reducible] noncomputable def ec95076_9675_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_9675_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_9675_1_52 ec95076_9675_1_16 ec95076_9675_1_252

@[reducible] noncomputable def ec95076_9675_1_283 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_9675_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec95076_9675_1_29 ec95076_9675_1_19 ec95076_9675_1_262

@[reducible] noncomputable def ec95076_9675_1_286 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) ec95076_9675_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82388) ec95076_9675_1_24 (ec95076_9675_1_27 q p) (ec95076_9675_1_267 q p)

@[reducible] noncomputable def ec95076_9675_1_287 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) ec95076_9675_1_21) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219488) ec95076_9675_1_21 (ec95076_9675_1_27 q p) (ec95076_9675_1_263 q p)

@[reducible] noncomputable def ec95076_9675_1_288 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec95076_9675_1_214 q p) (ec95076_9675_1_207 q p)

@[reducible] noncomputable def ec95076_9675_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_9675_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec95076_9675_1_10 ec95076_9675_1_261 ec95076_9675_1_127

@[reducible] noncomputable def ec95076_9675_1_291 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_9675_1_214 q p) (ec95076_9675_1_215 q p)

@[reducible] noncomputable def ec95076_9675_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_9675_1_5) :=
  ec95076_9675_1_28 ec95076_9675_1_266 ec95076_9675_1_130

@[reducible] noncomputable def ec95076_9675_1_295 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_9675_1_291 q p)

@[reducible] noncomputable def ec95076_9675_1_296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_9675_1_85 ec95076_9675_1_281

@[reducible] noncomputable def ec95076_9675_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec95076_9675_1_60 ec95076_9675_1_283

@[reducible] noncomputable def ec95076_9675_1_313 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82388) ec95076_9675_1_58 (ec95076_9675_1_286 q p)

@[reducible] noncomputable def ec95076_9675_1_320 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 219488) ec95076_9675_1_46 (ec95076_9675_1_287 q p)

@[reducible] noncomputable def ec95076_9675_1_323 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_9675_1_33 ec95076_9675_1_290

@[reducible] noncomputable def ec95076_9675_1_334 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_9675_1_25) :=
  ec95076_9675_1_50 ec95076_9675_1_17 ec95076_9675_1_292

@[reducible] noncomputable def ec95076_9675_1_335 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_9675_1_25) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_9675_1_50 ec95076_9675_1_266 (ec95076_9675_1_210 q p)

@[reducible] noncomputable def ec95076_9675_1_337 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25532) ec95076_9675_1_35) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25532) ec95076_9675_1_35 (ec95076_9675_1_226 q p) (ec95076_9675_1_264 q p)

@[reducible] noncomputable def ec95076_9675_1_338 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) ec95076_9675_1_32) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76756) ec95076_9675_1_32 (ec95076_9675_1_222 q p) (ec95076_9675_1_265 q p)

@[reducible] noncomputable def ec95076_9675_1_339 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1124048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1124048) ec95076_9675_1_7) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1124048) ec95076_9675_1_7 (ec95076_9675_1_295 q p) ec95076_9675_1_145

@[reducible] noncomputable def ec95076_9675_1_341 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec95076_9675_1_92 ec95076_9675_1_334

@[reducible] noncomputable def ec95076_9675_1_347 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_9675_1_92 (ec95076_9675_1_335 q p)

@[reducible] noncomputable def ec95076_9675_1_359 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76756) ec95076_9675_1_57 (ec95076_9675_1_338 q p)

@[reducible] noncomputable def ec95076_9675_1_361 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25532) ec95076_9675_1_47 (ec95076_9675_1_337 q p)

@[reducible] noncomputable def ec95076_9675_1_370 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1124048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1124048) ec95076_9675_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1124048) ec95076_9675_1_36 (ec95076_9675_1_222 q p) (ec95076_9675_1_339 q p)

@[reducible] noncomputable def ec95076_9675_1_373 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1124048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1124048) ec95076_9675_1_59) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1124048) ec95076_9675_1_59 (ec95076_9675_1_226 q p) (ec95076_9675_1_370 q p)

@[reducible] noncomputable def ec95076_9675_1_375 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1124048) ec95076_9675_1_107 (ec95076_9675_1_373 q p)

@[reducible] noncomputable def ec95076_9675_1_441 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_9675_1_291 q p

@[reducible] noncomputable def ec95076_9675_1_446 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_9675_1_226 q p

@[reducible] noncomputable def ec95076_9675_1_447 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_9675_1_295 q p

@[reducible] noncomputable def ec95076_9675_1_448 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_9675_1_375 q p

@[reducible] noncomputable def ec95076_9675_1_449 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_9675_1_222 q p

@[reducible] noncomputable def ec95076_10076_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_4 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec95076_10076_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_22 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_10076_1_20

@[reducible] noncomputable def ec95076_10076_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_5

@[reducible] noncomputable def ec95076_10076_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_10076_1_23

@[reducible] noncomputable def ec95076_10076_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec95076_10076_1_11

@[reducible] noncomputable def ec95076_10076_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_10076_1_8

@[reducible] noncomputable def ec95076_10076_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_10076_1_9

@[reducible] noncomputable def ec95076_10076_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) ec95076_10076_1_12

@[reducible] noncomputable def ec95076_10076_1_43 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) ec95076_10076_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec95076_10076_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) ec95076_10076_1_11

@[reducible] noncomputable def ec95076_10076_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) ec95076_10076_1_14

@[reducible] noncomputable def ec95076_10076_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_10076_1_19

@[reducible] noncomputable def ec95076_10076_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_10076_1_6

@[reducible] noncomputable def ec95076_10076_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_10076_1_1

@[reducible] noncomputable def ec95076_10076_1_50 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10076_1_4 q p)

@[reducible] noncomputable def ec95076_10076_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_10076_1_3

@[reducible] noncomputable def ec95076_10076_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_10076_1_49

@[reducible] noncomputable def ec95076_10076_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_10076_1_46

@[reducible] noncomputable def ec95076_10076_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_10076_1_53

@[reducible] noncomputable def ec95076_10076_1_66 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) ec95076_10076_1_36 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec95076_10076_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) ec95076_10076_1_36

@[reducible] noncomputable def ec95076_10076_1_67 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec95076_10076_1_50 q p)

@[reducible] noncomputable def ec95076_10076_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_10076_1_40

@[reducible] noncomputable def ec95076_10076_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec95076_10076_1_36

@[reducible] noncomputable def ec95076_10076_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_10076_1_47

@[reducible] noncomputable def ec95076_10076_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) ec95076_10076_1_44

@[reducible] noncomputable def ec95076_10076_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_10076_1_32

@[reducible] noncomputable def ec95076_10076_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_10076_1_41

@[reducible] noncomputable def ec95076_10076_1_82 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_10076_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_10076_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec95076_10076_1_47

@[reducible] noncomputable def ec95076_10076_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_10076_1_64

@[reducible] noncomputable def ec95076_10076_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_10076_1_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_10076_1_70

@[reducible] noncomputable def ec95076_10076_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) ec95076_10076_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_10076_1_69

@[reducible] noncomputable def ec95076_10076_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_10076_1_74

@[reducible] noncomputable def ec95076_10076_1_159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) (nat_lit 1) ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9556))

@[reducible] noncomputable def ec95076_10076_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) (nat_lit 1) ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248))

@[reducible] noncomputable def ec95076_10076_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec95076_10076_1_176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) (nat_lit 1) ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532))

@[reducible] noncomputable def ec95076_10076_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) (nat_lit 1)) :=
  ec95076_10076_1_22 ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764))

@[reducible] noncomputable def ec95076_10076_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3702032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3702032) (nat_lit 1) ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3702032))

@[reducible] noncomputable def ec95076_10076_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) (nat_lit 1) ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3460))

@[reducible] noncomputable def ec95076_10076_1_182 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) (nat_lit 1) ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12259964326927113589125711584710181102159796136776302592))

@[reducible] noncomputable def ec95076_10076_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) (nat_lit 1) ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 664613997892458157812832414654791680))

@[reducible] noncomputable def ec95076_10076_1_191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) (nat_lit 1) ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312))

@[reducible] noncomputable def ec95076_10076_1_196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec95076_10076_1_197 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) (nat_lit 1) ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956))

@[reducible] noncomputable def ec95076_10076_1_202 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) (nat_lit 1) ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7440))

@[reducible] noncomputable def ec95076_10076_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) (nat_lit 1) ec95076_10076_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468))

@[reducible] noncomputable def ec95076_10076_1_272 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10076_1_207 (ec95076_10076_1_4 q p)

@[reducible] noncomputable def ec95076_10076_1_295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_10076_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_10076_1_19 ec95076_10076_1_28 ec95076_10076_1_204

@[reducible] noncomputable def ec95076_10076_1_296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_10076_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec95076_10076_1_9 ec95076_10076_1_29 ec95076_10076_1_191

@[reducible] noncomputable def ec95076_10076_1_297 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10076_1_272 q p ec95076_10076_1_35

@[reducible] noncomputable def ec95076_10076_1_298 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_10076_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec95076_10076_1_1 ec95076_10076_1_29 ec95076_10076_1_167

@[reducible] noncomputable def ec95076_10076_1_299 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10076_1_272 q p ec95076_10076_1_38

@[reducible] noncomputable def ec95076_10076_1_300 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10076_1_272 q p ec95076_10076_1_45

@[reducible] noncomputable def ec95076_10076_1_305 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Fin ec95076_10076_1_39 → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec95076_10076_1_39 → Real) P

@[reducible] noncomputable def ec95076_10076_1_306 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10076_1_299 q p)

@[reducible] noncomputable def ec95076_10076_1_307 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10076_1_300 q p)

@[reducible] noncomputable def ec95076_10076_1_308 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10076_1_297 q p)

@[reducible] noncomputable def ec95076_10076_1_314 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @Inv.inv Real Real.instInv (ec95076_10076_1_300 q p)

@[reducible] noncomputable def ec95076_10076_1_317 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec95076_10076_1_308 q p)

@[reducible] noncomputable def ec95076_10076_1_318 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_10076_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) ec95076_10076_1_23 ec95076_10076_1_108 ec95076_10076_1_159

@[reducible] noncomputable def ec95076_10076_1_319 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_10076_1_307 q p)

@[reducible] noncomputable def ec95076_10076_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) ec95076_10076_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) ec95076_10076_1_12 ec95076_10076_1_108 ec95076_10076_1_180

@[reducible] noncomputable def ec95076_10076_1_325 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec95076_10076_1_314 q p)

@[reducible] noncomputable def ec95076_10076_1_330 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10076_1_314 q p)

@[reducible] noncomputable def ec95076_10076_1_335 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_10076_1_330 q p)

@[reducible] noncomputable def ec95076_10076_1_371 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_10076_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec95076_10076_1_41 ec95076_10076_1_26 ec95076_10076_1_296

@[reducible] noncomputable def ec95076_10076_1_373 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_10076_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_10076_1_46 ec95076_10076_1_27 ec95076_10076_1_295

@[reducible] noncomputable def ec95076_10076_1_394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3702032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3702032) ec95076_10076_1_5 ec95076_10076_1_301 ec95076_10076_1_179

@[reducible] noncomputable def ec95076_10076_1_398 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_10076_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) ec95076_10076_1_3 (ec95076_10076_1_307 q p) ec95076_10076_1_166

@[reducible] noncomputable def ec95076_10076_1_399 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) ec95076_10076_1_14) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) ec95076_10076_1_14 (ec95076_10076_1_308 q p) ec95076_10076_1_202

@[reducible] noncomputable def ec95076_10076_1_403 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec95076_10076_1_81 ec95076_10076_1_371

@[reducible] noncomputable def ec95076_10076_1_413 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_10076_1_8) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) ec95076_10076_1_8 (ec95076_10076_1_330 q p) ec95076_10076_1_176

@[reducible] noncomputable def ec95076_10076_1_418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_10076_1_64) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_10076_1_64 ec95076_10076_1_26 ec95076_10076_1_373

@[reducible] noncomputable def ec95076_10076_1_426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_10076_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec95076_10076_1_49 ec95076_10076_1_301 ec95076_10076_1_298

@[reducible] noncomputable def ec95076_10076_1_427 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_10076_1_330 q p) ec95076_10076_1_312

@[reducible] noncomputable def ec95076_10076_1_432 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) ec95076_10076_1_44) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) ec95076_10076_1_44 (ec95076_10076_1_50 q p) (ec95076_10076_1_399 q p)

@[reducible] noncomputable def ec95076_10076_1_433 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_10076_1_53) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) ec95076_10076_1_53 (ec95076_10076_1_50 q p) (ec95076_10076_1_398 q p)

@[reducible] noncomputable def ec95076_10076_1_439 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_10076_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec95076_10076_1_20 ec95076_10076_1_393 ec95076_10076_1_196

@[reducible] noncomputable def ec95076_10076_1_440 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) ec95076_10076_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) ec95076_10076_1_42 ec95076_10076_1_301 ec95076_10076_1_320

@[reducible] noncomputable def ec95076_10076_1_441 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_10076_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) ec95076_10076_1_32 ec95076_10076_1_301 ec95076_10076_1_318

@[reducible] noncomputable def ec95076_10076_1_445 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_10076_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec95076_10076_1_6 ec95076_10076_1_397 ec95076_10076_1_197

@[reducible] noncomputable def ec95076_10076_1_450 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_10076_1_122 ec95076_10076_1_418

@[reducible] noncomputable def ec95076_10076_1_458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec95076_10076_1_63 ec95076_10076_1_426

@[reducible] noncomputable def ec95076_10076_1_471 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73248) ec95076_10076_1_65 (ec95076_10076_1_433 q p)

@[reducible] noncomputable def ec95076_10076_1_475 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_10076_1_30 ec95076_10076_1_439

@[reducible] noncomputable def ec95076_10076_1_476 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7440) ec95076_10076_1_71 (ec95076_10076_1_432 q p)

@[reducible] noncomputable def ec95076_10076_1_489 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_10076_1_47) :=
  ec95076_10076_1_82 ec95076_10076_1_28 ec95076_10076_1_445

@[reducible] noncomputable def ec95076_10076_1_490 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_10076_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10076_1_82 (ec95076_10076_1_50 q p) ec95076_10076_1_445

@[reducible] noncomputable def ec95076_10076_1_491 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_10076_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) ec95076_10076_1_40 (ec95076_10076_1_307 q p) (ec95076_10076_1_413 q p)

@[reducible] noncomputable def ec95076_10076_1_496 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec95076_10076_1_138 ec95076_10076_1_489

@[reducible] noncomputable def ec95076_10076_1_508 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10076_1_138 (ec95076_10076_1_490 q p)

@[reducible] noncomputable def ec95076_10076_1_516 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8532) ec95076_10076_1_68 (ec95076_10076_1_491 q p)

@[reducible] noncomputable def ec95076_10076_1_521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3702032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3702032) ec95076_10076_1_31 ec95076_10076_1_397 ec95076_10076_1_394

@[reducible] noncomputable def ec95076_10076_1_526 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_10076_1_74) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) ec95076_10076_1_74 (ec95076_10076_1_330 q p) ec95076_10076_1_441

@[reducible] noncomputable def ec95076_10076_1_535 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9556) ec95076_10076_1_146 (ec95076_10076_1_526 q p)

@[reducible] noncomputable def ec95076_10076_1_547 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_78 (@abs Real Real.lattice Real.instAddGroup (ec95076_10076_1_305 P (@ec95076_10076_1_77 (nat_lit 0) (@ec95076_10076_1_211 (nat_lit 0))))) (@Max.max Real Real.instMax (@Neg.neg Real Real.instNeg (ec95076_10076_1_305 P (@ec95076_10076_1_77 (nat_lit 1) (@ec95076_10076_1_211 (nat_lit 1))))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))

@[reducible] noncomputable def ec95076_10076_1_550 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10076_1_547 P)

@[reducible] noncomputable def ec95076_10076_1_554 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_83 ec95076_10076_1_291 (ec95076_10076_1_547 P)

@[reducible] noncomputable def ec95076_10076_1_556 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_83 (ec95076_10076_1_299 q p) (ec95076_10076_1_547 P)

@[reducible] noncomputable def ec95076_10076_1_557 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec95076_10076_1_554 P)

@[reducible] noncomputable def ec95076_10076_1_559 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10076_1_554 P)

@[reducible] noncomputable def ec95076_10076_1_560 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10076_1_556 q p P)

@[reducible] noncomputable def ec95076_10076_1_562 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec95076_10076_1_560 q p P)

@[reducible] noncomputable def ec95076_10076_1_563 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec95076_10076_1_554 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec95076_10076_1_564 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_22 (ec95076_10076_1_560 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764))

@[reducible] noncomputable def ec95076_10076_1_565 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_10076_1_17) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) ec95076_10076_1_17 (ec95076_10076_1_554 P) ec95076_10076_1_183

@[reducible] noncomputable def ec95076_10076_1_566 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_10076_1_16) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_10076_1_16 (ec95076_10076_1_554 P) ec95076_10076_1_182

@[reducible] noncomputable def ec95076_10076_1_568 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec95076_10076_1_11) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_43 ec95076_10076_1_55 (ec95076_10076_1_564 q p P)

@[reducible] noncomputable def ec95076_10076_1_569 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec95076_10076_1_11) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_43 (ec95076_10076_1_560 q p P) ec95076_10076_1_178

@[reducible] noncomputable def ec95076_10076_1_573 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_10076_1_554 P) (ec95076_10076_1_314 q p)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Grades
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- A formal vector of `n` lanes in the depth model. -/
abbrev Vec (D : Depth q E) (n : ℕ) := Fin n → D.A

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end


