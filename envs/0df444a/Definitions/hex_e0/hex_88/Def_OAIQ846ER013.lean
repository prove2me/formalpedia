-- Prove2me | Definitions.hex_e0.hex_88.Def_OAIQ846ER013
-- name    : OAIQ846ER013
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:38:29.039906+00:00
-- url     : https://prove2.me/theorems/e088fa2c-753a-5a80-9bfd-20fd5577d2c0
-- title:
--   Definitions bundle OAIQ846ER013 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 728 declarations of OpenAI's Lean: 697 definitions, 4 inductive types or structures and 27 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_10`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_105`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_11`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_116`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_120`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_123`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_13`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_136`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_141`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_147`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_156`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_160`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_161`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_162`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_163`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_164`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_167`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_171`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_172`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_173`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_174`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_175`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_176`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_177`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_178`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_179`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_180`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_182`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_183`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_184`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_185`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_186`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_187`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_188`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_193`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_194`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_195`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_197`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_200`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_202` and 661 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Activation_Transfer_Momentum`, `ExtendedRiemannHypothesis_Activation_Transfer_SpectralAlgebra`, `ExtendedRiemannHypothesis_Clock_Geometry_Frame`, `ExtendedRiemannHypothesis_Clock_Geometry_Grid`, `ExtendedRiemannHypothesis_Clock_Geometry_Motion`, `ExtendedRiemannHypothesis_Clock_Geometry_Scene`, `ExtendedRiemannHypothesis_Clock_Geometry_Transfer`, `ExtendedRiemannHypothesis_Clock_Integer_Estimates`, `ExtendedRiemannHypothesis_Clock_Integer_Realization`, `ExtendedRiemannHypothesis_Clock_Tag_Compare`, `ExtendedRiemannHypothesis_Clock_Tag_Correction`, `ExtendedRiemannHypothesis_Clock_Tag_Grades`, `ExtendedRiemannHypothesis_Clock_Tag_Speed`, `ExtendedRiemannHypothesis_Clock_Upgrade_Sizing`, `ExtendedRiemannHypothesis_Reflection_Fan_Tree`, `ExtendedRiemannHypothesis_Resonance_Seed_Bank`.
--
--   **Imports.** It imports the bundles `OAIQ846ER003`, `OAIQ846ER004`, `OAIQ846ER005` and `OAIQ846ER006` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER025`, `OAIQ846ER026`, `OAIQ846ER027`, `OAIQ846ER030`, `OAIQ846ER032` and `OAIQ846ER033`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.control_fast_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.peel_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.speed_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.width_with_charge_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.width_packet_q846`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.output_times_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4268_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs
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
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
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
import Mathlib.Probability.Distributions.Gaussian.Multivariate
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
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.UnitInterval
import Definitions.hex_a0.hex_16.Def_OAIQ846ER003
import Definitions.hex_3e.hex_63.Def_OAIQ846ER004
import Definitions.hex_3a.hex_dc.Def_OAIQ846ER005
import Definitions.hex_d7.hex_26.Def_OAIQ846ER006

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Momentum
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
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


@[simp] lemma of_coord (x u : Plane) : (of x).coord u = ↑⟪u, x⟫ := rfl

@[simp high] lemma of_s (x : Plane) : (of x).s = (x 0 : EReal) := by
  simp [s, EuclideanSpace.inner_single_left]

@[simp] lemma zero_coord (u : Plane) : (0 : Momentum).coord u = 0 := by
  rw [← of_zero, of_coord, inner_zero_right, EReal.coe_zero]

@[simp] lemma zero_s : (0 : Momentum).s = 0 := zero_coord _

@[ext] lemma ext {P Q : Momentum} (h : ∀ u, P.coord u = Q.coord u) : P = Q :=
  Subtype.ext (funext h)

@[fun_prop] lemma continuous_coord (u : Plane) : Continuous (fun P : Momentum => P.coord u) :=
  (continuous_apply u).comp continuous_subtype_val

@[fun_prop] lemma continuous_s : Continuous s := continuous_coord _

@[fun_prop] lemma continuous_of : Continuous of :=
  (continuous_pi (fun _ => continuous_coe_real_ereal.comp
    (continuous_const.inner continuous_id))).subtype_mk _

lemma denseRange_of : DenseRange of := fun P => by
  apply closure_subtype.mpr
  change P.coord ∈ closure (coord '' range of)
  rw [← range_comp]
  exact P.2

@[simp] lemma coord_zero (P : Momentum) : P.coord 0 = 0 := by
  refine denseRange_of.induction_on P (isClosed_eq (continuous_coord _) continuous_const) ?_
  simp

lemma isClosed_sumsTo :
    IsClosed {q : Momentum × Momentum × Momentum | q.1.SumsTo q.2.1 q.2.2} :=
  isClosed_closure

lemma sumsTo_of (x y : Plane) : (of x).SumsTo (of y) (of (x + y)) :=
  subset_closure ⟨(x,y), rfl⟩

variable {X Y Z : Momentum}

@[elab_as_elim] lemma SumsTo.induction {p : Momentum → Momentum → Momentum → Prop} (h : X.SumsTo Y Z)
    (hc : IsClosed {v : Momentum × Momentum × Momentum | p v.1 v.2.1 v.2.2})
    (hf : ∀ x y, p (of x) (of y) (of (x + y))) : p X Y Z := by
  refine closure_minimal ?_ hc h
  rintro _ ⟨⟨x,y⟩, rfl⟩
  exact hf x y

lemma SumsTo.coord_add (h : X.SumsTo Y Z) (u : Plane)
    (h₁ : X.coord u ≠ ⊤ ∨ Y.coord u ≠ ⊥) (h₂ : X.coord u ≠ ⊥ ∨ Y.coord u ≠ ⊤) :
    Z.coord u = X.coord u + Y.coord u := by
  have hc : ContinuousAt (fun z => z.1.coord u + z.2.1.coord u) (X, Y, Z) :=
    (EReal.continuousAt_add h₁ h₂).comp (by fun_prop : ContinuousAt
      (fun z => (z.1.coord u, z.2.1.coord u)) (X, Y, Z))
  refine tendsto_nhds_unique_of_frequently_eq
    (((continuous_coord u).comp (continuous_snd.comp continuous_snd)).tendsto _)
    hc ((mem_closure_iff_frequently.mp h).mono ?_)
  rintro _ ⟨_, rfl⟩
  simp [inner_add_right]

@[simp] lemma sumsTo_zero_right : X.SumsTo 0 Z ↔ Z = X := by
  constructor
  · intro h
    ext u
    simpa using h.coord_add u (by simp) (by simp)
  · rintro rfl
    refine denseRange_of.induction_on Z ?_ ?_
    · exact isClosed_sumsTo.preimage (by fun_prop :
        Continuous fun P : Momentum => (P, (0 : Momentum), P))
    · intro x
      simpa using sumsTo_of x 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_SpectralAlgebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.CoreTest.project_eval _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working with virtual spectral algebras

Basic API for the algebra axioms (`SpectralAlgebra`, r:axioms).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra

open Set

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)
  {x y : A} {i j : ℕ} {P : Momentum}

@[simp] lemma spec_zero (i : ℕ) : A.spec i 0 = ∅ :=
  subset_empty_iff.mp ((A.spec_subset_last i).trans (A.spec_last_eq_empty.mpr rfl).subset)

lemma spec_smul (i : ℕ) {c : k} (hc : c ≠ 0) (x : A) :
    A.spec i (c • x) = A.spec i x := by
  refine (A.spec_smul_subset _ _ _).antisymm ?_
  simpa only [inv_smul_smul₀ hc] using A.spec_smul_subset i c⁻¹ (c • x)

@[simp] lemma spec_neg (i : ℕ) (x : A) : A.spec i (-x) = A.spec i x := by
  simpa using A.spec_smul i (neg_ne_zero.mpr one_ne_zero) x

@[simp] lemma pass_bot (x : A) (P : Momentum) : A.Pass 0 x P := by
  simp [Pass, A.spec_bot]

@[simp] lemma pass_zero (i : ℕ) (P : Momentum) : A.Pass i 0 P := by
  simp [Pass]

@[simp] lemma not_pass : ¬A.Pass i x P ↔ P ∈ A.spec i x := not_not

end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Frame
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Angular clock coordinates

Clock frame for a high-seed summand (geometry `ClockTriple`).
* `ell P` measures the vertical displacement from the slope of the bit sector in
  units of the gap between bit and anchor sectors.
* `lag t P` is `P 0 - t * ell P`. Thus, in the region `ell > 0`, the sign of
  `lag t` expresses time `(P 0)/(ell P)` compared to `t`.

Time is only needed near the path from the anchor to an endpoint. We restrict time to
`[L,H] = [1 - 1/q, 1 + 3/q]`, and later use a grid on that interval for fan splits.
This simpler time assignment (only bin times are used, no global Lipschitz clock
required) will suffice also in Peel.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable (p : Params)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma M_large : 1000 ≤ p.M := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) fun (h : Not (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (Nat.add (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (Nat.mul (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000000)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999998999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (Nat.mul (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999998999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))))) Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (Nat.mul (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (Nat.mul (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000)
    (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1)
    (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4000000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1)) (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat
    (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (Nat.mul (nat_lit 1000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1)) (nat_lit 1000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008)
    (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008)
    (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999)) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004)
    (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))))) (Nat.add (Nat.mul (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)))
    (Nat.mul (nat_lit 1000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (nat_lit 1)) (nat_lit 1000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1)
    (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4000004004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))))) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))))) (Nat.mul (Nat.succ (nat_lit 999)) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))))) (Nat.add (Nat.mul (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))))) Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))
    (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat
    (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (nat_lit 1)) (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real
    (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real
    (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q_lower p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (Nat.mul (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real
    (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real
    (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real
    (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) Bool.false (nat_lit 1000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))))) (Nat.mul (Nat.succ (nat_lit 999998999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1))) Bool.true (nat_lit 999998999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008)
    (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998)
    (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008)
    (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008)
    (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real
    (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4000000008)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008)
    (nat_lit 1))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000008) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000008))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M_lower p)))) ((by decide +kernel)))

namespace Frame

variable {p} (c : Frame p)

lemma gap_pos : 0 < c.gap :=
  (one_div_pos.mpr (by linarith only [M_large p])).trans_le c.triple.mg

lemma normal_ne : c.normal ≠ 0 := by
  intro h
  have he := c.normal_1
  rw [h] at he
  exact (inv_pos.mpr c.gap_pos).ne he

lemma normalLag_ne (t : ℝ) : c.normalLag t ≠ 0 := by
  intro h
  have hf := congrArg (fun P : Plane ↦ P 1) h
  simp [normalLag, c.normal_1, c.gap_pos.ne'] at hf
  subst t
  have hf := congrArg (fun P : Plane ↦ P 0) h
  simp [normalLag] at hf

/-! ## Slope geometry -/

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Grid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock grid

We use a fan in the coordinate system (`ell`, `s`), cutting the half-plane
`ell > 0` into bins by time `s / ell`. The *end bins* cover the output sector;
a closed bin can only meet the sector interior if it's an end bin.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

namespace Grid

variable {c : Frame p} (g : Grid c)

/-- Fan in clock coordinates, with the grid cuts. -/
def fan : Fan g.n where
  x := c.normal
  y := axis
  x_ne_zero := c.normal_ne
  diff_ne := c.normalLag_ne
  cut := g.cut
  mono := g.mono

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Motion
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Speed geometry: forward and backward invariants

In a transition from `P` to `R = Q + P`, letter momentum `Q` is in the bit sector or
extremely small. In particular, up to the one-step slack `δ`, it can only
* increase the horizontal coordinate,
* decrease `ell`, and
* increase `lag t` for `0 ≤ t ≤ 2`.

This monotonicity lets us bound trajectories both **forward** (from the anchor)
and **backward** (from the endpoint). Intersecting the two invariants pins `ell`
between `0.8` and `2`, and horizontal coordinate divided by `ell` between `L` and
`H`. Now the bins track this time near-exactly, so we can compare time displacement
with horizontal letter momentum locally.

Here we prove the estimates on the plane, for later transfer.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

namespace Frame

variable (c : Frame p)

@[reducible] noncomputable def ec24571_2671_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec24571_2671_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec24571_2671_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec24571_2671_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) (nat_lit 1)

@[reducible] noncomputable def ec24571_2671_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec24571_2671_1_11

@[reducible] noncomputable def ec24571_2671_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec24571_2671_1_6

@[reducible] noncomputable def ec24571_2671_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_13

@[reducible] noncomputable def ec24571_2671_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec24571_2671_1_10

@[reducible] noncomputable def ec24571_2671_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec24571_2671_1_4

@[reducible] noncomputable def ec24571_2671_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec24571_2671_1_2

@[reducible] noncomputable def ec24571_2671_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_30

@[reducible] noncomputable def ec24571_2671_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_66

@[reducible] noncomputable def ec24571_2671_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_90

@[reducible] noncomputable def ec24571_2671_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_105

@[reducible] noncomputable def ec24571_2671_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_116

@[reducible] noncomputable def ec24571_2671_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_120

@[reducible] noncomputable def ec24571_2671_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_123

@[reducible] noncomputable def ec24571_2671_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_136

@[reducible] noncomputable def ec24571_2671_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_141

@[reducible] noncomputable def ec24571_2671_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_147

@[reducible] noncomputable def ec24571_2671_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_156

@[reducible] noncomputable def ec24571_2671_1_161 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_158 p)

@[reducible] noncomputable def ec24571_2671_1_162 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) (nat_lit 1) (ec24571_2671_1_150 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1722184592))

@[reducible] noncomputable def ec24571_2671_1_163 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_153 p (ec24571_2671_1_28 p)

@[reducible] noncomputable def ec24571_2671_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_160

@[reducible] noncomputable def ec24571_2671_1_167 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_153 p ec24571_2671_1_45

@[reducible] noncomputable def ec24571_2671_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_164

@[reducible] noncomputable def ec24571_2671_1_172 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_163 p)

@[reducible] noncomputable def ec24571_2671_1_173 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_114 (ec24571_2671_1_118 p) ec24571_2671_1_37

@[reducible] noncomputable def ec24571_2671_1_174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec24571_2671_1_40 ec24571_2671_1_152

@[reducible] noncomputable def ec24571_2671_1_175 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_64 ec24571_2671_1_130 (ec24571_2671_1_36 p)

@[reducible] noncomputable def ec24571_2671_1_176 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_112 p (ec24571_2671_1_138 p)

@[reducible] noncomputable def ec24571_2671_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_171

@[reducible] noncomputable def ec24571_2671_1_178 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_173 p)

@[reducible] noncomputable def ec24571_2671_1_179 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_175 p)

@[reducible] noncomputable def ec24571_2671_1_180 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_176 p)

@[reducible] noncomputable def ec24571_2671_1_182 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec24571_2671_1_4) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec24571_2671_1_4 (ec24571_2671_1_138 p) (ec24571_2671_1_103 p)

@[reducible] noncomputable def ec24571_2671_1_183 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec24571_2671_1_11) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec24571_2671_1_11 (ec24571_2671_1_36 p) (ec24571_2671_1_155 p)

@[reducible] noncomputable def ec24571_2671_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_177

@[reducible] noncomputable def ec24571_2671_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_184

@[reducible] noncomputable def ec24571_2671_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_185

@[reducible] noncomputable def ec24571_2671_1_187 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_13) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_13 ec24571_2671_1_45 (ec24571_2671_1_162 p)

@[reducible] noncomputable def ec24571_2671_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_186

@[reducible] noncomputable def ec24571_2671_1_193 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_112 p (ec24571_2671_1_167 p)

@[reducible] noncomputable def ec24571_2671_1_194 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec24571_2671_1_38) (fun (x : Fin ec24571_2671_1_38) ↦ Real) (Fin.fintype ec24571_2671_1_38) fun (i : Fin ec24571_2671_1_38) ↦ Real.norm) P

@[reducible] noncomputable def ec24571_2671_1_195 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p)

@[reducible] noncomputable def ec24571_2671_1_197 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec24571_2671_1_33 (ec24571_2671_1_182 p)

@[reducible] noncomputable def ec24571_2671_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_188

@[reducible] noncomputable def ec24571_2671_1_202 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_194 P)

@[reducible] noncomputable def ec24571_2671_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_200

@[reducible] noncomputable def ec24571_2671_1_204 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec24571_2671_1_10) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec24571_2671_1_10 (ec24571_2671_1_175 p) (ec24571_2671_1_102 p)

@[reducible] noncomputable def ec24571_2671_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_203

@[reducible] noncomputable def ec24571_2671_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_205

@[reducible] noncomputable def ec24571_2671_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_207

@[reducible] noncomputable def ec24571_2671_1_212 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_64 (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)

@[reducible] noncomputable def ec24571_2671_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_209

@[reducible] noncomputable def ec24571_2671_1_215 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec24571_2671_1_32 (ec24571_2671_1_204 p)

@[reducible] noncomputable def ec24571_2671_1_217 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_212 p)

@[reducible] noncomputable def ec24571_2671_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_213

@[reducible] noncomputable def ec24571_2671_1_221 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_0 (ec24571_2671_1_212 p)

@[reducible] noncomputable def ec24571_2671_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_218

@[reducible] noncomputable def ec24571_2671_1_223 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_221 p)

@[reducible] noncomputable def ec24571_2671_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_222

@[reducible] noncomputable def ec24571_2671_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_224

@[reducible] noncomputable def ec24571_2671_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_225

@[reducible] noncomputable def ec24571_2671_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_226

@[reducible] noncomputable def ec24571_2671_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_227

@[reducible] noncomputable def ec24571_2671_1_230 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_64 (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)

@[reducible] noncomputable def ec24571_2671_1_231 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_88 ec24571_2671_1_45 (ec24571_2671_1_212 p)

@[reducible] noncomputable def ec24571_2671_1_232 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_64 ec24571_2671_1_45 (ec24571_2671_1_221 p)

@[reducible] noncomputable def ec24571_2671_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_229

@[reducible] noncomputable def ec24571_2671_1_234 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_230 p P)

@[reducible] noncomputable def ec24571_2671_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_233

@[reducible] noncomputable def ec24571_2671_1_236 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_232 p)

@[reducible] noncomputable def ec24571_2671_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_235

@[reducible] noncomputable def ec24571_2671_1_238 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec24571_2671_1_232 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec24571_2671_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_237

@[reducible] noncomputable def ec24571_2671_1_248 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_30) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_30 (ec24571_2671_1_179 p) (ec24571_2671_1_187 p)

@[reducible] noncomputable def ec24571_2671_1_249 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_64 (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)

@[reducible] noncomputable def ec24571_2671_1_253 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_249 p P)

@[reducible] noncomputable def ec24571_2671_1_260 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_88 (ec24571_2671_1_231 p) ec24571_2671_1_80

@[reducible] noncomputable def ec24571_2671_1_262 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_64 (ec24571_2671_1_231 p) ec24571_2671_1_107

@[reducible] noncomputable def ec24571_2671_1_265 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_262 p)

@[reducible] noncomputable def ec24571_2671_1_279 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_66) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_66 ec24571_2671_1_82 (ec24571_2671_1_248 p)

@[reducible] noncomputable def ec24571_2671_1_348 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec24571_2671_1_6) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec24571_2671_1_6 (ec24571_2671_1_262 p) (ec24571_2671_1_238 p)

@[reducible] noncomputable def ec24571_2671_1_353 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p)

@[reducible] noncomputable def ec24571_2671_1_363 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_90) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_90 (ec24571_2671_1_265 p) (ec24571_2671_1_279 p)

@[reducible] noncomputable def ec24571_2671_1_414 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_105 (ec24571_2671_1_236 p) (ec24571_2671_1_363 p)

@[reducible] noncomputable def ec24571_2671_1_425 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_116 ec24571_2671_1_142 (ec24571_2671_1_414 p)

@[reducible] noncomputable def ec24571_2671_1_433 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_120 ec24571_2671_1_17 (ec24571_2671_1_425 p)

@[reducible] noncomputable def ec24571_2671_1_438 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_123) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_123 ec24571_2671_1_19 (ec24571_2671_1_433 p)

@[reducible] noncomputable def ec24571_2671_1_441 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_136) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_136 ec24571_2671_1_23 (ec24571_2671_1_438 p)

@[reducible] noncomputable def ec24571_2671_1_448 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_141) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_141 ec24571_2671_1_18 (ec24571_2671_1_441 p)

@[reducible] noncomputable def ec24571_2671_1_454 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_147) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_147 ec24571_2671_1_25 (ec24571_2671_1_448 p)

@[reducible] noncomputable def ec24571_2671_1_458 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_156) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_156 ec24571_2671_1_21 (ec24571_2671_1_454 p)

@[reducible] noncomputable def ec24571_2671_1_460 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_160) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_160 ec24571_2671_1_16 (ec24571_2671_1_458 p)

@[reducible] noncomputable def ec24571_2671_1_471 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_164) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_164 (ec24571_2671_1_253 p P) (ec24571_2671_1_460 p)

@[reducible] noncomputable def ec24571_2671_1_474 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_171) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_171 (ec24571_2671_1_178 p) (ec24571_2671_1_471 p P)

@[reducible] noncomputable def ec24571_2671_1_478 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_177) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_177 (ec24571_2671_1_202 P) (ec24571_2671_1_474 p P)

@[reducible] noncomputable def ec24571_2671_1_481 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_184) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_184 (ec24571_2671_1_234 p P) (ec24571_2671_1_478 p P)

@[reducible] noncomputable def ec24571_2671_1_486 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_185) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_185 (ec24571_2671_1_140 p) (ec24571_2671_1_481 p P)

@[reducible] noncomputable def ec24571_2671_1_487 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_186) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_186 (ec24571_2671_1_122 p) (ec24571_2671_1_486 p P)

@[reducible] noncomputable def ec24571_2671_1_491 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_188) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_188 (ec24571_2671_1_151 p) (ec24571_2671_1_487 p P)

@[reducible] noncomputable def ec24571_2671_1_493 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_200) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_200 (ec24571_2671_1_60 p) (ec24571_2671_1_491 p P)

@[reducible] noncomputable def ec24571_2671_1_496 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_203) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_203 (ec24571_2671_1_15 p) (ec24571_2671_1_493 p P)

@[reducible] noncomputable def ec24571_2671_1_497 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_205) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_205 (ec24571_2671_1_63 p) (ec24571_2671_1_496 p P)

@[reducible] noncomputable def ec24571_2671_1_498 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_207) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_207 (ec24571_2671_1_223 p) (ec24571_2671_1_497 p P)

@[reducible] noncomputable def ec24571_2671_1_501 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_209 (ec24571_2671_1_217 p) (ec24571_2671_1_498 p P)

@[reducible] noncomputable def ec24571_2671_1_503 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_213) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_213 (ec24571_2671_1_144 p) (ec24571_2671_1_501 p P)

@[reducible] noncomputable def ec24571_2671_1_504 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_218) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_218 (ec24571_2671_1_161 p) (ec24571_2671_1_503 p P)

@[reducible] noncomputable def ec24571_2671_1_507 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_222) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_222 (ec24571_2671_1_58 p) (ec24571_2671_1_504 p P)

@[reducible] noncomputable def ec24571_2671_1_509 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_224) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_224 ec24571_2671_1_22 (ec24571_2671_1_507 p P)

@[reducible] noncomputable def ec24571_2671_1_510 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_225) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_225 (ec24571_2671_1_172 p) (ec24571_2671_1_509 p P)

@[reducible] noncomputable def ec24571_2671_1_511 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_226) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_226 ec24571_2671_1_26 (ec24571_2671_1_510 p P)

@[reducible] noncomputable def ec24571_2671_1_512 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_227) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_227 ec24571_2671_1_24 (ec24571_2671_1_511 p P)

@[reducible] noncomputable def ec24571_2671_1_513 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_229) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_229 (ec24571_2671_1_180 p) (ec24571_2671_1_512 p P)

@[reducible] noncomputable def ec24571_2671_1_515 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_233) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_233 (ec24571_2671_1_143 p) (ec24571_2671_1_513 p P)

@[reducible] noncomputable def ec24571_2671_1_517 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_235) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_235 ec24571_2671_1_20 (ec24571_2671_1_515 p P)

@[reducible] noncomputable def ec24571_2671_1_519 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) ec24571_2671_1_237) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) ec24571_2671_1_237 ec24571_2671_1_101 (ec24571_2671_1_517 p P)

@[reducible] noncomputable def ec24571_2671_1_520 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)

@[reducible] noncomputable def ec24571_2671_1_900 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_230 p P

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Tag_Speed
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Speed estimates needed in the tag verification

Geometric input, abstracted away from details of the angular partition. The displacement
bounds are the local version of the estimates on contributing paths in ERH manuscript
§"Speed and multiplicity". `forward n` bounds the momenta after up to `n` letter steps
starting at an anchor; `target n` bounds those that could still reach the desired endpoint
after up to `2k - n` further steps.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

/-- Forward and target bounds for one job. -/
structure Speed (p : Params) {C : Type} (s : Scene C) where
  forward : ℕ → Set Momentum
  target : ℕ → Set Momentum
  forward_mono : Monotone forward
  target_anti : Antitone target
  anchor_forward : s.anchor ⊆ forward 0
  endpoint_target : s.endpoint ⊆ target (2 * p.k)
  /-- Letter is the left summand, matching `D_i (u * x)`. -/
  step {n : ℕ} {P Q R : Momentum}
      (hn : n < 2 * p.k) (ha : Q.SumsTo P R) (hq : Q ∈ s.letter) :
    (P ∈ forward n → R ∈ forward (n + 1)) ∧
    (R ∈ target (n + 1) → P ∈ target n)
  speed {n : ℕ} {i j : C} {P Q R : Momentum}
      (hn : n < 2 * p.k) (ha : Q.SumsTo P R) (hq : Q ∈ s.letter)
      (hp : P ∈ forward n) (hr : R ∈ target (n + 1))
      (hj : P ∈ s.cone j) (hi : R ∈ s.cone i) :
    (Q.s ≤ (↑(p.a / 4) : EReal) → s.time i - s.time j < p.a) ∧
    ((↑(4 * p.b) : EReal) ≤ Q.s → p.b ≤ s.time i - s.time j)
  gap {i j : C} {P R : Momentum}
      (hp : P ∈ s.anchor) (ht : P ∈ target 0) (hr : R ∈ s.endpoint)
      (hj : P ∈ s.cone j) (hi : R ∈ s.cone i) :
    2 * p.k * p.a ≤ s.time i - s.time j
  unique {i j : C} {P : Momentum}
      (ht : P ∈ target 0) (hi : P ∈ s.safe i) (hj : P ∈ s.cone j) : i = j
  mem_ends {i : C} {P : Momentum}
      (he : P ∈ s.endpoint) (hi : P ∈ s.cone i) : i ∈ s.ends
  not_safe {i : C} {P : Momentum}
      (hr : P ∈ s.rest) (hi : i ∈ s.ends) : P ∉ s.safe i

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Tree
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- Normal at the `j`-th cut, facing higher slopes. -/
def normal (j : Fin (n + 1)) : Plane :=
  f.y - f.cut j • f.x

/-- Inner normals defining the sectors. -/
def sides : Bin n → Finset Plane
  | .back => {-f.x}
  | .low => {f.x, -f.normal 0}
  | .mid i => {f.x, f.normal i.castSucc, -f.normal i.succ}
  | .high => {f.x, f.normal (Fin.last _)}

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Scene
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scene of a fan for a clock pitch

This specializes `Tag.Scene`. Given bin times and end bins and a wall per bin,
we take the cones given by the closed fan and spectral bounds via rigid approximation.
-/

section

open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch

open Fan (Bin)

variable {p : Params}

/-- Geometric regions and spectral bounds for a clock pitch, given a timed fan
and its walls. -/
def scene (j : Pitch p) {n} (fan : Fan n)
    (time : Bin n → ℝ) (ends : Finset (Bin n)) (walls : Bin n → Cell) :
    Tag.Scene (Bin n) where
  time := time
  ends := ends
  cone i := {P | ∀ v ∈ fan.sides i, 0 ≤ P.coord v}
  safe i := {P | ∀ᶠ x in P.rigid, (walls i).support x ≤ 3 / 4}
  anchor := {P | ∀ᶠ x in P.rigid, j.Uy.support x ≤ 3 / 4}
  letter := {P | ∀ᶠ x in P.rigid, j.Ux.support x ≤ 3 / 4}
  endpoint := {P | j.Iw.Endpoint P}
  rest := {P | P.ClockHoriz ∧ ¬ j.Iw.Endpoint P}

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Transfer
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer speed geometry to compactified momentum space

Both forward and target bounds are decided in rigid approximation, as they're
given by finitely many linear inequalities. This lets us transfer the local
propagation estimates for a transition `R = Q + P` to the closed addition relation.
-/

section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

namespace Grid

variable {c : Frame p} (g : Grid c)

/-- Sufficient conditions on the spectral regions of the scene, formulated via
rigid approximation on the plane. -/
structure Fits (s : Tag.Scene g.Bin) : Prop where
  time : s.time = g.time
  ends : s.ends = g.ends
  anchor {P} (h : P ∈ s.anchor) : ∀ᶠ x in P.rigid, c.Anchor x
  letter {P} (h : P ∈ s.letter) : ∀ᶠ x in P.rigid, c.Letter x
  cone {i P} (h : P ∈ s.cone i) : ∀ᶠ x in P.rigid, x ∈ g.fan.cover i
  safe {i P} (h : P ∈ s.safe i) : ∀ᶠ x in P.rigid, x ∈ g.fan.inside i ∨ p.Z * ‖x‖ ≤ 1
  endpoint {P} (h : P ∈ s.endpoint) :
    ∀ᶠ x in P.rigid, x 0 ∈ Set.Icc 0.9 1.1 ∧ c.Iw.interior x
  rest {P} (h : P ∈ s.rest) :
    ∀ᶠ x in P.rigid, x 0 ∈ Set.Icc 0.9 1.1 ∧ ¬ c.Iw.interior x

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Allowances for realizing a job

The anchor log-width is at most `B`. The low letters cost extra: we mark
them with a special log-width charge `η`. After running the expression
we want to be able to read off the saving from `m` pads (which incurred
no such charge), while controlling the overheads from splits, coefficients
and branching.

Running a formula needs a log-width allowance above that of its input.
`charge` computes the allowance from the mass and worst-case degrees.
All nodes count for degrees, not just those contributing to nonzero
coefficients, since even splitting a zero signal can produce nonzero pieces.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization

open Real

variable (p : Params)

variable (η : ℝ) {C : Type}

/-- Charge for splits and letters. The ordinary degree counts the most splits
along any path; the `cost` degree counts the most low letters along any path. -/
def splitCharge (f : Expr C (Letter p.B)) : ℝ :=
  f.deg (fun _ => 1) * ((p.B : ℝ) ^ 3 + overhead p) + f.deg Letter.cost * η

/-- Total charge, including coefficient / branching overhead. -/
def charge (f : Expr C (Letter p.B)) : ℝ :=
  log f.mass + splitCharge p η f

variable {η}

variable (η)

variable {η}

@[reducible] noncomputable def ec53995_4549_1_615 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_596

@[reducible] noncomputable def ec53995_4549_1_645 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_623

@[reducible] noncomputable def ec53995_4549_1_651 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_615

@[reducible] noncomputable def ec53995_4549_1_693 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_645

@[reducible] noncomputable def ec53995_4549_1_698 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_651

@[reducible] noncomputable def ec53995_4549_1_719 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_693

@[reducible] noncomputable def ec53995_4549_1_724 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_698

@[reducible] noncomputable def ec53995_4549_1_751 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_724

@[reducible] noncomputable def ec53995_4549_1_756 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_719

@[reducible] noncomputable def ec53995_4549_1_779 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_756

@[reducible] noncomputable def ec53995_4549_1_799 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_751

@[reducible] noncomputable def ec53995_4549_1_818 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_799

@[reducible] noncomputable def ec53995_4549_1_831 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_779

@[reducible] noncomputable def ec53995_4549_1_854 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_818

@[reducible] noncomputable def ec53995_4549_1_873 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_831

@[reducible] noncomputable def ec53995_4549_1_881 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_873

@[reducible] noncomputable def ec53995_4549_1_887 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_854

@[reducible] noncomputable def ec53995_4549_1_923 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_881

@[reducible] noncomputable def ec53995_4549_1_934 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_887

@[reducible] noncomputable def ec53995_4549_1_2379 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_793) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_880 (ec53995_4549_1_2371 p C f)

@[reducible] noncomputable def ec53995_4549_1_2380 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_793) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_880 (ec53995_4549_1_2370 p C f)

@[reducible] noncomputable def ec53995_4549_1_2386 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_815) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_944 (ec53995_4549_1_2377 p C f)

@[reducible] noncomputable def ec53995_4549_1_2387 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_815) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_944 (ec53995_4549_1_2378 p C f)

@[reducible] noncomputable def ec53995_4549_1_2388 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_830) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_936 (ec53995_4549_1_2380 p C f)

@[reducible] noncomputable def ec53995_4549_1_2389 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_830) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_936 (ec53995_4549_1_2379 p C f)

@[reducible] noncomputable def ec53995_4549_1_2392 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_866) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_984 (ec53995_4549_1_2389 p C f)

@[reducible] noncomputable def ec53995_4549_1_2393 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_866) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_984 (ec53995_4549_1_2388 p C f)

@[reducible] noncomputable def ec53995_4549_1_2395 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_851) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1084 (ec53995_4549_1_2386 p C f)

@[reducible] noncomputable def ec53995_4549_1_2396 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_851) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1084 (ec53995_4549_1_2387 p C f)

@[reducible] noncomputable def ec53995_4549_1_2399 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_596) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) ec53995_4549_1_596 (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_2365 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2400 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_588) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) ec53995_4549_1_588 (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_2366 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2401 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_896) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1156 (ec53995_4549_1_2392 p C f)

@[reducible] noncomputable def ec53995_4549_1_2402 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_896) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1156 (ec53995_4549_1_2393 p C f)

@[reducible] noncomputable def ec53995_4549_1_2403 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_897) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1536 p (ec53995_4549_1_2396 p C f)

@[reducible] noncomputable def ec53995_4549_1_2404 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_897) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1536 p (ec53995_4549_1_2395 p C f)

@[reducible] noncomputable def ec53995_4549_1_2408 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_931) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1123 p (ec53995_4549_1_2402 p C f)

@[reducible] noncomputable def ec53995_4549_1_2409 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_931) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1123 p (ec53995_4549_1_2401 p C f)

@[reducible] noncomputable def ec53995_4549_1_2414 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_927) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1115 p (ec53995_4549_1_2404 p C f)

@[reducible] noncomputable def ec53995_4549_1_2415 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_927) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1115 p (ec53995_4549_1_2403 p C f)

@[reducible] noncomputable def ec53995_4549_1_2416 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_623) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) ec53995_4549_1_623 (ec53995_4549_1_1433 p η) (ec53995_4549_1_2400 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2417 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_615) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) ec53995_4549_1_615 (ec53995_4549_1_1433 p η) (ec53995_4549_1_2399 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2425 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_968) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1373 p C f (ec53995_4549_1_2408 p C f)

@[reducible] noncomputable def ec53995_4549_1_2426 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_968) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1373 p C f (ec53995_4549_1_2409 p C f)

@[reducible] noncomputable def ec53995_4549_1_2429 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_971) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1450 p (ec53995_4549_1_2414 p C f)

@[reducible] noncomputable def ec53995_4549_1_2430 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_971) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1450 p (ec53995_4549_1_2415 p C f)

@[reducible] noncomputable def ec53995_4549_1_2432 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_1020) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1204 p (ec53995_4549_1_2426 p C f)

@[reducible] noncomputable def ec53995_4549_1_2433 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63621004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63621004) ec53995_4549_1_1020) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1204 p (ec53995_4549_1_2425 p C f)

@[reducible] noncomputable def ec53995_4549_1_2443 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1106 (ec53995_4549_1_2433 p C f)

@[reducible] noncomputable def ec53995_4549_1_2444 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1106 (ec53995_4549_1_2432 p C f)

@[reducible] noncomputable def ec53995_4549_1_2466 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_1021) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1404 p C f (ec53995_4549_1_2430 p C f)

@[reducible] noncomputable def ec53995_4549_1_2467 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_1021) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1404 p C f (ec53995_4549_1_2429 p C f)

@[reducible] noncomputable def ec53995_4549_1_2473 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_1045) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1241 p (ec53995_4549_1_2466 p C f)

@[reducible] noncomputable def ec53995_4549_1_2474 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) ec53995_4549_1_1045) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1241 p (ec53995_4549_1_2467 p C f)

@[reducible] noncomputable def ec53995_4549_1_2484 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1136 (ec53995_4549_1_2473 p C f)

@[reducible] noncomputable def ec53995_4549_1_2489 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1136 (ec53995_4549_1_2474 p C f)

@[reducible] noncomputable def ec53995_4549_1_2512 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_645) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) ec53995_4549_1_645 (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2416 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2513 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_651) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) ec53995_4549_1_651 (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2417 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2520 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_698) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) ec53995_4549_1_698 (ec53995_4549_1_937 p) (ec53995_4549_1_2513 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2521 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_693) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) ec53995_4549_1_693 (ec53995_4549_1_937 p) (ec53995_4549_1_2512 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2530 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_724) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) ec53995_4549_1_724 (ec53995_4549_1_1782 p C f) (ec53995_4549_1_2520 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2531 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_719) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) ec53995_4549_1_719 (ec53995_4549_1_1782 p C f) (ec53995_4549_1_2521 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2532 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_756) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) ec53995_4549_1_756 (ec53995_4549_1_607 p η C f) (ec53995_4549_1_2531 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2533 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_751) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) ec53995_4549_1_751 (ec53995_4549_1_607 p η C f) (ec53995_4549_1_2530 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2541 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_799) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) ec53995_4549_1_799 (ec53995_4549_1_697 p η) (ec53995_4549_1_2533 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2542 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_779) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) ec53995_4549_1_779 (ec53995_4549_1_697 p η) (ec53995_4549_1_2532 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2545 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_818) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) ec53995_4549_1_818 (ec53995_4549_1_838 p) (ec53995_4549_1_2541 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2546 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_831) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) ec53995_4549_1_831 (ec53995_4549_1_838 p) (ec53995_4549_1_2542 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2551 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_873) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) ec53995_4549_1_873 (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2546 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2552 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_854) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) ec53995_4549_1_854 (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2545 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2553 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) ec53995_4549_1_881) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) ec53995_4549_1_881 (ec53995_4549_1_638 p) (ec53995_4549_1_2551 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2554 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) ec53995_4549_1_887) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) ec53995_4549_1_887 (ec53995_4549_1_638 p) (ec53995_4549_1_2552 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2559 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)

@[reducible] noncomputable def ec53995_4549_1_2563 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)

@[reducible] noncomputable def ec53995_4549_1_4231 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_542 p C f

@[reducible] noncomputable def ec53995_4549_1_4233 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_383 p C f

@[reducible] noncomputable def ec53995_4549_1_4235 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_257 p C f

@[reducible] noncomputable def ec53995_4549_1_4237 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_541 p C f

@[reducible] noncomputable def ec53995_4549_1_4241 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1370 p C f

@[reducible] noncomputable def ec53995_4549_1_4242 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53995_4549_1_15) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1314 p C f

@[reducible] noncomputable def ec53995_4549_1_4243 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1722 p C f

@[reducible] noncomputable def ec53995_4549_1_4249 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_542 p C f

@[reducible] noncomputable def ec53995_4549_1_4251 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_383 p C f

@[reducible] noncomputable def ec53995_4549_1_4253 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_257 p C f

@[reducible] noncomputable def ec53995_4549_1_4256 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_541 p C f

@[reducible] noncomputable def ec53995_4549_1_4260 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1370 p C f

@[reducible] noncomputable def ec53995_4549_1_4261 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53995_4549_1_15) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1314 p C f

@[reducible] noncomputable def ec53995_4549_1_4262 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1722 p C f

@[reducible] noncomputable def ec53995_4549_1_4339 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4549_1_919 p η

@[reducible] noncomputable def ec53995_4549_1_4340 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4549_1_697 p η

@[reducible] noncomputable def ec53995_4549_1_4342 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_690 p C f

@[reducible] noncomputable def ec53995_4549_1_4343 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_438 p C f

@[reducible] noncomputable def ec53995_4549_1_4349 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_607 p η C f

@[reducible] noncomputable def ec53995_4549_1_4350 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1471 p η C f

@[reducible] noncomputable def ec53995_4549_1_4351 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_835 p η C f

@[reducible] noncomputable def ec53995_4549_1_4352 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_691 p η C f

@[reducible] noncomputable def ec53995_4549_1_4356 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_636 p η C f

@[reducible] noncomputable def ec53995_4549_1_4359 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4549_1_4339 p η

@[reducible] noncomputable def ec53995_4549_1_4360 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4549_1_4340 p η

@[reducible] noncomputable def ec53995_4549_1_4362 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4343 p C f

@[reducible] noncomputable def ec53995_4549_1_4363 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4342 p C f

@[reducible] noncomputable def ec53995_4549_1_4365 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4349 p η C f

@[reducible] noncomputable def ec53995_4549_1_4366 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4352 p η C f

@[reducible] noncomputable def ec53995_4549_1_4367 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4351 p η C f

@[reducible] noncomputable def ec53995_4549_1_4372 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4350 p η C f

@[reducible] noncomputable def ec53995_4549_1_4374 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4549_1_4359 p η

@[reducible] noncomputable def ec53995_4549_1_4375 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4549_1_4360 p η

@[reducible] noncomputable def ec53995_4549_1_4376 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4363 p C f

@[reducible] noncomputable def ec53995_4549_1_4377 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4362 p C f

@[reducible] noncomputable def ec53995_4549_1_4380 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4372 p η C f

@[reducible] noncomputable def ec53995_4549_1_4383 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4365 p η C f

@[reducible] noncomputable def ec53995_4549_1_4386 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4367 p η C f

@[reducible] noncomputable def ec53995_4549_1_4388 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → (C : Type) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4366 p η C f

@[reducible] noncomputable def ec53995_4838_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1612) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53995_4838_1_1

@[reducible] noncomputable def ec53995_4838_1_39 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_13 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec53995_4838_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec53995_4838_1_17

@[reducible] noncomputable def ec53995_4838_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53995_4838_1_12

@[reducible] noncomputable def ec53995_4838_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_30

@[reducible] noncomputable def ec53995_4838_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_24

@[reducible] noncomputable def ec53995_4838_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_25

@[reducible] noncomputable def ec53995_4838_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_26

@[reducible] noncomputable def ec53995_4838_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec53995_4838_1_21

@[reducible] noncomputable def ec53995_4838_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_2

@[reducible] noncomputable def ec53995_4838_1_54 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_13 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec53995_4838_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53995_4838_1_27

@[reducible] noncomputable def ec53995_4838_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1612) ec53995_4838_1_18

@[reducible] noncomputable def ec53995_4838_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53995_4838_1_22

@[reducible] noncomputable def ec53995_4838_1_58 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_13 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec53995_4838_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec53995_4838_1_29

@[reducible] noncomputable def ec53995_4838_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) ec53995_4838_1_20

@[reducible] noncomputable def ec53995_4838_1_61 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4838_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53995_4838_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec53995_4838_1_22

@[reducible] noncomputable def ec53995_4838_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) ec53995_4838_1_0

@[reducible] noncomputable def ec53995_4838_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_9

@[reducible] noncomputable def ec53995_4838_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53995_4838_1_14

@[reducible] noncomputable def ec53995_4838_1_66 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ Real.exp (ec53995_4838_1_39 p)

@[reducible] noncomputable def ec53995_4838_1_86 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_58 p)

@[reducible] noncomputable def ec53995_4838_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec53995_4838_1_49

@[reducible] noncomputable def ec53995_4838_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53995_4838_1_41

@[reducible] noncomputable def ec53995_4838_1_94 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_54 p)

@[reducible] noncomputable def ec53995_4838_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_43

@[reducible] noncomputable def ec53995_4838_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_63

@[reducible] noncomputable def ec53995_4838_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53995_4838_1_57

@[reducible] noncomputable def ec53995_4838_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec53995_4838_1_40

@[reducible] noncomputable def ec53995_4838_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_48

@[reducible] noncomputable def ec53995_4838_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) ec53995_4838_1_62

@[reducible] noncomputable def ec53995_4838_1_103 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53995_4838_1_39 p)

@[reducible] noncomputable def ec53995_4838_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53995_4838_1_55

@[reducible] noncomputable def ec53995_4838_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_46

@[reducible] noncomputable def ec53995_4838_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_42

@[reducible] noncomputable def ec53995_4838_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) ec53995_4838_1_60

@[reducible] noncomputable def ec53995_4838_1_111 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_58 p)

@[reducible] noncomputable def ec53995_4838_1_112 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_39 p)

@[reducible] noncomputable def ec53995_4838_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53995_4838_1_64

@[reducible] noncomputable def ec53995_4838_1_115 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4838_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53995_4838_1_57) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec53995_4838_1_57

@[reducible] noncomputable def ec53995_4838_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_53

@[reducible] noncomputable def ec53995_4838_1_117 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_66 p)

@[reducible] noncomputable def ec53995_4838_1_122 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_112 p)

@[reducible] noncomputable def ec53995_4838_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_116

@[reducible] noncomputable def ec53995_4838_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_101

@[reducible] noncomputable def ec53995_4838_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) ec53995_4838_1_102

@[reducible] noncomputable def ec53995_4838_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_109

@[reducible] noncomputable def ec53995_4838_1_162 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 402) (ec53995_4838_1_112 p)

@[reducible] noncomputable def ec53995_4838_1_164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4838_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4838_1_99

@[reducible] noncomputable def ec53995_4838_1_167 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53995_4838_1_94 p)

@[reducible] noncomputable def ec53995_4838_1_172 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53995_4838_1_112 p)

@[reducible] noncomputable def ec53995_4838_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_107

@[reducible] noncomputable def ec53995_4838_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec53995_4838_1_100

@[reducible] noncomputable def ec53995_4838_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_97

@[reducible] noncomputable def ec53995_4838_1_182 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec53995_4838_1_112 p)

@[reducible] noncomputable def ec53995_4838_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_95

@[reducible] noncomputable def ec53995_4838_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_154

@[reducible] noncomputable def ec53995_4838_1_194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec53995_4838_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_176

@[reducible] noncomputable def ec53995_4838_1_196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec53995_4838_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_157

@[reducible] noncomputable def ec53995_4838_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_149

@[reducible] noncomputable def ec53995_4838_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec53995_4838_1_209 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_122 p (ec53995_4838_1_4 η)

@[reducible] noncomputable def ec53995_4838_1_210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec53995_4838_1_213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec53995_4838_1_214 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 181309136790747561940746240))

@[reducible] noncomputable def ec53995_4838_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_174

@[reducible] noncomputable def ec53995_4838_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63573772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63573772) (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 63573772))

@[reducible] noncomputable def ec53995_4838_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 756024))

@[reducible] noncomputable def ec53995_4838_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

@[reducible] noncomputable def ec53995_4838_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_183

@[reducible] noncomputable def ec53995_4838_1_234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec53995_4838_1_236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3856920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3856920) (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3856920))

@[reducible] noncomputable def ec53995_4838_1_237 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_93 (ec53995_4838_1_58 p)

@[reducible] noncomputable def ec53995_4838_1_240 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) (nat_lit 1) (ec53995_4838_1_111 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785090135949540234364880))

@[reducible] noncomputable def ec53995_4838_1_241 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_93 (ec53995_4838_1_39 p)

@[reducible] noncomputable def ec53995_4838_1_242 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45288601375364320854026000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45288601375364320854026000) (nat_lit 1) (ec53995_4838_1_111 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45288601375364320854026000))

@[reducible] noncomputable def ec53995_4838_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_191

@[reducible] noncomputable def ec53995_4838_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_233

@[reducible] noncomputable def ec53995_4838_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_195

@[reducible] noncomputable def ec53995_4838_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_216

@[reducible] noncomputable def ec53995_4838_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_199

@[reducible] noncomputable def ec53995_4838_1_270 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_118 η (ec53995_4838_1_58 p)

@[reducible] noncomputable def ec53995_4838_1_275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_201

@[reducible] noncomputable def ec53995_4838_1_281 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_241 p η

@[reducible] noncomputable def ec53995_4838_1_285 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_270 p η)

@[reducible] noncomputable def ec53995_4838_1_287 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4838_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53995_4838_1_57) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_115 (ec53995_4838_1_94 p)

@[reducible] noncomputable def ec53995_4838_1_288 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_96 ec53995_4838_1_44 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec53995_4838_1_289 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_270 p η)

@[reducible] noncomputable def ec53995_4838_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_247

@[reducible] noncomputable def ec53995_4838_1_298 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_281 p η)

@[reducible] noncomputable def ec53995_4838_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_275

@[reducible] noncomputable def ec53995_4838_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_248

@[reducible] noncomputable def ec53995_4838_1_306 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53995_4838_1_281 p η)

@[reducible] noncomputable def ec53995_4838_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_261

@[reducible] noncomputable def ec53995_4838_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_246

@[reducible] noncomputable def ec53995_4838_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_258

@[reducible] noncomputable def ec53995_4838_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_300

@[reducible] noncomputable def ec53995_4838_1_318 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p)

@[reducible] noncomputable def ec53995_4838_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_309

@[reducible] noncomputable def ec53995_4838_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_303

@[reducible] noncomputable def ec53995_4838_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_308

@[reducible] noncomputable def ec53995_4838_1_322 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_13 (ec53995_4838_1_288 p)

@[reducible] noncomputable def ec53995_4838_1_324 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_307

@[reducible] noncomputable def ec53995_4838_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_295

@[reducible] noncomputable def ec53995_4838_1_330 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_241 p ec53995_4838_1_73

@[reducible] noncomputable def ec53995_4838_1_331 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_237 p ec53995_4838_1_73

@[reducible] noncomputable def ec53995_4838_1_333 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec53995_4838_1_281 p η) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec53995_4838_1_335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_324

@[reducible] noncomputable def ec53995_4838_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_319

@[reducible] noncomputable def ec53995_4838_1_340 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec53995_4838_1_45

@[reducible] noncomputable def ec53995_4838_1_341 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_316

@[reducible] noncomputable def ec53995_4838_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_320

@[reducible] noncomputable def ec53995_4838_1_346 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_321

@[reducible] noncomputable def ec53995_4838_1_347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_326

@[reducible] noncomputable def ec53995_4838_1_348 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec53995_4838_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec53995_4838_1_21 ec53995_4838_1_35 ec53995_4838_1_210

@[reducible] noncomputable def ec53995_4838_1_349 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63573772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63573772) ec53995_4838_1_24 ec53995_4838_1_34 ec53995_4838_1_222

@[reducible] noncomputable def ec53995_4838_1_350 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_93 ec53995_4838_1_120 (ec53995_4838_1_58 p)

@[reducible] noncomputable def ec53995_4838_1_353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53995_4838_1_22) :=
  ec53995_4838_1_61 ec53995_4838_1_34 ec53995_4838_1_225

@[reducible] noncomputable def ec53995_4838_1_355 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec53995_4838_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec53995_4838_1_17 ec53995_4838_1_34 ec53995_4838_1_234

@[reducible] noncomputable def ec53995_4838_1_357 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_93 (ec53995_4838_1_281 p η)

@[reducible] noncomputable def ec53995_4838_1_359 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_347

@[reducible] noncomputable def ec53995_4838_1_360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_345

@[reducible] noncomputable def ec53995_4838_1_361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_341

@[reducible] noncomputable def ec53995_4838_1_363 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec53995_4838_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_338

@[reducible] noncomputable def ec53995_4838_1_370 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_318 p ec53995_4838_1_45

@[reducible] noncomputable def ec53995_4838_1_371 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_13 (ec53995_4838_1_340 p)

@[reducible] noncomputable def ec53995_4838_1_373 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_318 p ec53995_4838_1_51

@[reducible] noncomputable def ec53995_4838_1_374 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_318 p ec53995_4838_1_47

@[reducible] noncomputable def ec53995_4838_1_375 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_318 p ec53995_4838_1_37

@[reducible] noncomputable def ec53995_4838_1_377 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45288601375364320854026000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_9) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45288601375364320854026000) ec53995_4838_1_9 ec53995_4838_1_73 (ec53995_4838_1_242 p)

@[reducible] noncomputable def ec53995_4838_1_379 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_2) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) ec53995_4838_1_2 (ec53995_4838_1_111 p) ec53995_4838_1_214

@[reducible] noncomputable def ec53995_4838_1_380 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_361

@[reducible] noncomputable def ec53995_4838_1_382 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) ec53995_4838_1_20) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) ec53995_4838_1_20 (ec53995_4838_1_112 p) ec53995_4838_1_224

@[reducible] noncomputable def ec53995_4838_1_385 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53995_4838_1_22) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_61 (ec53995_4838_1_112 p) ec53995_4838_1_225

@[reducible] noncomputable def ec53995_4838_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_365

@[reducible] noncomputable def ec53995_4838_1_391 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53995_4838_1_363

@[reducible] noncomputable def ec53995_4838_1_392 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_25) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_25 ec53995_4838_1_73 (ec53995_4838_1_240 p)

@[reducible] noncomputable def ec53995_4838_1_398 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ Real.exp (ec53995_4838_1_373 p)

@[reducible] noncomputable def ec53995_4838_1_399 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_298 p η) (ec53995_4838_1_111 p)

@[reducible] noncomputable def ec53995_4838_1_403 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_375 p) η

@[reducible] noncomputable def ec53995_4838_1_404 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_93 (ec53995_4838_1_322 p)

@[reducible] noncomputable def ec53995_4838_1_405 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53995_4838_1_12) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec53995_4838_1_12 η (ec53995_4838_1_333 p η)

@[reducible] noncomputable def ec53995_4838_1_406 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_374 p)

@[reducible] noncomputable def ec53995_4838_1_407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3856920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) ec53995_4838_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3856920) ec53995_4838_1_0 ec53995_4838_1_139 ec53995_4838_1_236

@[reducible] noncomputable def ec53995_4838_1_408 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_373 p)

@[reducible] noncomputable def ec53995_4838_1_409 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_375 p)

@[reducible] noncomputable def ec53995_4838_1_410 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53995_4838_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec53995_4838_1_1 ec53995_4838_1_132 ec53995_4838_1_194

@[reducible] noncomputable def ec53995_4838_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_380

@[reducible] noncomputable def ec53995_4838_1_418 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_357 p η (ec53995_4838_1_58 p)

@[reducible] noncomputable def ec53995_4838_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_387

@[reducible] noncomputable def ec53995_4838_1_431 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_398 p)

@[reducible] noncomputable def ec53995_4838_1_435 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec53995_4838_1_408 p)

@[reducible] noncomputable def ec53995_4838_1_436 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_241 p (ec53995_4838_1_286 η)

@[reducible] noncomputable def ec53995_4838_1_437 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_237 p (ec53995_4838_1_286 η)

@[reducible] noncomputable def ec53995_4838_1_438 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_13 (ec53995_4838_1_96 (ec53995_4838_1_288 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))

@[reducible] noncomputable def ec53995_4838_1_439 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53995_4838_1_408 p)

@[reducible] noncomputable def ec53995_4838_1_440 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53995_4838_1_22) :=
  ec53995_4838_1_61 ec53995_4838_1_188 ec53995_4838_1_225

@[reducible] noncomputable def ec53995_4838_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_412

@[reducible] noncomputable def ec53995_4838_1_449 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53995_4838_1_418 p η)

@[reducible] noncomputable def ec53995_4838_1_451 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53995_4838_1_418 p η)

@[reducible] noncomputable def ec53995_4838_1_458 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_418 p η)

@[reducible] noncomputable def ec53995_4838_1_461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_426

@[reducible] noncomputable def ec53995_4838_1_478 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1612) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1612) (nat_lit 1) (ec53995_4838_1_406 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1612))

@[reducible] noncomputable def ec53995_4838_1_480 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_404 p (ec53995_4838_1_39 p)

@[reducible] noncomputable def ec53995_4838_1_481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_461

@[reducible] noncomputable def ec53995_4838_1_488 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_404 p ec53995_4838_1_73

@[reducible] noncomputable def ec53995_4838_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec53995_4838_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec53995_4838_1_49 ec53995_4838_1_36 ec53995_4838_1_348

@[reducible] noncomputable def ec53995_4838_1_493 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec53995_4838_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec53995_4838_1_40 ec53995_4838_1_35 ec53995_4838_1_355

@[reducible] noncomputable def ec53995_4838_1_498 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4838_1_38 ec53995_4838_1_410

@[reducible] noncomputable def ec53995_4838_1_501 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_481

@[reducible] noncomputable def ec53995_4838_1_515 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_373 p) ec53995_4838_1_119

@[reducible] noncomputable def ec53995_4838_1_536 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_501

@[reducible] noncomputable def ec53995_4838_1_537 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_237 p (ec53995_4838_1_375 p)

@[reducible] noncomputable def ec53995_4838_1_538 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63573772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_43) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63573772) ec53995_4838_1_43 (ec53995_4838_1_112 p) ec53995_4838_1_349

@[reducible] noncomputable def ec53995_4838_1_539 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_118 η (ec53995_4838_1_438 p)

@[reducible] noncomputable def ec53995_4838_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_536

@[reducible] noncomputable def ec53995_4838_1_565 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_537 p)

@[reducible] noncomputable def ec53995_4838_1_567 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53995_4838_1_537 p)

@[reducible] noncomputable def ec53995_4838_1_568 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53995_4838_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec53995_4838_1_14 ec53995_4838_1_363 ec53995_4838_1_196

@[reducible] noncomputable def ec53995_4838_1_570 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_118 η (ec53995_4838_1_480 p)

@[reducible] noncomputable def ec53995_4838_1_571 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53995_4838_1_57) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_287 p (ec53995_4838_1_385 p)

@[reducible] noncomputable def ec53995_4838_1_574 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53995_4838_1_57) :=
  ec53995_4838_1_115 ec53995_4838_1_188 ec53995_4838_1_353

@[reducible] noncomputable def ec53995_4838_1_577 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53995_4838_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec53995_4838_1_27 ec53995_4838_1_363 ec53995_4838_1_204

@[reducible] noncomputable def ec53995_4838_1_578 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec53995_4838_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec53995_4838_1_29 ec53995_4838_1_363 ec53995_4838_1_213

@[reducible] noncomputable def ec53995_4838_1_581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_551

@[reducible] noncomputable def ec53995_4838_1_586 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_118 η (ec53995_4838_1_488 p)

@[reducible] noncomputable def ec53995_4838_1_587 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_241 p (ec53995_4838_1_437 p η)

@[reducible] noncomputable def ec53995_4838_1_588 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec53995_4838_1_438 p) (ec53995_4838_1_58 p)

@[reducible] noncomputable def ec53995_4838_1_598 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_581

@[reducible] noncomputable def ec53995_4838_1_599 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_357 p η (ec53995_4838_1_350 p)

@[reducible] noncomputable def ec53995_4838_1_601 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492

@[reducible] noncomputable def ec53995_4838_1_603 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53995_4838_1_57) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_287 p ec53995_4838_1_440

@[reducible] noncomputable def ec53995_4838_1_610 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1612) ec53995_4838_1_18) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1612) ec53995_4838_1_18 (ec53995_4838_1_112 p) (ec53995_4838_1_478 p)

@[reducible] noncomputable def ec53995_4838_1_615 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_598

@[reducible] noncomputable def ec53995_4838_1_619 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_241 p (ec53995_4838_1_488 p)

@[reducible] noncomputable def ec53995_4838_1_630 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec53995_4838_1_100) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec53995_4838_1_100 ec53995_4838_1_33 ec53995_4838_1_493

@[reducible] noncomputable def ec53995_4838_1_631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53995_4838_1_59 ec53995_4838_1_578

@[reducible] noncomputable def ec53995_4838_1_636 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_93 (ec53995_4838_1_588 p)

@[reducible] noncomputable def ec53995_4838_1_641 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53995_4838_1_164 ec53995_4838_1_574

@[reducible] noncomputable def ec53995_4838_1_646 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_636 p η

@[reducible] noncomputable def ec53995_4838_1_650 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_164 (ec53995_4838_1_571 p)

@[reducible] noncomputable def ec53995_4838_1_665 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53995_4838_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec53995_4838_1_55 ec53995_4838_1_33 ec53995_4838_1_577

@[reducible] noncomputable def ec53995_4838_1_667 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_537 p) (ec53995_4838_1_270 p η)

@[reducible] noncomputable def ec53995_4838_1_669 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1612) ec53995_4838_1_56 (ec53995_4838_1_610 p)

@[reducible] noncomputable def ec53995_4838_1_670 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53995_4838_1_64) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec53995_4838_1_64 ec53995_4838_1_36 ec53995_4838_1_568

@[reducible] noncomputable def ec53995_4838_1_672 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_164 (ec53995_4838_1_603 p)

@[reducible] noncomputable def ec53995_4838_1_680 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_539 p η) (ec53995_4838_1_285 p η)

@[reducible] noncomputable def ec53995_4838_1_686 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_241 p (ec53995_4838_1_586 p η)

@[reducible] noncomputable def ec53995_4838_1_688 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) (nat_lit 1) (ec53995_4838_1_646 p η) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80))

@[reducible] noncomputable def ec53995_4838_1_689 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_458 p η) ec53995_4838_1_391

@[reducible] noncomputable def ec53995_4838_1_691 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec53995_4838_1_646 p η) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec53995_4838_1_692 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_53) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) ec53995_4838_1_53 ec53995_4838_1_363 (ec53995_4838_1_379 p)

@[reducible] noncomputable def ec53995_4838_1_697 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_46) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_46 ec53995_4838_1_363 (ec53995_4838_1_392 p)

@[reducible] noncomputable def ec53995_4838_1_698 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_636 p ec53995_4838_1_73

@[reducible] noncomputable def ec53995_4838_1_702 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3856920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) ec53995_4838_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3856920) ec53995_4838_1_62 ec53995_4838_1_363 ec53995_4838_1_407

@[reducible] noncomputable def ec53995_4838_1_706 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53995_4838_1_41) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec53995_4838_1_41 (ec53995_4838_1_375 p) (ec53995_4838_1_405 p η)

@[reducible] noncomputable def ec53995_4838_1_713 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) ec53995_4838_1_60) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) ec53995_4838_1_60 (ec53995_4838_1_408 p) (ec53995_4838_1_382 p)

@[reducible] noncomputable def ec53995_4838_1_714 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45288601375364320854026000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_63) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45288601375364320854026000) ec53995_4838_1_63 (ec53995_4838_1_409 p) (ec53995_4838_1_377 p)

@[reducible] noncomputable def ec53995_4838_1_722 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630

@[reducible] noncomputable def ec53995_4838_1_733 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665

@[reducible] noncomputable def ec53995_4838_1_743 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670

@[reducible] noncomputable def ec53995_4838_1_756 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_118 η (ec53995_4838_1_698 p)

@[reducible] noncomputable def ec53995_4838_1_768 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η)

@[reducible] noncomputable def ec53995_4838_1_770 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p)

@[reducible] noncomputable def ec53995_4838_1_782 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63573772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_95) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63573772) ec53995_4838_1_95 ec53995_4838_1_363 (ec53995_4838_1_538 p)

@[reducible] noncomputable def ec53995_4838_1_792 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) ec53995_4838_1_116 (ec53995_4838_1_39 p) (ec53995_4838_1_692 p)

@[reducible] noncomputable def ec53995_4838_1_821 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45288601375364320854026000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_97) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45288601375364320854026000) ec53995_4838_1_97 (ec53995_4838_1_117 p) (ec53995_4838_1_714 p)

@[reducible] noncomputable def ec53995_4838_1_848 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63573772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_183) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63573772) ec53995_4838_1_183 ec53995_4838_1_35 (ec53995_4838_1_782 p)

@[reducible] noncomputable def ec53995_4838_1_851 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_646 p η) (ec53995_4838_1_537 p)

@[reducible] noncomputable def ec53995_4838_1_860 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_149) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) ec53995_4838_1_149 (ec53995_4838_1_117 p) (ec53995_4838_1_792 p)

@[reducible] noncomputable def ec53995_4838_1_863 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3856920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) ec53995_4838_1_102) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3856920) ec53995_4838_1_102 (ec53995_4838_1_408 p) ec53995_4838_1_702

@[reducible] noncomputable def ec53995_4838_1_867 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53995_4838_1_646 p η) (ec53995_4838_1_537 p)

@[reducible] noncomputable def ec53995_4838_1_870 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_26) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec53995_4838_1_26 (ec53995_4838_1_537 p) (ec53995_4838_1_691 p η)

@[reducible] noncomputable def ec53995_4838_1_871 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_30) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec53995_4838_1_30 (ec53995_4838_1_537 p) (ec53995_4838_1_688 p η)

@[reducible] noncomputable def ec53995_4838_1_876 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_107 (ec53995_4838_1_539 p η) (ec53995_4838_1_697 p)

@[reducible] noncomputable def ec53995_4838_1_882 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63573772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_233) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63573772) ec53995_4838_1_233 ec53995_4838_1_36 (ec53995_4838_1_848 p)

@[reducible] noncomputable def ec53995_4838_1_884 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p)

@[reducible] noncomputable def ec53995_4838_1_903 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45288601375364320854026000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_176) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45288601375364320854026000) ec53995_4838_1_176 ec53995_4838_1_363 (ec53995_4838_1_821 p)

@[reducible] noncomputable def ec53995_4838_1_919 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_174 (ec53995_4838_1_270 p η) (ec53995_4838_1_876 p η)

@[reducible] noncomputable def ec53995_4838_1_923 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_201) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) ec53995_4838_1_201 (ec53995_4838_1_406 p) (ec53995_4838_1_860 p)

@[reducible] noncomputable def ec53995_4838_1_924 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45288601375364320854026000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_195) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45288601375364320854026000) ec53995_4838_1_195 (ec53995_4838_1_112 p) (ec53995_4838_1_903 p)

@[reducible] noncomputable def ec53995_4838_1_936 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_42) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec53995_4838_1_42 (ec53995_4838_1_539 p η) (ec53995_4838_1_871 p η)

@[reducible] noncomputable def ec53995_4838_1_938 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_48) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec53995_4838_1_48 (ec53995_4838_1_539 p η) (ec53995_4838_1_870 p η)

@[reducible] noncomputable def ec53995_4838_1_942 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63573772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_247) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63573772) ec53995_4838_1_247 (ec53995_4838_1_408 p) (ec53995_4838_1_882 p)

@[reducible] noncomputable def ec53995_4838_1_954 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_275) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) ec53995_4838_1_275 (ec53995_4838_1_112 p) (ec53995_4838_1_923 p)

@[reducible] noncomputable def ec53995_4838_1_962 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec53995_4838_1_109 (ec53995_4838_1_270 p η) (ec53995_4838_1_936 p η)

@[reducible] noncomputable def ec53995_4838_1_963 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_101) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec53995_4838_1_101 (ec53995_4838_1_270 p η) (ec53995_4838_1_938 p η)

@[reducible] noncomputable def ec53995_4838_1_964 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63573772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_295) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63573772) ec53995_4838_1_295 ec53995_4838_1_33 (ec53995_4838_1_942 p)

@[reducible] noncomputable def ec53995_4838_1_969 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45288601375364320854026000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_248) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45288601375364320854026000) ec53995_4838_1_248 (ec53995_4838_1_431 p) (ec53995_4838_1_924 p)

@[reducible] noncomputable def ec53995_4838_1_972 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_216) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_216 (ec53995_4838_1_570 p η) (ec53995_4838_1_919 p η)

@[reducible] noncomputable def ec53995_4838_1_982 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_300) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) ec53995_4838_1_300 (ec53995_4838_1_431 p) (ec53995_4838_1_954 p)

@[reducible] noncomputable def ec53995_4838_1_983 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63573772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_326) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63573772) ec53995_4838_1_326 ec53995_4838_1_188 (ec53995_4838_1_964 p)

@[reducible] noncomputable def ec53995_4838_1_994 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_154) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec53995_4838_1_154 (ec53995_4838_1_570 p η) (ec53995_4838_1_963 p η)

@[reducible] noncomputable def ec53995_4838_1_995 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_157) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec53995_4838_1_157 (ec53995_4838_1_570 p η) (ec53995_4838_1_962 p η)

@[reducible] noncomputable def ec53995_4838_1_997 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45288601375364320854026000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_303) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45288601375364320854026000) ec53995_4838_1_303 (ec53995_4838_1_373 p) (ec53995_4838_1_969 p)

@[reducible] noncomputable def ec53995_4838_1_1002 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63573772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) ec53995_4838_1_347) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63573772) ec53995_4838_1_347 (ec53995_4838_1_94 p) (ec53995_4838_1_983 p)

@[reducible] noncomputable def ec53995_4838_1_1006 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_258) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_258 (ec53995_4838_1_599 p η) (ec53995_4838_1_972 p η)

@[reducible] noncomputable def ec53995_4838_1_1008 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_316) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) ec53995_4838_1_316 (ec53995_4838_1_373 p) (ec53995_4838_1_982 p)

@[reducible] noncomputable def ec53995_4838_1_1009 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45288601375364320854026000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_320) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45288601375364320854026000) ec53995_4838_1_320 (ec53995_4838_1_39 p) (ec53995_4838_1_997 p)

@[reducible] noncomputable def ec53995_4838_1_1017 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p)

@[reducible] noncomputable def ec53995_4838_1_1033 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_191) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec53995_4838_1_191 (ec53995_4838_1_599 p η) (ec53995_4838_1_994 p η)

@[reducible] noncomputable def ec53995_4838_1_1034 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_199) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec53995_4838_1_199 (ec53995_4838_1_599 p η) (ec53995_4838_1_995 p η)

@[reducible] noncomputable def ec53995_4838_1_1039 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_341) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) ec53995_4838_1_341 (ec53995_4838_1_298 p η) (ec53995_4838_1_1008 p)

@[reducible] noncomputable def ec53995_4838_1_1040 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_309) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_309 (ec53995_4838_1_418 p η) (ec53995_4838_1_1006 p η)

@[reducible] noncomputable def ec53995_4838_1_1045 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45288601375364320854026000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) ec53995_4838_1_345) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45288601375364320854026000) ec53995_4838_1_345 (ec53995_4838_1_565 p) (ec53995_4838_1_1009 p)

@[reducible] noncomputable def ec53995_4838_1_1049 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_246) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec53995_4838_1_246 (ec53995_4838_1_418 p η) (ec53995_4838_1_1033 p η)

@[reducible] noncomputable def ec53995_4838_1_1050 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_261) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec53995_4838_1_261 (ec53995_4838_1_418 p η) (ec53995_4838_1_1034 p η)

@[reducible] noncomputable def ec53995_4838_1_1058 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p)

@[reducible] noncomputable def ec53995_4838_1_1061 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_319) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_319 (ec53995_4838_1_398 p) (ec53995_4838_1_1040 p η)

@[reducible] noncomputable def ec53995_4838_1_1069 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_361) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) ec53995_4838_1_361 (ec53995_4838_1_408 p) (ec53995_4838_1_1039 p η)

@[reducible] noncomputable def ec53995_4838_1_1071 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_307) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec53995_4838_1_307 (ec53995_4838_1_398 p) (ec53995_4838_1_1050 p η)

@[reducible] noncomputable def ec53995_4838_1_1072 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_308) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec53995_4838_1_308 (ec53995_4838_1_398 p) (ec53995_4838_1_1049 p η)

@[reducible] noncomputable def ec53995_4838_1_1076 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_380) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) ec53995_4838_1_380 (ec53995_4838_1_458 p η) (ec53995_4838_1_1069 p η)

@[reducible] noncomputable def ec53995_4838_1_1078 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) ec53995_4838_1_412) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) ec53995_4838_1_412 (ec53995_4838_1_4 η) (ec53995_4838_1_1076 p η)

@[reducible] noncomputable def ec53995_4838_1_1081 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_338) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_338 (ec53995_4838_1_867 p η) (ec53995_4838_1_1061 p η)

@[reducible] noncomputable def ec53995_4838_1_1083 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)

@[reducible] noncomputable def ec53995_4838_1_1099 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec53995_4838_1_324) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec53995_4838_1_324 (ec53995_4838_1_867 p η) (ec53995_4838_1_1071 p η)

@[reducible] noncomputable def ec53995_4838_1_1100 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_321) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec53995_4838_1_321 (ec53995_4838_1_867 p η) (ec53995_4838_1_1072 p η)

@[reducible] noncomputable def ec53995_4838_1_1101 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_365) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_365 (ec53995_4838_1_289 p η) (ec53995_4838_1_1081 p η)

@[reducible] noncomputable def ec53995_4838_1_1109 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)

@[reducible] noncomputable def ec53995_4838_1_1111 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)

@[reducible] noncomputable def ec53995_4838_1_1126 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_387) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_387 (ec53995_4838_1_112 p) (ec53995_4838_1_1101 p η)

@[reducible] noncomputable def ec53995_4838_1_1131 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_426) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_426 (ec53995_4838_1_431 p) (ec53995_4838_1_1126 p η)

@[reducible] noncomputable def ec53995_4838_1_1133 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_461) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_461 (ec53995_4838_1_373 p) (ec53995_4838_1_1131 p η)

@[reducible] noncomputable def ec53995_4838_1_1135 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_481) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_481 (ec53995_4838_1_646 p η) (ec53995_4838_1_1133 p η)

@[reducible] noncomputable def ec53995_4838_1_1137 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_501) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_501 (ec53995_4838_1_537 p) (ec53995_4838_1_1135 p η)

@[reducible] noncomputable def ec53995_4838_1_1138 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_536) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_536 (ec53995_4838_1_298 p η) (ec53995_4838_1_1137 p η)

@[reducible] noncomputable def ec53995_4838_1_1141 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_551) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_551 (ec53995_4838_1_458 p η) (ec53995_4838_1_1138 p η)

@[reducible] noncomputable def ec53995_4838_1_1149 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_581) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_581 (ec53995_4838_1_408 p) (ec53995_4838_1_1141 p η)

@[reducible] noncomputable def ec53995_4838_1_1152 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) ec53995_4838_1_598) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) ec53995_4838_1_598 (ec53995_4838_1_4 η) (ec53995_4838_1_1149 p η)

@[reducible] noncomputable def ec53995_4838_1_1158 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)

@[reducible] noncomputable def ec53995_4838_1_1544 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_599 p η

@[reducible] noncomputable def ec53995_4838_1_1545 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_270 p η

@[reducible] noncomputable def ec53995_4838_1_1546 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_418 p η

@[reducible] noncomputable def ec53995_4838_1_1547 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53995_4838_1_12) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_405 p η

@[reducible] noncomputable def ec53995_4838_1_1548 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_768 p η

@[reducible] noncomputable def ec53995_4838_1_1549 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1111 p η

@[reducible] noncomputable def ec53995_4838_1_1552 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_246) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1049 p η

@[reducible] noncomputable def ec53995_4838_1_1555 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_587 p η

@[reducible] noncomputable def ec53995_4838_1_1557 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_436 p η

@[reducible] noncomputable def ec53995_4838_1_1561 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_451 p η

@[reducible] noncomputable def ec53995_4838_1_1568 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_867 p η

@[reducible] noncomputable def ec53995_4838_1_1570 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_333 p η

@[reducible] noncomputable def ec53995_4838_1_1571 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_667 p η

@[reducible] noncomputable def ec53995_4838_1_1572 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_306 p η

@[reducible] noncomputable def ec53995_4838_1_1573 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_281 p η

@[reducible] noncomputable def ec53995_4838_1_1574 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_437 p η

@[reducible] noncomputable def ec53995_4838_1_1578 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_403 p η

@[reducible] noncomputable def ec53995_4838_1_1585 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1568 p η

@[reducible] noncomputable def ec53995_4838_1_1589 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1549 p η

@[reducible] noncomputable def ec53995_4838_1_1590 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1555 p η

@[reducible] noncomputable def ec53995_4838_1_1592 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1572 p η

@[reducible] noncomputable def ec53995_4838_1_1595 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1574 p η

@[reducible] noncomputable def ec53995_4838_1_1600 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1544 p η

@[reducible] noncomputable def ec53995_4838_1_1602 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1545 p η

@[reducible] noncomputable def ec53995_4838_1_1604 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec53995_4838_1_246) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1552 p η

@[reducible] noncomputable def ec53995_4838_1_1605 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1561 p η

@[reducible] noncomputable def ec53995_4838_1_1606 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1557 p η

@[reducible] noncomputable def ec53995_4838_1_1610 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1570 p η

@[reducible] noncomputable def ec53995_4838_1_1611 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1548 p η

@[reducible] noncomputable def ec53995_4838_1_1612 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1573 p η

@[reducible] noncomputable def ec53995_4838_1_1613 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53995_4838_1_12) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1547 p η

@[reducible] noncomputable def ec53995_4838_1_1617 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1546 p η

@[reducible] noncomputable def ec53995_4838_1_1620 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1571 p η

@[reducible] noncomputable def ec53995_4838_1_1621 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1578 p η

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Realization
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Realizing a clock job

See the ERH manuscript, “Integral realization and estimates”. We construct only the
Correction output, as an integral signal `r`. See `Clock.realization`. The construction is
given in terms of the `Expr` syntax and independent of the specific formula synthesis method.

Initially we split the anchor into its cells, producing an integral vector. We run the
formula on that vector, using one split for each letter occurrence: each `block` operation
reads one whole vector component, multiplies by the letter, splits, and extracts one
component of the resulting vector. This agrees with the manuscript's prescription for
applying a letter after single-cell selection. Finally we sum over end cells.

Apart from controlling widths with a charge invariant, we must budget birth errors. We
use `Birth.Can`, so that composition adds errors; all postconditions persist at later
stages. The total error allowance for the formula depends just on the number of leaves.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Birth NumberField Real

namespace Realization

variable {C R : Type} [Fintype C] [CommRing R]

/-- Core operation: split an integral signal of controlled log-width. -/
def CanSplit (p : Params) (hold : (S : State) → C → (S.E → R) → Prop) : Prop :=
  ∀ (S : State) (x : S.E → R) {h : ℝ}, 0 ≤ h → h ≤ Q p → (∀ i, WidthLE (x i) h) →
    Can S (1 / Q p) fun T f (xs : T.E → C → R) =>
      (∀ i c, WidthLE (xs i c) (h + overhead p)) ∧
      IsSplit (hold T) (x ∘ f) (Function.swap xs)

end Realization

open Realization
open Fan (Bin)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Tag_Grades
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.instGradedMonoidProdNatMatrixAddSubgroupPathGrade _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path semantics for the clock potential

Instantiate the additive and multiplicative path calculus `Pot` in the tag test, using
spectra. A component has:

* position (cell);
* degree (number of letter steps from the anchor, upper bound);
* credit (number of tags passed everywhere in the target region for the degree).

All components also respect the forward reachability bound for the degree. A matrix of
grade `(d,c)` sends such signals to signals of degree increased by `d` and credit by `c`,
up to degree `2k`, block by block. This replaces explicit path tracing (§"Displacement
along a contributing path").
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

variable {k : Type} [Field k]

/-- Elements with spectrum confined to a given set (at a given tag). -/
def confined {m : ℕ} (A : SpectralAlgebra k m) (i : ℕ) (S : Set Momentum) :
    Submodule k A where
  carrier := {x | A.spec i x ⊆ S}
  zero_mem' := (A.spec_zero i).subset.trans (Set.empty_subset S)
  add_mem' hx hy := (A.spec_add i _ _).trans (Set.union_subset hx hy)
  smul_mem' c _ hx := (A.spec_smul_subset i c _).trans hx

namespace Speed

variable {p : Params} {C : Type} {s : Scene C}
variable (w : Speed p s) (A : SpectralAlgebra k p.m)

/-- Signals with given cell, degree, and credit. -/
def state (i : C) (n h : ℕ) : Submodule k A :=
  confined A p.m (s.cone i ∩ w.forward n) ⊓ confined A h (w.target n)ᶜ

variable {A}

lemma mem_state {i : C} {n h : ℕ} {x : A} :
    x ∈ w.state A i n h ↔
      A.spec p.m x ⊆ s.cone i ∩ w.forward n ∧ A.spec h x ⊆ (w.target n)ᶜ :=
  Iff.rfl

lemma state_mono {i : C} {n n' h h' : ℕ} (hn : n ≤ n') (hh : h' ≤ h) :
    w.state A i n h ≤ w.state A i n' h' := by
  intro x hx
  obtain ⟨hf, ht⟩ := w.mem_state.mp hx
  rw [w.mem_state]
  constructor
  · intro P hp
    exact ⟨(hf hp).1, w.forward_mono hn (hf hp).2⟩
  · intro P hp hP
    exact ht (A.spec_mono hh hp) (w.target_anti hn hP)

variable (A)

/-- Matrices of grade `(d,c)` in the spectral path interpretation. -/
def grade (d c : ℕ) : AddSubgroup (Matrix C C (Module.End k A)) where
  carrier := {M | ∀ (i j : C) (n h : ℕ), n + d ≤ 2 * p.k →
    ∀ x ∈ w.state A j n h, M i j x ∈ w.state A i (n + d) (h + c)}
  zero_mem' _ _ _ _ _ _ _ := Submodule.zero_mem _
  add_mem' hM hN i j n h hn x hx :=
    Submodule.add_mem _ (hM i j n h hn x hx) (hN i j n h hn x hx)
  neg_mem' hM i j n h hn x hx :=
    Submodule.neg_mem _ (hM i j n h hn x hx)

variable [Fintype C] [DecidableEq C]

/-- Path potential used with the correction formula criterion. -/
def pot : Pot C (Module.End k A) where
  grade := w.grade A
  mono hd hc _ hM i j n h hn x hx :=
    w.state_mono (Nat.add_le_add_left hd n) (Nat.add_le_add_left hc h)
      (hM i j n h ((Nat.add_le_add_left hd n).trans hn) x hx)
  one_mem i j n h hn x hx := by
    rw [Matrix.one_apply]
    split
    · subst j
      exact hx
    · exact Submodule.zero_mem _
  mul_mem {d e c g M N} hM hN i j n h hn x hx := by
    rw [Matrix.mul_apply, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    have hne : n + e ≤ 2 * p.k := by omega
    have hned : n + e + d ≤ 2 * p.k := by omega
    rw [add_comm d e, ← add_assoc n e d, add_comm c g, ← add_assoc h g c]
    exact hM i r (n + e) (h + g) hned _ (hN r j n h hne x hx)
  mask_mem t _ hM i j n h hn x hx := by
    rw [mask_apply]
    split
    · exact hM i j n h hn x hx
    · exact Submodule.zero_mem _

open scoped Matrix.Module

end Speed

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Tag_Correction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applying the correction formula in a tag test

Apply the formula's matrix criterion to the `Pot` instance from `Grades`. Split the selected
low letter into three pieces by horizontal cuts. Its middle piece has the positive credit
needed in the criterion, by the low-band condition. The side pieces meet the masked full-credit
conditions by speed, as in §"Eliminating the slow and Keep terms" in the ERH manuscript.

Letter values are normalized here by dividing by powers of `γ`, a scalar unit at the test place.
We scale the matrix conclusion back so that it directly compares to the integral circuit.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

variable {k : Type} [Field k] {C : Type}

/-- Letter assumptions in one job, interpreted in the spectral algebra. -/
structure LetterConditions (p : Params) (s : Scene C) {A : SpectralAlgebra k p.m} (γ : k)
    (u : Letter p.B → A) : Prop where
  letter_spec (l : Letter p.B) : A.spec p.m (u l) ⊆ s.letter
  bit_mul : u .bit * u .bit = u .bit
  low_sub_pad (i : Fin p.B) : u (.low i) - u (.pad i) = γ • u .bit
  low_pass : ∃ j : Fin p.B, ∀ P : Momentum,
    (↑(p.a / 4) : EReal) ≤ P.s → P.s ≤ (↑(4 * p.b) : EReal) →
      A.Pass 1 (u (.low j)) P

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Tag_Compare
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing actual splits with linear cuts

This is the comparison in the manuscript's lemma "Comparison of the two computations".
Here we compare *before* dividing by powers of `γ`. Up to the maximum degree, discrepancies
don't reach the target region. Splits of a zero input need not be zero. Only the sum identity
and spectral confinement are used, not uniqueness of splits.

Taken together with the correction formula in the linear model, this yields the one-job tag
claim abstracted inside the virtual spectral algebra (`trace_tag`).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

open scoped Matrix.Module

variable {k : Type} [Field k] {C : Type} {p : Params} {A : SpectralAlgebra k p.m} {s : Scene C}

/-- Spectral confinement supplied by the walls in a fan split. -/
def safeHold (s : Scene C) {m : ℕ} (A : SpectralAlgebra k m) (i : C) (x : A) : Prop :=
  A.spec m x ⊆ s.safe i

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Sizing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizing calculations for upgrading high digits

For fixed exponent `C`, the seeds have some polynomial bounds (with respect to `m`, or
even its log). Also we want a polynomial bound (possibly larger exponent `D`) on
various quantities in the final digit. Here we introduce a parameter `B`, used as the
slack parameter in the jobs. We can take it to be a sufficiently high power of log m.
In particular:

* m^C ≤ exp B, and the jobs can afford a total birth error within the high-precision
  budget.
* q-adic depth `r` * slots (both determined by B and other parameters) fits in j.
* Using a correction small on the scale of a job (`Job.widthGoal`), then scaling,
  yields a log width less than the digit-index scale by a margin of many log B and even of B.

Many growth estimates use the `scl` tactic.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Primes Real

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

namespace Size

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C : ℕ} (sz : Size Q s C)

section

variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)

/-- Instantiate clock parameters for any seed scale `M` within bounds. -/
def params : Params where
  q := Q.q
  m := s.m
  M := M
  B := sz.B
  q_lower := sz.q_large
  B_lower := sz.q_le
  m_lower := sz.B_small.trans s.b_le_m
  M_lower := lo
  m_upper := sz.m_le
  M_upper := hi.trans sz.poly_le

@[reducible] noncomputable def ec11169_3888_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_140

@[reducible] noncomputable def ec11169_3888_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_142

@[reducible] noncomputable def ec11169_3888_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_147

@[reducible] noncomputable def ec11169_3888_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_148

@[reducible] noncomputable def ec11169_3888_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_153

@[reducible] noncomputable def ec11169_3888_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_160

@[reducible] noncomputable def ec11169_3888_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_164

@[reducible] noncomputable def ec11169_3888_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_169

@[reducible] noncomputable def ec11169_3888_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_173

@[reducible] noncomputable def ec11169_3888_1_353 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_105) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_105 (ec11169_3888_1_231 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_348 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_359 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_111) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_111 (ec11169_3888_1_138 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_353 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_364 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_116) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_116 (ec11169_3888_1_171 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_359 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_365 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_125) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_125 (ec11169_3888_1_117 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_364 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_367 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_134) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_134 (ec11169_3888_1_243 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_365 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_368 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_140) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_140 (ec11169_3888_1_176 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_367 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_370 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_142) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_142 ec11169_3888_1_10 (ec11169_3888_1_368 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_375 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_147) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_147 (ec11169_3888_1_137 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_370 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_377 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_148) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_148 ec11169_3888_1_59 (ec11169_3888_1_375 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_378 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_153) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_153 (ec11169_3888_1_60 K ec_h0 ec_h1 Q) (ec11169_3888_1_377 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_380 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_160) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_160 (ec11169_3888_1_165 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_378 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_382 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_164) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_164 (ec11169_3888_1_250 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_380 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_383 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_169) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_169 (ec11169_3888_1_256 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_382 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_384 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_173) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_173 (ec11169_3888_1_219 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_383 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_387 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_608 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_166 K ec_h0 ec_h1 sa Q s

@[reducible] noncomputable def ec11169_3888_1_609 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_151 K ec_h0 ec_h1 sa Q s

@[reducible] noncomputable def ec11169_3888_1_610 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_64 K ec_h0 ec_h1 sa Q s

@[reducible] noncomputable def ec11169_3888_1_611 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_158 K ec_h0 ec_h1 sa Q s

@[reducible] noncomputable def ec11169_3888_1_613 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_118 K ec_h0 ec_h1 sa Q s

@[reducible] noncomputable def ec11169_3888_1_614 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_104 K ec_h0 ec_h1 sa Q s

@[reducible] noncomputable def ec11169_3888_1_615 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_114 K ec_h0 ec_h1 sa Q s

@[reducible] noncomputable def ec11169_3888_1_616 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_119 K ec_h0 ec_h1 sa Q s

@[reducible] noncomputable def ec11169_3888_1_618 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_246 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_619 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_239 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_624 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_311 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_628 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_216 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_630 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_229 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_631 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_222 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_632 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_223 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_633 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_249 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_635 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_209 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_636 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_233 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_638 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_319 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_641 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_252 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_642 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_204 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_645 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_170 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_4270_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_50 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_4270_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) ec11169_4270_1_0

@[reducible] noncomputable def ec11169_4270_1_54 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) ec11169_4270_1_0 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) ec11169_4270_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 708920) ec11169_4270_1_0

@[reducible] noncomputable def ec11169_4270_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec11169_4270_1_18

@[reducible] noncomputable def ec11169_4270_1_63 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec11169_4270_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec11169_4270_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec11169_4270_1_18

@[reducible] noncomputable def ec11169_4270_1_95 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) ec11169_4270_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) ec11169_4270_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 708920) ec11169_4270_1_53

@[reducible] noncomputable def ec11169_4270_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) ec11169_4270_1_53

@[reducible] noncomputable def ec11169_4270_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec11169_4270_1_60

@[reducible] noncomputable def ec11169_4270_1_117 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec11169_4270_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec11169_4270_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec11169_4270_1_60

@[reducible] noncomputable def ec11169_4270_1_141 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.m (ec11169_4270_1_50 K ec_h0 ec_h1 Q) sa s

@[reducible] noncomputable def ec11169_4270_1_156 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_4270_1_11 (ec11169_4270_1_50 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_4270_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) ec11169_4270_1_99

@[reducible] noncomputable def ec11169_4270_1_168 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.B K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_4270_1_200 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec11169_4270_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec11169_4270_1_102

@[reducible] noncomputable def ec11169_4270_1_207 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.R (ec11169_4270_1_50 K ec_h0 ec_h1 Q) sa s d

@[reducible] noncomputable def ec11169_4270_1_217 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_156 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_4270_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96713844208241449614704652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96713844208241449614704652) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96713844208241449614704652) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96713844208241449614704652))

@[reducible] noncomputable def ec11169_4270_1_227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec11169_4270_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec11169_4270_1_234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec11169_4270_1_236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 708920) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 708920))

@[reducible] noncomputable def ec11169_4270_1_237 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_4270_1_11 (ec11169_4270_1_141 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_4270_1_238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3932440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3932440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3932440) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3932440))

@[reducible] noncomputable def ec11169_4270_1_247 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867458276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867458276) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867458276) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 516508834063867458276))

@[reducible] noncomputable def ec11169_4270_1_255 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec11169_4270_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) ec11169_4270_1_159 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159

@[reducible] noncomputable def ec11169_4270_1_257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4620812416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4620812416) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4620812416) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4620812416))

@[reducible] noncomputable def ec11169_4270_1_260 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec11169_4270_1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec11169_4270_1_264 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 352284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 352284) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 352284) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 352284))

@[reducible] noncomputable def ec11169_4270_1_266 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d)

@[reducible] noncomputable def ec11169_4270_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 605024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 605024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 605024) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 605024))

@[reducible] noncomputable def ec11169_4270_1_271 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 351644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 351644) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 351644) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 351644))

@[reducible] noncomputable def ec11169_4270_1_272 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50730772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50730772) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50730772) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50730772))

@[reducible] noncomputable def ec11169_4270_1_274 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 139943940) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 139943940) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 139943940) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 139943940))

@[reducible] noncomputable def ec11169_4270_1_279 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 139943944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 139943944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 139943944) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 139943944))

@[reducible] noncomputable def ec11169_4270_1_282 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

@[reducible] noncomputable def ec11169_4270_1_296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 788280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 788280) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 788280))

@[reducible] noncomputable def ec11169_4270_1_297 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70636) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70636) (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70636))

@[reducible] noncomputable def ec11169_4270_1_300 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ @Inv.inv Real Real.instInv (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d)

@[reducible] noncomputable def ec11169_4270_1_304 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_11 (ec11169_4270_1_168 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4270_1_311 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec11169_4270_1_217 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_4270_1_315 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_266 K ec_h0 ec_h1 sa Q s d)

@[reducible] noncomputable def ec11169_4270_1_316 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_4270_1_331 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec11169_4270_1_266 K ec_h0 ec_h1 sa Q s d)

@[reducible] noncomputable def ec11169_4270_1_364 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ Real.exp (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4270_1_366 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4270_1_368 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_300 K ec_h0 ec_h1 sa Q s d)

@[reducible] noncomputable def ec11169_4270_1_375 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_364 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4270_1_388 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_316 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_4270_1_393 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 160) (ec11169_4270_1_315 K ec_h0 ec_h1 sa Q s d)

@[reducible] noncomputable def ec11169_4270_1_400 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4270_1_403 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec11169_4270_1_266 K ec_h0 ec_h1 sa Q s d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

end

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Bank
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- The bank's guarantee for `o`. `Z` controls how far a shared factor is localized. -/
structure ValidAt (q m C : ℕ) (Z : ℝ) (V : View Plane E) (o : Sig n E (𝓞 K)) :
    Prop where
  M_lower : 1000 * (q : ℝ) ≤ S.M
  M_upper : S.M ≤ (m : ℝ) ^ C
  card_X : Fintype.card S.X ≤ m ^ C
  card_W : Fintype.card S.W ≤ m ^ C
  sectors (i : S.W) : ClockTriple q S.M (S.Ix (S.key i)) (S.Iy i) (S.Iw i)
  ix_bound (i : S.X) : (S.Ix i).MBound S.M
  overlap (P : Plane) : Nat.card {i : S.X // (S.Ix i).interior P} ≤ 2
  width_x (i : S.X) (j : Fin n) (e : E) : WidthLE (S.x i j e) (Real.log m ^ C)
  width_y (i : S.W) (j : Fin n) (e : E) : WidthLE (S.y i j e) (Real.log m ^ C)
  holds_x (i : S.X) (j : Fin n) : V.center.HoldsOn (S.Ux i) (S.x i j)
  holds_y (i : S.W) (j : Fin n) : V.center.HoldsOn (S.Uy i) (S.y i j)
  x_wall (i : S.X) (P : Plane) :
    ¬ (S.Ix i).interior P → Z * ‖P‖ ≤ (S.Ux i).support P
  y_wall (i : S.W) (P : Plane) :
    ¬ (S.Iy i).interior P → S.M ^ 10 * ‖P‖ ≤ (S.Uy i).support P
  perm_pos (i : S.W) : V.center.Holds ((1000 : ℝ) • axis) (S.perm i)
  perm_neg (i : S.W) : V.center.Holds ((-1000 : ℝ) • axis) (S.perm i)
  eq : o = ∑ i, scramble (S.perm i) (S.w i)
  agree {k : Type} [Field k] {A : SpectralAlgebra k m} (t : CoreTest K A E) (ht : t.Available V)
      (i : S.W) (j : Fin n) (P : Momentum) (hp : (S.Iw i).Endpoint P) :
    A.Pass m (t.eval (S.w i j - S.x (S.key i) j * S.y i j)) P
  localize {k : Type} [Field k] {A : SpectralAlgebra k m} (t : CoreTest K A E) (ht : t.Available V)
      (i : S.W) (j : Fin n) (P : Momentum) (hh : P.ClockHoriz)
      (hp : ¬ (S.Iw i).Endpoint P) :
    A.Pass m (t.eval (S.w i j)) P

/-- Bank to use in the upgrade. -/
abbrev Valid (q m C : ℕ) :=
  S.ValidAt q m C (splitZ m S.M)

end SeedBank

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end


