-- Prove2me | Definitions.hex_05.hex_a6.Def_OAIQ844VE272
-- name    : OAIQ844VE272
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:19:26.689487+00:00
-- url     : https://prove2.me/theorems/05a6288f-2e65-5a1a-840c-9269bc72ee53
-- title:
--   Definitions bundle OAIQ844VE272 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 43 declarations of OpenAI's Lean: 43 definitions. The definitions and types are `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_1`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_10`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_11`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_12`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_13`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_14`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_15`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_16`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_17`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_18`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_19`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_2`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_20`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_21`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_22`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_23`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_24`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_25`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_26`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_27`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_28`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_29`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_3`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_30`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_31`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_32`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_33`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_34`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_35`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_36`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_37`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_38`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_39`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_40`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_41`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_42`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_43`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_44`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_5`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_6` and 3 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_HerbrandSearch_Computability`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HerbrandSearch/Computability.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE247` and `OAIQ844VE259` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE286`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_5c.hex_b5.Def_OAIQ844VE247
import Definitions.hex_49.hex_72.Def_OAIQ844VE259

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Computability
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repEmbedding _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repWithBot _root_.OAI.NumberTheory.Transcendence.Effective.repWithTop
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness and computability of the validity test

For fixed theory, query and clock the test is computable uniformly in the
numeric parameters and the stage cutoff.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch

open OAI.NumberTheory.Transcendence.Effective
open Herbrand

/-! ## Effective operations on tests -/

/-! ## Computing ground terms -/

/-! ## Game and goals -/

attribute [local instance] OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest
@[reducible] noncomputable def ec49189_2943_1_1 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest

@[reducible] noncomputable def ec49189_2943_1_2 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec49189_2943_1_3 :
    {β : List.{0} Nat → Type} → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} Nat) → ((x : List.{0} Nat) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((x : List.{0} Nat) → β x) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (List.{0} Nat)

@[reducible] noncomputable def ec49189_2943_1_5 :
    Prop → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Prop OAI.NumberTheory.Transcendence.Effective.repProp

@[reducible] noncomputable def ec49189_2943_1_6 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Option.{0} Nat) :=
  @OAI.NumberTheory.Transcendence.Effective.repOption.{0} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec49189_2943_1_7 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec49189_2943_1_8 :
    Bool → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Bool OAI.NumberTheory.Transcendence.Effective.repBool

@[reducible] noncomputable def ec49189_2943_1_9 :
    Nat → Option.{0} Nat → Prod.{0, 0} Nat (Option.{0} Nat) :=
  @Prod.mk.{0, 0} Nat (Option.{0} Nat)

@[reducible] noncomputable def ec49189_2943_1_10 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec49189_2943_1_7

@[reducible] noncomputable def ec49189_2943_1_11 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.World.D OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.ground)) :=
  @OAI.NumberTheory.Transcendence.Effective.repList.{0} (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.World.D OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.ground) OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec49189_2943_1_12 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.World.D OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.ground → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.World.D OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.ground) OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec49189_2943_1_13 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec49189_2943_1_14 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec49189_2943_1_10

@[reducible] noncomputable def ec49189_2943_1_15 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec49189_2943_1_16 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.constNat ec49189_2943_1_15

@[reducible] noncomputable def ec49189_2943_1_17 :
    List.{0} Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (List.{0} Nat) ec49189_2943_1_0

@[reducible] noncomputable def ec49189_2943_1_18 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.constNat ec49189_2943_1_13

@[reducible] noncomputable def ec49189_2943_1_19 :
    Option.{0} Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Option.{0} Nat) ec49189_2943_1_6

@[reducible] noncomputable def ec49189_2943_1_20 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (y : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest

@[reducible] noncomputable def ec49189_2943_1_21 :
    List.{0} Nat → List.{0} Nat :=
  @List.cons.{0} Nat ec49189_2943_1_15

@[reducible] noncomputable def ec49189_2943_1_22 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (a : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest

@[reducible] noncomputable def ec49189_2943_1_23 :
    List.{0} Nat → List.{0} Nat :=
  @List.cons.{0} Nat ec49189_2943_1_13

@[reducible] noncomputable def ec49189_2943_1_24 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} Nat (Option.{0} Nat)) :=
  @OAI.NumberTheory.Transcendence.Effective.repProd.{0, 0} Nat (Option.{0} Nat) OAI.NumberTheory.Transcendence.Effective.repNat ec49189_2943_1_6

@[reducible] noncomputable def ec49189_2943_1_25 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  ec49189_2943_1_2 ec49189_2943_1_13

@[reducible] noncomputable def ec49189_2943_1_26 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Atom → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Atom ec49189_2943_1_24

@[reducible] noncomputable def ec49189_2943_1_27 :
    (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_20

@[reducible] noncomputable def ec49189_2943_1_28 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Bool → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Bool (fun (x : Bool) ↦ Bool) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) Bool.not

@[reducible] noncomputable def ec49189_2943_1_29 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) :=
  @ec49189_2943_1_3 (fun (e : List.{0} Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_0 fun (x : List.{0} Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest

@[reducible] noncomputable def ec49189_2943_1_30 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} Nat → Nat) :=
  @ec49189_2943_1_3 (fun (args : List.{0} Nat) ↦ Nat) ec49189_2943_1_0 fun (x : List.{0} Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec49189_2943_1_31 :
    Prod.{0, 0} Nat (Option.{0} Nat) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Prod.{0, 0} Nat (Option.{0} Nat)) ec49189_2943_1_24

@[reducible] noncomputable def ec49189_2943_1_32 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec49189_2943_1_28 OAI.NumberTheory.Transcendence.Effective.eff_bool_not

@[reducible] noncomputable def ec49189_2943_1_33 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Atom → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Atom (fun (i : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Atom) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_24 fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Atom) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest

@[reducible] noncomputable def ec49189_2943_1_34 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Bool → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Bool (fun (b : Bool) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (b : Bool) ↦ @Eq.{1} Bool b Bool.true

@[reducible] noncomputable def ec49189_2943_1_35 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Option.{0} α) (@OAI.NumberTheory.Transcendence.Effective.repOption.{0} α inst) (@Option.none.{0} α)

@[reducible] noncomputable def ec49189_2943_1_36 :
    (List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_29

@[reducible] noncomputable def ec49189_2943_1_37 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (fun (f : Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_22 fun (x : Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest

@[reducible] noncomputable def ec49189_2943_1_38 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec49189_2943_1_34 OAI.NumberTheory.Transcendence.Effective.eff_bool_coe

@[reducible] noncomputable def ec49189_2943_1_39 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_32 ec49189_2943_1_7

@[reducible] noncomputable def ec49189_2943_1_40 :
    (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ ec49189_2943_1_20)

@[reducible] noncomputable def ec49189_2943_1_41 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec49189_2943_1_35 OAI.NumberTheory.Transcendence.Effective.can_none.{0}

@[reducible] noncomputable def ec49189_2943_1_42 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  ec49189_2943_1_40 OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.or

@[reducible] noncomputable def ec49189_2943_1_43 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  ec49189_2943_1_40 OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and

@[reducible] noncomputable def ec49189_2943_1_44 :
    (List.{0} Nat → List.{0} Nat) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (List.{0} Nat → List.{0} Nat) (@ec49189_2943_1_3 (fun (tail : List.{0} Nat) ↦ List.{0} Nat) ec49189_2943_1_0 fun (x : List.{0} Nat) ↦ ec49189_2943_1_0)

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
end


