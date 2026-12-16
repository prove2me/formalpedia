-- Prove2me | Definitions.hex_71.hex_1e.Def_OAIQ842AE010
-- name    : OAIQ842AE010
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:21:23.65756+00:00
-- url     : https://prove2.me/theorems/711e889d-c0e8-550d-a34d-ea09786199ac
-- title:
--   Definitions bundle OAIQ842AE010 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3911 declarations of OpenAI's Lean: 3911 definitions. The definitions and types are `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_600`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_601`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_602`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_603`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_604`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_605`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_606`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_608`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_611`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_612`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_613`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_614`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_617`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_618`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_619`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_620`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_621`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_622`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_624`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_625`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_626`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_627`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_628`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_630`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_631`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_632`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_635`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_636`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_637`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_638`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_639`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_640`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_641`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_644`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_645`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_647`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_648`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_649`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_650`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_651` and 3871 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ABC_Effective_Fold_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/PaddedPath.lean), [`ABC_Effective_Price_Budget`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Price/Budget.lean).
--
--   **Imports.** It imports the bundles `OAIQ842AE005`, `OAIQ842AE006` and `OAIQ842AE007` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ842AE014`; the statements `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3359`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3359_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3395`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3395_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3580`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3580_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3618`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3618_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3632`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3632_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3776`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3776_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3890`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3890_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3891`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3891_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3899`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3899_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3901`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3901_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3938`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3938_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4037`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4037_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4045`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4045_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4048`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4048_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4055`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4055_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4059`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4059_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4065`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4065_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4067`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4067_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4069`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4069_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4071`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4071_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4073`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4073_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4076`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4076_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4077`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4077_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1931_1_2824`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_2824_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1931_1_2836` and `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_2836_q842`; the proofs of `OAI_NumberTheory_ABC_Effective_Fold_Pad_wrap`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.wrap_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1470_1_447`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_447_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3359`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3359_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3395`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3395_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3580`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3580_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3618`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3618_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3632`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3632_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3776`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3776_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3890`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3890_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3891`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3891_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3899`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3899_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3901`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3901_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3938`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3938_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4037`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4037_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4045`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4045_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4048`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4048_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4055`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4055_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4059`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4059_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4065`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4065_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4067`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4067_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4069`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4069_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4071`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4071_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4073`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4073_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4076`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4076_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4077`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4077_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1931_1_2824`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_2824_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1931_1_2836`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_2836_q842`, `OAI_NumberTheory_ABC_Effective_Price_height_gap`, `OAI.NumberTheory.ABC.Effective.Price.height_gap_q842`, `OAI_NumberTheory_ABC_Effective_Price_tall_height`, `OAI.NumberTheory.ABC.Effective.Price.tall_height_q842`, `OAI_NumberTheory_ABC_Effective_Price_transfer_cost_le_card_primes` and `OAI.NumberTheory.ABC.Effective.Price.transfer_cost_le_card_primes_q842`.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_d6.hex_3d.Def_OAIQ842AE005
import Definitions.hex_ee.hex_02.Def_OAIQ842AE006
import Definitions.hex_7d.hex_7a.Def_OAIQ842AE007

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_PaddedPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From a folded path to a transport on the pad

Match each block of pads to its right translate by a small mask.
A repair modulo `ℓ^s` connects this translate to the encoded list.
Centrality lets us use the same match at the other end of the path,
after repairing the small translation for `ℓ`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
    (b : Pad p P L)

variable (y : p.Label → ℤ)

variable (small : ∀ ℓ, |(y (some ℓ) : ℝ)| ≤ exp (p.X ^ 6))
    (cong : ∀ ℓ : p.primes, (ℓ.val : ℤ) ^ p.s ∣ y none - y (some ℓ))
include small cong

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_69 :
    Nat :=
  ec4237_2497_1_61 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_600 :
    Nat :=
  Nat.add ec4237_2497_1_441 ec4237_2497_1_547

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_601 :
    Nat :=
  ec4237_2497_1_17 ec4237_2497_1_599

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_602 :
    Nat :=
  ec4237_2497_1_17 ec4237_2497_1_600

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_603 :
    Nat :=
  Nat.add ec4237_2497_1_407 ec4237_2497_1_569

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_604 :
    Nat :=
  Nat.add ec4237_2497_1_504 ec4237_2497_1_521

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_605 :
    Nat :=
  Nat.add ec4237_2497_1_505 ec4237_2497_1_528

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_606 :
    Nat :=
  ec4237_2497_1_2 ec4237_2497_1_603

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_608 :
    Nat :=
  Nat.add ec4237_2497_1_541 ec4237_2497_1_519

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_611 :
    Nat :=
  Nat.add ec4237_2497_1_543 ec4237_2497_1_544

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_612 :
    Nat :=
  Nat.add ec4237_2497_1_580 ec4237_2497_1_496

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_613 :
    Nat :=
  Nat.add ec4237_2497_1_549 ec4237_2497_1_548

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_614 :
    Nat :=
  Nat.add ec4237_2497_1_555 ec4237_2497_1_542

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_617 :
    Nat :=
  Nat.add ec4237_2497_1_329 ec4237_2497_1_604

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_618 :
    Nat :=
  Nat.add ec4237_2497_1_552 ec4237_2497_1_568

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_619 :
    Nat :=
  Nat.add ec4237_2497_1_587 ec4237_2497_1_507

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_620 :
    Nat :=
  Nat.add ec4237_2497_1_575 ec4237_2497_1_558

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_621 :
    Nat :=
  Nat.add ec4237_2497_1_455 ec4237_2497_1_605

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_622 :
    Nat :=
  Nat.add ec4237_2497_1_597 ec4237_2497_1_514

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_624 :
    Nat :=
  Nat.add ec4237_2497_1_562 ec4237_2497_1_595

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_625 :
    Nat :=
  Nat.add ec4237_2497_1_588 ec4237_2497_1_576

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_626 :
    Nat :=
  Nat.add ec4237_2497_1_579 ec4237_2497_1_586

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_627 :
    Nat :=
  Nat.add ec4237_2497_1_522 ec4237_2497_1_608

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_628 :
    Nat :=
  Nat.add ec4237_2497_1_602 ec4237_2497_1_567

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_630 :
    Nat :=
  Nat.add ec4237_2497_1_518 ec4237_2497_1_613

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_631 :
    Nat :=
  Nat.add ec4237_2497_1_538 ec4237_2497_1_612

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_632 :
    Nat :=
  Nat.add ec4237_2497_1_560 ec4237_2497_1_611

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_635 :
    Nat :=
  Nat.add ec4237_2497_1_592 ec4237_2497_1_601

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_636 :
    Nat :=
  Nat.add ec4237_2497_1_377 ec4237_2497_1_626

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_637 :
    Nat :=
  Nat.add ec4237_2497_1_563 ec4237_2497_1_614

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_638 :
    Nat :=
  Nat.add ec4237_2497_1_594 ec4237_2497_1_606

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_639 :
    Nat :=
  Nat.add ec4237_2497_1_554 ec4237_2497_1_619

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_640 :
    Nat :=
  Nat.add ec4237_2497_1_570 ec4237_2497_1_618

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_641 :
    Nat :=
  Nat.add ec4237_2497_1_581 ec4237_2497_1_622

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_644 :
    Nat :=
  Nat.add ec4237_2497_1_598 ec4237_2497_1_621

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_645 :
    Nat :=
  Nat.add ec4237_2497_1_559 ec4237_2497_1_630

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_647 :
    Nat :=
  Nat.add ec4237_2497_1_628 ec4237_2497_1_620

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_648 :
    Nat :=
  Nat.add ec4237_2497_1_617 ec4237_2497_1_637

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_649 :
    Nat :=
  Nat.add ec4237_2497_1_635 ec4237_2497_1_624

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_650 :
    Nat :=
  Nat.add ec4237_2497_1_627 ec4237_2497_1_631

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_651 :
    Nat :=
  Nat.add ec4237_2497_1_625 ec4237_2497_1_638

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_652 :
    Nat :=
  Nat.add ec4237_2497_1_632 ec4237_2497_1_639

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_653 :
    Nat :=
  Nat.add ec4237_2497_1_640 ec4237_2497_1_641

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_654 :
    Nat :=
  Nat.add ec4237_2497_1_636 ec4237_2497_1_649

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_655 :
    Nat :=
  Nat.add ec4237_2497_1_651 ec4237_2497_1_647

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Price_Budget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC
open Real (log)

variable (p : Params)

@[reducible] noncomputable def ec59007_541_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec59007_541_1_27

@[reducible] noncomputable def ec59007_541_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_48

@[reducible] noncomputable def ec59007_541_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_541_1_25

@[reducible] noncomputable def ec59007_541_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_541_1_28

@[reducible] noncomputable def ec59007_541_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_45

@[reducible] noncomputable def ec59007_541_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_541_1_25

@[reducible] noncomputable def ec59007_541_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_45

@[reducible] noncomputable def ec59007_541_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec59007_541_1_26

@[reducible] noncomputable def ec59007_541_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_48

@[reducible] noncomputable def ec59007_541_1_69 :
    Nat :=
  ec59007_541_1_61 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_72 :
    Nat :=
  ec59007_541_1_63 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_77 :
    Nat :=
  ec59007_541_1_59 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_80 :
    Nat :=
  ec59007_541_1_56 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_76

@[reducible] noncomputable def ec59007_541_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_66

@[reducible] noncomputable def ec59007_541_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_66

@[reducible] noncomputable def ec59007_541_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_81

@[reducible] noncomputable def ec59007_541_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_67

@[reducible] noncomputable def ec59007_541_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_73

@[reducible] noncomputable def ec59007_541_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_73

@[reducible] noncomputable def ec59007_541_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_76

@[reducible] noncomputable def ec59007_541_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_67

@[reducible] noncomputable def ec59007_541_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_81

@[reducible] noncomputable def ec59007_541_1_105 :
    Nat :=
  ec59007_541_1_88 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_108 :
    Nat :=
  ec59007_541_1_86 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_109 :
    Nat :=
  ec59007_541_1_59 ec59007_541_1_22

@[reducible] noncomputable def ec59007_541_1_111 :
    Nat :=
  ec59007_541_1_100 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_113 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec59007_541_1_72

@[reducible] noncomputable def ec59007_541_1_114 :
    Nat :=
  ec59007_541_1_103 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_115 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_541_1_69

@[reducible] noncomputable def ec59007_541_1_116 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_541_1_80

@[reducible] noncomputable def ec59007_541_1_118 :
    Nat :=
  ec59007_541_1_84 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_120 :
    Nat :=
  ec59007_541_1_99 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_123 :
    Nat :=
  ec59007_541_1_56 ec59007_541_1_2

@[reducible] noncomputable def ec59007_541_1_124 :
    Nat :=
  ec59007_541_1_94 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_126 :
    Nat :=
  ec59007_541_1_90 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_127 :
    Nat :=
  ec59007_541_1_89 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_130 :
    Nat :=
  ec59007_541_1_102 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_133 :
    Nat :=
  ec59007_541_1_61 ec59007_541_1_22

@[reducible] noncomputable def ec59007_541_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_122

@[reducible] noncomputable def ec59007_541_1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_112

@[reducible] noncomputable def ec59007_541_1_136 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_112

@[reducible] noncomputable def ec59007_541_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_122

@[reducible] noncomputable def ec59007_541_1_138 :
    Nat :=
  ec59007_541_1_134 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_142 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_541_1_118

@[reducible] noncomputable def ec59007_541_1_144 :
    Nat :=
  ec59007_541_1_136 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_145 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_541_1_126

@[reducible] noncomputable def ec59007_541_1_146 :
    Nat :=
  ec59007_541_1_89 ec59007_541_1_8

@[reducible] noncomputable def ec59007_541_1_147 :
    Nat :=
  Nat.mul (nat_lit 20493) ec59007_541_1_108

@[reducible] noncomputable def ec59007_541_1_149 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_541_1_114

@[reducible] noncomputable def ec59007_541_1_150 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_541_1_111

@[reducible] noncomputable def ec59007_541_1_151 :
    Nat :=
  ec59007_541_1_88 ec59007_541_1_18

@[reducible] noncomputable def ec59007_541_1_154 :
    Nat :=
  ec59007_541_1_84 ec59007_541_1_12

@[reducible] noncomputable def ec59007_541_1_155 :
    Nat :=
  ec59007_541_1_100 ec59007_541_1_12

@[reducible] noncomputable def ec59007_541_1_156 :
    Nat :=
  ec59007_541_1_94 ec59007_541_1_0

@[reducible] noncomputable def ec59007_541_1_157 :
    Nat :=
  ec59007_541_1_90 ec59007_541_1_20

@[reducible] noncomputable def ec59007_541_1_158 :
    Nat :=
  ec59007_541_1_137 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_159 :
    Nat :=
  ec59007_541_1_99 ec59007_541_1_0

@[reducible] noncomputable def ec59007_541_1_161 :
    Nat :=
  ec59007_541_1_103 ec59007_541_1_8

@[reducible] noncomputable def ec59007_541_1_162 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_541_1_124

@[reducible] noncomputable def ec59007_541_1_165 :
    Nat :=
  ec59007_541_1_102 ec59007_541_1_20

@[reducible] noncomputable def ec59007_541_1_167 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_541_1_109

@[reducible] noncomputable def ec59007_541_1_169 :
    Nat :=
  ec59007_541_1_86 ec59007_541_1_18

@[reducible] noncomputable def ec59007_541_1_170 :
    Nat :=
  ec59007_541_1_135 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_171 :
    Nat → Nat :=
  Nat.add ec59007_541_1_142

@[reducible] noncomputable def ec59007_541_1_173 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec59007_541_1_116

@[reducible] noncomputable def ec59007_541_1_174 :
    Nat :=
  Nat.mul (nat_lit 439875) ec59007_541_1_144

@[reducible] noncomputable def ec59007_541_1_175 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_541_1_170

@[reducible] noncomputable def ec59007_541_1_176 :
    Nat :=
  ec59007_541_1_90 ec59007_541_1_42

@[reducible] noncomputable def ec59007_541_1_177 :
    Nat :=
  ec59007_541_1_134 ec59007_541_1_7

@[reducible] noncomputable def ec59007_541_1_178 :
    Nat :=
  ec59007_541_1_135 ec59007_541_1_23

@[reducible] noncomputable def ec59007_541_1_179 :
    Nat :=
  ec59007_541_1_89 ec59007_541_1_38

@[reducible] noncomputable def ec59007_541_1_181 :
    Nat :=
  ec59007_541_1_94 ec59007_541_1_39

@[reducible] noncomputable def ec59007_541_1_182 :
    Nat :=
  ec59007_541_1_84 ec59007_541_1_50

@[reducible] noncomputable def ec59007_541_1_183 :
    Nat :=
  ec59007_541_1_103 ec59007_541_1_38

@[reducible] noncomputable def ec59007_541_1_184 :
    Nat :=
  ec59007_541_1_88 ec59007_541_1_37

@[reducible] noncomputable def ec59007_541_1_185 :
    Nat :=
  ec59007_541_1_136 ec59007_541_1_23

@[reducible] noncomputable def ec59007_541_1_186 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_541_1_169

@[reducible] noncomputable def ec59007_541_1_187 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_541_1_158

@[reducible] noncomputable def ec59007_541_1_188 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_541_1_165

@[reducible] noncomputable def ec59007_541_1_189 :
    Nat :=
  ec59007_541_1_137 ec59007_541_1_7

@[reducible] noncomputable def ec59007_541_1_190 :
    Nat :=
  Nat.mul (nat_lit 7) ec59007_541_1_170

@[reducible] noncomputable def ec59007_541_1_191 :
    Nat :=
  ec59007_541_1_102 ec59007_541_1_42

@[reducible] noncomputable def ec59007_541_1_192 :
    Nat :=
  ec59007_541_1_99 ec59007_541_1_39

@[reducible] noncomputable def ec59007_541_1_194 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_541_1_159

@[reducible] noncomputable def ec59007_541_1_195 :
    Nat :=
  ec59007_541_1_100 ec59007_541_1_50

@[reducible] noncomputable def ec59007_541_1_196 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_541_1_155

@[reducible] noncomputable def ec59007_541_1_197 :
    Nat :=
  Nat.mul (nat_lit 12800) ec59007_541_1_151

@[reducible] noncomputable def ec59007_541_1_198 :
    Nat :=
  ec59007_541_1_86 ec59007_541_1_37

@[reducible] noncomputable def ec59007_541_1_199 :
    Nat :=
  Nat.mul (nat_lit 20493) ec59007_541_1_158

@[reducible] noncomputable def ec59007_541_1_202 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_541_1_176

@[reducible] noncomputable def ec59007_541_1_203 :
    Nat :=
  ec59007_541_1_135 ec59007_541_1_35

@[reducible] noncomputable def ec59007_541_1_204 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_541_1_195

@[reducible] noncomputable def ec59007_541_1_205 :
    Nat :=
  Nat.mul (nat_lit 594) ec59007_541_1_191

@[reducible] noncomputable def ec59007_541_1_206 :
    Nat :=
  ec59007_541_1_137 ec59007_541_1_40

@[reducible] noncomputable def ec59007_541_1_207 :
    Nat :=
  ec59007_541_1_136 ec59007_541_1_35

@[reducible] noncomputable def ec59007_541_1_208 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_541_1_183

@[reducible] noncomputable def ec59007_541_1_209 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_541_1_179

@[reducible] noncomputable def ec59007_541_1_210 :
    Nat :=
  ec59007_541_1_134 ec59007_541_1_40

@[reducible] noncomputable def ec59007_541_1_212 :
    Nat :=
  Nat.add ec59007_541_1_185 (nat_lit 0)

@[reducible] noncomputable def ec59007_541_1_216 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4370077)) ec59007_541_1_175

@[reducible] noncomputable def ec59007_541_1_219 :
    Nat :=
  ec59007_541_1_135 ec59007_541_1_75

@[reducible] noncomputable def ec59007_541_1_220 :
    Nat :=
  ec59007_541_1_137 ec59007_541_1_74

@[reducible] noncomputable def ec59007_541_1_221 :
    Nat :=
  Nat.mul (nat_lit 1280) ec59007_541_1_210

@[reducible] noncomputable def ec59007_541_1_222 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_541_1_207

@[reducible] noncomputable def ec59007_541_1_223 :
    Nat :=
  ec59007_541_1_134 ec59007_541_1_74

@[reducible] noncomputable def ec59007_541_1_225 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_541_1_203

@[reducible] noncomputable def ec59007_541_1_228 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec59007_541_1_212

@[reducible] noncomputable def ec59007_541_1_229 :
    Nat :=
  Nat.add ec59007_541_1_113 ec59007_541_1_123

@[reducible] noncomputable def ec59007_541_1_230 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_541_1_219

@[reducible] noncomputable def ec59007_541_1_232 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_541_1_220

@[reducible] noncomputable def ec59007_541_1_234 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_541_1_223

@[reducible] noncomputable def ec59007_541_1_254 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_541_1_245

@[reducible] noncomputable def ec59007_541_1_256 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec59007_541_1_245

@[reducible] noncomputable def ec59007_541_1_259 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_541_1_245

@[reducible] noncomputable def ec59007_541_1_260 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec59007_541_1_245

@[reducible] noncomputable def ec59007_541_1_272 :
    Nat :=
  Nat.add ec59007_541_1_154 ec59007_541_1_195

@[reducible] noncomputable def ec59007_541_1_274 :
    Nat :=
  Nat.add ec59007_541_1_162 ec59007_541_1_194

@[reducible] noncomputable def ec59007_541_1_277 :
    Nat :=
  Nat.add ec59007_541_1_182 ec59007_541_1_155

@[reducible] noncomputable def ec59007_541_1_279 :
    Nat :=
  Nat.add ec59007_541_1_147 ec59007_541_1_197

@[reducible] noncomputable def ec59007_541_1_280 :
    Nat :=
  ec59007_541_1_171 ec59007_541_1_196

@[reducible] noncomputable def ec59007_541_1_281 :
    Nat :=
  Nat.add ec59007_541_1_156 ec59007_541_1_192

@[reducible] noncomputable def ec59007_541_1_284 :
    Nat :=
  Nat.add ec59007_541_1_205 ec59007_541_1_145

@[reducible] noncomputable def ec59007_541_1_285 :
    Nat :=
  Nat.add ec59007_541_1_186 ec59007_541_1_184

@[reducible] noncomputable def ec59007_541_1_288 :
    Nat :=
  Nat.add ec59007_541_1_149 ec59007_541_1_209

@[reducible] noncomputable def ec59007_541_1_289 :
    Nat :=
  Nat.add ec59007_541_1_208 ec59007_541_1_146

@[reducible] noncomputable def ec59007_541_1_290 :
    Nat :=
  ec59007_541_1_171 ec59007_541_1_204

@[reducible] noncomputable def ec59007_541_1_292 :
    Nat :=
  ec59007_541_1_21 ec59007_541_1_277

@[reducible] noncomputable def ec59007_541_1_293 :
    Nat :=
  ec59007_541_1_6 ec59007_541_1_281

@[reducible] noncomputable def ec59007_541_1_294 :
    Nat :=
  ec59007_541_1_14 ec59007_541_1_279

@[reducible] noncomputable def ec59007_541_1_295 :
    Nat :=
  ec59007_541_1_21 ec59007_541_1_272

@[reducible] noncomputable def ec59007_541_1_298 :
    Nat :=
  Nat.add ec59007_541_1_188 ec59007_541_1_202

@[reducible] noncomputable def ec59007_541_1_301 :
    Nat :=
  ec59007_541_1_9 ec59007_541_1_285

@[reducible] noncomputable def ec59007_541_1_302 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_297

@[reducible] noncomputable def ec59007_541_1_303 :
    Nat :=
  ec59007_541_1_21 ec59007_541_1_289

@[reducible] noncomputable def ec59007_541_1_304 :
    Nat :=
  ec59007_541_1_6 ec59007_541_1_284

@[reducible] noncomputable def ec59007_541_1_305 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_297

@[reducible] noncomputable def ec59007_541_1_306 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec59007_541_1_288

@[reducible] noncomputable def ec59007_541_1_309 :
    Nat :=
  Nat.add ec59007_541_1_199 ec59007_541_1_221

@[reducible] noncomputable def ec59007_541_1_310 :
    Nat :=
  Nat.add ec59007_541_1_222 ec59007_541_1_190

@[reducible] noncomputable def ec59007_541_1_311 :
    Nat :=
  ec59007_541_1_302 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_312 :
    Nat :=
  ec59007_541_1_305 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_315 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307

@[reducible] noncomputable def ec59007_541_1_316 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_541_1_83 ec59007_541_1_260

@[reducible] noncomputable def ec59007_541_1_317 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec59007_541_1_298

@[reducible] noncomputable def ec59007_541_1_318 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307

@[reducible] noncomputable def ec59007_541_1_319 :
    Nat :=
  Nat.add ec59007_541_1_187 ec59007_541_1_234

@[reducible] noncomputable def ec59007_541_1_320 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_541_1_311

@[reducible] noncomputable def ec59007_541_1_321 :
    Nat :=
  ec59007_541_1_315 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_324 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_541_1_311

@[reducible] noncomputable def ec59007_541_1_325 :
    Nat :=
  ec59007_541_1_302 ec59007_541_1_11

@[reducible] noncomputable def ec59007_541_1_326 :
    Nat :=
  ec59007_541_1_305 ec59007_541_1_11

@[reducible] noncomputable def ec59007_541_1_328 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_541_1_311

@[reducible] noncomputable def ec59007_541_1_329 :
    Nat :=
  Nat.add ec59007_541_1_174 ec59007_541_1_230

@[reducible] noncomputable def ec59007_541_1_330 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_541_1_312

@[reducible] noncomputable def ec59007_541_1_331 :
    Nat :=
  ec59007_541_1_318 (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_332 :
    Nat :=
  ec59007_541_1_6 ec59007_541_1_309

@[reducible] noncomputable def ec59007_541_1_333 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec59007_541_1_310

@[reducible] noncomputable def ec59007_541_1_334 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_5

@[reducible] noncomputable def ec59007_541_1_335 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_541_1_321

@[reducible] noncomputable def ec59007_541_1_337 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_541_1_321

@[reducible] noncomputable def ec59007_541_1_338 :
    Nat :=
  ec59007_541_1_305 ec59007_541_1_33

@[reducible] noncomputable def ec59007_541_1_339 :
    Nat :=
  Nat.mul (nat_lit 8) ec59007_541_1_325

@[reducible] noncomputable def ec59007_541_1_341 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_541_1_326

@[reducible] noncomputable def ec59007_541_1_342 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_5

@[reducible] noncomputable def ec59007_541_1_343 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_541_1_321

@[reducible] noncomputable def ec59007_541_1_344 :
    Nat :=
  Nat.add ec59007_541_1_232 ec59007_541_1_206

@[reducible] noncomputable def ec59007_541_1_345 :
    Nat :=
  ec59007_541_1_302 ec59007_541_1_33

@[reducible] noncomputable def ec59007_541_1_346 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_541_1_331

@[reducible] noncomputable def ec59007_541_1_347 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 453075173584904047107728343039)) ec59007_541_1_324

@[reducible] noncomputable def ec59007_541_1_349 :
    Nat :=
  ec59007_541_1_9 ec59007_541_1_319

@[reducible] noncomputable def ec59007_541_1_350 :
    Nat :=
  ec59007_541_1_14 ec59007_541_1_329

@[reducible] noncomputable def ec59007_541_1_351 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_31

@[reducible] noncomputable def ec59007_541_1_352 :
    Nat :=
  ec59007_541_1_302 ec59007_541_1_79

@[reducible] noncomputable def ec59007_541_1_355 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_31

@[reducible] noncomputable def ec59007_541_1_356 :
    Nat :=
  ec59007_541_1_305 ec59007_541_1_79

@[reducible] noncomputable def ec59007_541_1_357 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_541_1_342

@[reducible] noncomputable def ec59007_541_1_360 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11787026741242634453384193637279)) ec59007_541_1_335

@[reducible] noncomputable def ec59007_541_1_362 :
    Nat :=
  ec59007_541_1_302 ec59007_541_1_117

@[reducible] noncomputable def ec59007_541_1_363 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_541_1_351

@[reducible] noncomputable def ec59007_541_1_365 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_78

@[reducible] noncomputable def ec59007_541_1_366 :
    Nat :=
  ec59007_541_1_305 ec59007_541_1_117

@[reducible] noncomputable def ec59007_541_1_367 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_78

@[reducible] noncomputable def ec59007_541_1_368 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_541_1_356

@[reducible] noncomputable def ec59007_541_1_373 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_541_1_361

@[reducible] noncomputable def ec59007_541_1_376 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_541_1_367

@[reducible] noncomputable def ec59007_541_1_377 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_131

@[reducible] noncomputable def ec59007_541_1_378 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_541_1_366

@[reducible] noncomputable def ec59007_541_1_380 :
    Nat :=
  ec59007_541_1_305 ec59007_541_1_141

@[reducible] noncomputable def ec59007_541_1_383 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_131

@[reducible] noncomputable def ec59007_541_1_384 :
    Nat :=
  ec59007_541_1_302 ec59007_541_1_141

@[reducible] noncomputable def ec59007_541_1_385 :
    Nat :=
  ec59007_541_1_305 ec59007_541_1_180

@[reducible] noncomputable def ec59007_541_1_386 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_139

@[reducible] noncomputable def ec59007_541_1_387 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_541_1_383

@[reducible] noncomputable def ec59007_541_1_388 :
    Nat :=
  ec59007_541_1_302 ec59007_541_1_180

@[reducible] noncomputable def ec59007_541_1_389 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_139

@[reducible] noncomputable def ec59007_541_1_396 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_193

@[reducible] noncomputable def ec59007_541_1_399 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_193

@[reducible] noncomputable def ec59007_541_1_400 :
    Nat :=
  ec59007_541_1_305 ec59007_541_1_201

@[reducible] noncomputable def ec59007_541_1_401 :
    Nat :=
  ec59007_541_1_302 ec59007_541_1_201

@[reducible] noncomputable def ec59007_541_1_403 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_541_1_401

@[reducible] noncomputable def ec59007_541_1_404 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_541_1_400

@[reducible] noncomputable def ec59007_541_1_405 :
    Nat :=
  ec59007_541_1_302 ec59007_541_1_227

@[reducible] noncomputable def ec59007_541_1_406 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_211

@[reducible] noncomputable def ec59007_541_1_407 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_211

@[reducible] noncomputable def ec59007_541_1_408 :
    Nat :=
  ec59007_541_1_305 ec59007_541_1_227

@[reducible] noncomputable def ec59007_541_1_411 :
    Nat :=
  ec59007_541_1_302 ec59007_541_1_233

@[reducible] noncomputable def ec59007_541_1_412 :
    Nat :=
  Nat.add ec59007_541_1_344 ec59007_541_1_177

@[reducible] noncomputable def ec59007_541_1_413 :
    Nat :=
  ec59007_541_1_305 ec59007_541_1_233

@[reducible] noncomputable def ec59007_541_1_414 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_226

@[reducible] noncomputable def ec59007_541_1_415 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_226

@[reducible] noncomputable def ec59007_541_1_416 :
    Nat :=
  ec59007_541_1_305 ec59007_541_1_246

@[reducible] noncomputable def ec59007_541_1_417 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_238

@[reducible] noncomputable def ec59007_541_1_418 :
    Nat :=
  ec59007_541_1_302 ec59007_541_1_246

@[reducible] noncomputable def ec59007_541_1_419 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_238

@[reducible] noncomputable def ec59007_541_1_422 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec59007_541_1_412

@[reducible] noncomputable def ec59007_541_1_423 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_244

@[reducible] noncomputable def ec59007_541_1_424 :
    Nat :=
  Nat.add ec59007_541_1_350 ec59007_541_1_216

@[reducible] noncomputable def ec59007_541_1_425 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_244

@[reducible] noncomputable def ec59007_541_1_426 :
    Nat :=
  ec59007_541_1_302 ec59007_541_1_261

@[reducible] noncomputable def ec59007_541_1_427 :
    Nat :=
  ec59007_541_1_305 ec59007_541_1_261

@[reducible] noncomputable def ec59007_541_1_428 :
    Nat :=
  Nat.add ec59007_541_1_228 ec59007_541_1_333

@[reducible] noncomputable def ec59007_541_1_432 :
    Nat :=
  ec59007_541_1_305 ec59007_541_1_275

@[reducible] noncomputable def ec59007_541_1_433 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_258

@[reducible] noncomputable def ec59007_541_1_434 :
    Nat :=
  ec59007_541_1_302 ec59007_541_1_275

@[reducible] noncomputable def ec59007_541_1_436 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_258

@[reducible] noncomputable def ec59007_541_1_451 :
    Nat :=
  Nat.mul (nat_lit 200) ec59007_541_1_434

@[reducible] noncomputable def ec59007_541_1_454 :
    Nat :=
  ec59007_541_1_302 ec59007_541_1_287

@[reducible] noncomputable def ec59007_541_1_456 :
    Nat :=
  ec59007_541_1_305 ec59007_541_1_287

@[reducible] noncomputable def ec59007_541_1_457 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_278

@[reducible] noncomputable def ec59007_541_1_459 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_278

@[reducible] noncomputable def ec59007_541_1_468 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_283

@[reducible] noncomputable def ec59007_541_1_472 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_283

@[reducible] noncomputable def ec59007_541_1_476 :
    Nat :=
  ec59007_541_1_315 ec59007_541_1_296

@[reducible] noncomputable def ec59007_541_1_477 :
    Nat :=
  ec59007_541_1_318 ec59007_541_1_296

@[reducible] noncomputable def ec59007_541_1_489 :
    Nat :=
  Nat.add ec59007_541_1_341 ec59007_541_1_328

@[reducible] noncomputable def ec59007_541_1_490 :
    Nat :=
  Nat.add ec59007_541_1_345 ec59007_541_1_339

@[reducible] noncomputable def ec59007_541_1_491 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 196607)) ec59007_541_1_489

@[reducible] noncomputable def ec59007_541_1_494 :
    Nat :=
  Nat.add ec59007_541_1_357 ec59007_541_1_337

@[reducible] noncomputable def ec59007_541_1_502 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15)) ec59007_541_1_494

@[reducible] noncomputable def ec59007_541_1_511 :
    Nat :=
  Nat.add ec59007_541_1_378 ec59007_541_1_352

@[reducible] noncomputable def ec59007_541_1_513 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399)) ec59007_541_1_511

@[reducible] noncomputable def ec59007_541_1_514 :
    Nat :=
  Nat.add ec59007_541_1_387 ec59007_541_1_365

@[reducible] noncomputable def ec59007_541_1_517 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63897599)) ec59007_541_1_514

@[reducible] noncomputable def ec59007_541_1_518 :
    Nat :=
  Nat.add ec59007_541_1_426 ec59007_541_1_320

@[reducible] noncomputable def ec59007_541_1_519 :
    Nat :=
  Nat.add ec59007_541_1_332 ec59007_541_1_422

@[reducible] noncomputable def ec59007_541_1_520 :
    Nat :=
  Nat.add ec59007_541_1_330 ec59007_541_1_426

@[reducible] noncomputable def ec59007_541_1_522 :
    Nat :=
  Nat.add ec59007_541_1_389 ec59007_541_1_399

@[reducible] noncomputable def ec59007_541_1_523 :
    Nat :=
  Nat.add ec59007_541_1_404 ec59007_541_1_384

@[reducible] noncomputable def ec59007_541_1_524 :
    Nat :=
  Nat.add ec59007_541_1_415 ec59007_541_1_363

@[reducible] noncomputable def ec59007_541_1_525 :
    Nat :=
  Nat.add ec59007_541_1_346 ec59007_541_1_425

@[reducible] noncomputable def ec59007_541_1_526 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24561254374)) ec59007_541_1_520

@[reducible] noncomputable def ec59007_541_1_527 :
    Nat :=
  Nat.add ec59007_541_1_385 ec59007_541_1_405

@[reducible] noncomputable def ec59007_541_1_528 :
    Nat :=
  ec59007_541_1_16 ec59007_541_1_525

@[reducible] noncomputable def ec59007_541_1_529 :
    Nat :=
  ec59007_541_1_19 ec59007_541_1_523

@[reducible] noncomputable def ec59007_541_1_530 :
    Nat :=
  ec59007_541_1_3 ec59007_541_1_524

@[reducible] noncomputable def ec59007_541_1_531 :
    Nat :=
  ec59007_541_1_3 ec59007_541_1_522

@[reducible] noncomputable def ec59007_541_1_532 :
    Nat :=
  Nat.add ec59007_541_1_419 ec59007_541_1_377

@[reducible] noncomputable def ec59007_541_1_533 :
    Nat :=
  Nat.add ec59007_541_1_457 ec59007_541_1_343

@[reducible] noncomputable def ec59007_541_1_534 :
    Nat :=
  ec59007_541_1_19 ec59007_541_1_527

@[reducible] noncomputable def ec59007_541_1_535 :
    Nat :=
  Nat.add ec59007_541_1_413 ec59007_541_1_401

@[reducible] noncomputable def ec59007_541_1_536 :
    Nat :=
  Nat.add ec59007_541_1_408 ec59007_541_1_403

@[reducible] noncomputable def ec59007_541_1_537 :
    Nat :=
  Nat.add ec59007_541_1_432 ec59007_541_1_362

@[reducible] noncomputable def ec59007_541_1_540 :
    Nat :=
  ec59007_541_1_16 ec59007_541_1_532

@[reducible] noncomputable def ec59007_541_1_548 :
    Nat :=
  Nat.add ec59007_541_1_477 ec59007_541_1_334

@[reducible] noncomputable def ec59007_541_1_549 :
    Nat :=
  Nat.add ec59007_541_1_406 ec59007_541_1_414

@[reducible] noncomputable def ec59007_541_1_551 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 491519999)) ec59007_541_1_537

@[reducible] noncomputable def ec59007_541_1_552 :
    Nat :=
  ec59007_541_1_19 ec59007_541_1_536

@[reducible] noncomputable def ec59007_541_1_553 :
    Nat :=
  ec59007_541_1_1 ec59007_541_1_535

@[reducible] noncomputable def ec59007_541_1_554 :
    Nat :=
  ec59007_541_1_3 ec59007_541_1_548

@[reducible] noncomputable def ec59007_541_1_555 :
    Nat :=
  ec59007_541_1_3 ec59007_541_1_549

@[reducible] noncomputable def ec59007_541_1_556 :
    Nat :=
  Nat.add ec59007_541_1_456 ec59007_541_1_388

@[reducible] noncomputable def ec59007_541_1_557 :
    Nat :=
  Nat.add ec59007_541_1_472 ec59007_541_1_386

@[reducible] noncomputable def ec59007_541_1_558 :
    Nat :=
  Nat.add ec59007_541_1_427 ec59007_541_1_411

@[reducible] noncomputable def ec59007_541_1_559 :
    Nat :=
  ec59007_541_1_19 ec59007_541_1_556

@[reducible] noncomputable def ec59007_541_1_560 :
    Nat :=
  Nat.add ec59007_541_1_423 ec59007_541_1_417

@[reducible] noncomputable def ec59007_541_1_561 :
    Nat :=
  ec59007_541_1_1 ec59007_541_1_558

@[reducible] noncomputable def ec59007_541_1_562 :
    Nat :=
  ec59007_541_1_3 ec59007_541_1_557

@[reducible] noncomputable def ec59007_541_1_563 :
    Nat :=
  ec59007_541_1_16 ec59007_541_1_560

@[reducible] noncomputable def ec59007_541_1_564 :
    Nat :=
  Nat.add ec59007_541_1_418 ec59007_541_1_454

@[reducible] noncomputable def ec59007_541_1_566 :
    Nat :=
  Nat.add ec59007_541_1_407 ec59007_541_1_476

@[reducible] noncomputable def ec59007_541_1_567 :
    Nat :=
  Nat.add ec59007_541_1_416 ec59007_541_1_451

@[reducible] noncomputable def ec59007_541_1_569 :
    Nat :=
  ec59007_541_1_19 ec59007_541_1_567

@[reducible] noncomputable def ec59007_541_1_571 :
    Nat :=
  Nat.add ec59007_541_1_380 ec59007_541_1_490

@[reducible] noncomputable def ec59007_541_1_572 :
    Nat :=
  Nat.add ec59007_541_1_459 ec59007_541_1_436

@[reducible] noncomputable def ec59007_541_1_573 :
    Nat :=
  Nat.add ec59007_541_1_433 ec59007_541_1_468

@[reducible] noncomputable def ec59007_541_1_574 :
    Nat :=
  ec59007_541_1_3 ec59007_541_1_572

@[reducible] noncomputable def ec59007_541_1_575 :
    Nat :=
  ec59007_541_1_19 ec59007_541_1_571

@[reducible] noncomputable def ec59007_541_1_576 :
    Nat :=
  ec59007_541_1_3 ec59007_541_1_573

@[reducible] noncomputable def ec59007_541_1_578 :
    Nat :=
  Nat.add ec59007_541_1_368 ec59007_541_1_518

@[reducible] noncomputable def ec59007_541_1_581 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec59007_541_1_578

@[reducible] noncomputable def ec59007_541_1_582 :
    Nat :=
  Nat.add ec59007_541_1_376 ec59007_541_1_533

@[reducible] noncomputable def ec59007_541_1_583 :
    Nat :=
  Nat.add ec59007_541_1_347 ec59007_541_1_551

@[reducible] noncomputable def ec59007_541_1_584 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 974)) ec59007_541_1_582

@[reducible] noncomputable def ec59007_541_1_585 :
    Nat :=
  Nat.add ec59007_541_1_338 ec59007_541_1_564

@[reducible] noncomputable def ec59007_541_1_586 :
    Nat :=
  Nat.add ec59007_541_1_360 ec59007_541_1_563

@[reducible] noncomputable def ec59007_541_1_587 :
    Nat :=
  ec59007_541_1_19 ec59007_541_1_585

@[reducible] noncomputable def ec59007_541_1_590 :
    Nat :=
  Nat.add ec59007_541_1_396 ec59007_541_1_566

@[reducible] noncomputable def ec59007_541_1_591 :
    Nat :=
  ec59007_541_1_3 ec59007_541_1_590

@[reducible] noncomputable def ec59007_541_1_597 :
    Nat :=
  Nat.add ec59007_541_1_534 ec59007_541_1_513

@[reducible] noncomputable def ec59007_541_1_599 :
    Nat :=
  Nat.add ec59007_541_1_530 ec59007_541_1_540

@[reducible] noncomputable def ec59007_541_1_600 :
    Nat :=
  Nat.add ec59007_541_1_529 ec59007_541_1_552

@[reducible] noncomputable def ec59007_541_1_601 :
    Nat :=
  Nat.add ec59007_541_1_562 ec59007_541_1_528

@[reducible] noncomputable def ec59007_541_1_602 :
    Nat :=
  Nat.add ec59007_541_1_555 ec59007_541_1_554

@[reducible] noncomputable def ec59007_541_1_603 :
    Nat :=
  Nat.add ec59007_541_1_574 ec59007_541_1_517

@[reducible] noncomputable def ec59007_541_1_605 :
    Nat :=
  Nat.add ec59007_541_1_526 ec59007_541_1_575

@[reducible] noncomputable def ec59007_541_1_606 :
    Nat :=
  Nat.add ec59007_541_1_491 ec59007_541_1_583

@[reducible] noncomputable def ec59007_541_1_607 :
    Nat :=
  Nat.add ec59007_541_1_559 ec59007_541_1_561

@[reducible] noncomputable def ec59007_541_1_608 :
    Nat :=
  Nat.add ec59007_541_1_569 ec59007_541_1_553

@[reducible] noncomputable def ec59007_541_1_611 :
    Nat :=
  Nat.add ec59007_541_1_502 ec59007_541_1_586

@[reducible] noncomputable def ec59007_541_1_615 :
    Nat :=
  Nat.add ec59007_541_1_591 ec59007_541_1_531

@[reducible] noncomputable def ec59007_541_1_618 :
    Nat :=
  Nat.add ec59007_541_1_576 ec59007_541_1_584

@[reducible] noncomputable def ec59007_541_1_621 :
    Nat :=
  Nat.add ec59007_541_1_581 ec59007_541_1_587

@[reducible] noncomputable def ec59007_541_1_630 :
    Nat :=
  Nat.add ec59007_541_1_607 ec59007_541_1_597

@[reducible] noncomputable def ec59007_541_1_631 :
    Nat :=
  Nat.add ec59007_541_1_600 ec59007_541_1_608

@[reducible] noncomputable def ec59007_541_1_632 :
    Nat :=
  Nat.add ec59007_541_1_603 ec59007_541_1_602

@[reducible] noncomputable def ec59007_541_1_637 :
    Nat :=
  Nat.add ec59007_541_1_599 ec59007_541_1_618

@[reducible] noncomputable def ec59007_541_1_638 :
    Nat :=
  Nat.add ec59007_541_1_615 ec59007_541_1_601

@[reducible] noncomputable def ec59007_541_1_641 :
    Nat :=
  Nat.add ec59007_541_1_621 ec59007_541_1_605

@[reducible] noncomputable def ec59007_541_1_660 :
    Nat :=
  Nat.add ec59007_541_1_606 ec59007_541_1_630

@[reducible] noncomputable def ec59007_541_1_662 :
    Nat :=
  Nat.add ec59007_541_1_611 ec59007_541_1_632

@[reducible] noncomputable def ec59007_541_1_681 :
    Nat :=
  Nat.add ec59007_541_1_631 ec59007_541_1_641

@[reducible] noncomputable def ec59007_541_1_682 :
    Nat :=
  Nat.add ec59007_541_1_637 ec59007_541_1_638

@[reducible] noncomputable def ec59007_799_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec59007_799_1_41

@[reducible] noncomputable def ec59007_799_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_66

@[reducible] noncomputable def ec59007_799_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_51

@[reducible] noncomputable def ec59007_799_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_799_1_40

@[reducible] noncomputable def ec59007_799_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_799_1_38

@[reducible] noncomputable def ec59007_799_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_799_1_40

@[reducible] noncomputable def ec59007_799_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_63

@[reducible] noncomputable def ec59007_799_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec59007_799_1_34

@[reducible] noncomputable def ec59007_799_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_70

@[reducible] noncomputable def ec59007_799_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_63

@[reducible] noncomputable def ec59007_799_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_70

@[reducible] noncomputable def ec59007_799_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_51

@[reducible] noncomputable def ec59007_799_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_66

@[reducible] noncomputable def ec59007_799_1_90 :
    Nat :=
  ec59007_799_1_76 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_97 :
    Nat :=
  ec59007_799_1_85 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_99 :
    Nat :=
  ec59007_799_1_86 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_101 :
    Nat :=
  ec59007_799_1_80 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_105 :
    Nat :=
  ec59007_799_1_75 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_111 :
    Nat :=
  ec59007_799_1_83 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_114 :
    Nat :=
  ec59007_799_1_88 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_115 :
    Nat :=
  ec59007_799_1_87 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_116

@[reducible] noncomputable def ec59007_799_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_100

@[reducible] noncomputable def ec59007_799_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_93

@[reducible] noncomputable def ec59007_799_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_93

@[reducible] noncomputable def ec59007_799_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_107

@[reducible] noncomputable def ec59007_799_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_107

@[reducible] noncomputable def ec59007_799_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_98

@[reducible] noncomputable def ec59007_799_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_95

@[reducible] noncomputable def ec59007_799_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_98

@[reducible] noncomputable def ec59007_799_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_95

@[reducible] noncomputable def ec59007_799_1_139 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_96

@[reducible] noncomputable def ec59007_799_1_140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_100

@[reducible] noncomputable def ec59007_799_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_113

@[reducible] noncomputable def ec59007_799_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_113

@[reducible] noncomputable def ec59007_799_1_145 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_116

@[reducible] noncomputable def ec59007_799_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_96

@[reducible] noncomputable def ec59007_799_1_152 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec59007_799_1_114

@[reducible] noncomputable def ec59007_799_1_154 :
    Nat :=
  ec59007_799_1_133 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_155 :
    Nat :=
  Nat.mul (nat_lit 28983296) ec59007_799_1_99

@[reducible] noncomputable def ec59007_799_1_156 :
    Nat :=
  ec59007_799_1_127 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_157 :
    Nat :=
  ec59007_799_1_83 ec59007_799_1_29

@[reducible] noncomputable def ec59007_799_1_160 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_799_1_105

@[reducible] noncomputable def ec59007_799_1_163 :
    Nat :=
  ec59007_799_1_131 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_165 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_799_1_115

@[reducible] noncomputable def ec59007_799_1_166 :
    Nat :=
  ec59007_799_1_85 ec59007_799_1_28

@[reducible] noncomputable def ec59007_799_1_171 :
    Nat :=
  ec59007_799_1_75 ec59007_799_1_3

@[reducible] noncomputable def ec59007_799_1_172 :
    Nat :=
  ec59007_799_1_120 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_173 :
    Nat :=
  ec59007_799_1_139 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_174 :
    Nat :=
  ec59007_799_1_118 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_175 :
    Nat :=
  ec59007_799_1_76 ec59007_799_1_2

@[reducible] noncomputable def ec59007_799_1_176 :
    Nat :=
  ec59007_799_1_134 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_177 :
    Nat :=
  ec59007_799_1_145 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_178 :
    Nat :=
  ec59007_799_1_140 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_179 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_799_1_101

@[reducible] noncomputable def ec59007_799_1_180 :
    Nat :=
  ec59007_799_1_129 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_181 :
    Nat :=
  ec59007_799_1_137 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_182 :
    Nat :=
  ec59007_799_1_126 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_183 :
    Nat :=
  ec59007_799_1_141 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_184 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_799_1_111

@[reducible] noncomputable def ec59007_799_1_185 :
    Nat :=
  ec59007_799_1_149 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_187 :
    Nat :=
  ec59007_799_1_143 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_188 :
    Nat :=
  ec59007_799_1_80 ec59007_799_1_28

@[reducible] noncomputable def ec59007_799_1_191 :
    Nat :=
  ec59007_799_1_124 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_192 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_799_1_90

@[reducible] noncomputable def ec59007_799_1_193 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_168

@[reducible] noncomputable def ec59007_799_1_195 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_168

@[reducible] noncomputable def ec59007_799_1_196 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_150

@[reducible] noncomputable def ec59007_799_1_197 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_167

@[reducible] noncomputable def ec59007_799_1_198 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_167

@[reducible] noncomputable def ec59007_799_1_199 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_150

@[reducible] noncomputable def ec59007_799_1_201 :
    Nat :=
  ec59007_799_1_139 ec59007_799_1_10

@[reducible] noncomputable def ec59007_799_1_202 :
    Nat :=
  ec59007_799_1_120 ec59007_799_1_13

@[reducible] noncomputable def ec59007_799_1_203 :
    Nat :=
  ec59007_799_1_118 ec59007_799_1_14

@[reducible] noncomputable def ec59007_799_1_206 :
    Nat :=
  ec59007_799_1_141 ec59007_799_1_8

@[reducible] noncomputable def ec59007_799_1_207 :
    Nat :=
  Nat.mul (nat_lit 452864) ec59007_799_1_182

@[reducible] noncomputable def ec59007_799_1_209 :
    Nat :=
  ec59007_799_1_145 ec59007_799_1_14

@[reducible] noncomputable def ec59007_799_1_210 :
    Nat :=
  ec59007_799_1_133 ec59007_799_1_20

@[reducible] noncomputable def ec59007_799_1_211 :
    Nat :=
  ec59007_799_1_140 ec59007_799_1_13

@[reducible] noncomputable def ec59007_799_1_212 :
    Nat :=
  ec59007_799_1_127 ec59007_799_1_17

@[reducible] noncomputable def ec59007_799_1_214 :
    Nat :=
  ec59007_799_1_198 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_215 :
    Nat :=
  ec59007_799_1_196 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_217 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_799_1_172

@[reducible] noncomputable def ec59007_799_1_219 :
    Nat :=
  Nat.mul (nat_lit 20493) ec59007_799_1_163

@[reducible] noncomputable def ec59007_799_1_220 :
    Nat :=
  ec59007_799_1_149 ec59007_799_1_10

@[reducible] noncomputable def ec59007_799_1_223 :
    Nat :=
  ec59007_799_1_199 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_224 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_799_1_181

@[reducible] noncomputable def ec59007_799_1_225 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_799_1_177

@[reducible] noncomputable def ec59007_799_1_226 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_799_1_166

@[reducible] noncomputable def ec59007_799_1_228 :
    Nat :=
  ec59007_799_1_197 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_231 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_799_1_178

@[reducible] noncomputable def ec59007_799_1_232 :
    Nat :=
  ec59007_799_1_134 ec59007_799_1_22

@[reducible] noncomputable def ec59007_799_1_233 :
    Nat :=
  ec59007_799_1_137 ec59007_799_1_20

@[reducible] noncomputable def ec59007_799_1_234 :
    Nat :=
  ec59007_799_1_143 ec59007_799_1_8

@[reducible] noncomputable def ec59007_799_1_236 :
    Nat :=
  ec59007_799_1_129 ec59007_799_1_17

@[reducible] noncomputable def ec59007_799_1_237 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_799_1_154

@[reducible] noncomputable def ec59007_799_1_238 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_799_1_156

@[reducible] noncomputable def ec59007_799_1_239 :
    Nat :=
  ec59007_799_1_124 ec59007_799_1_26

@[reducible] noncomputable def ec59007_799_1_243 :
    Nat :=
  ec59007_799_1_131 ec59007_799_1_22

@[reducible] noncomputable def ec59007_799_1_244 :
    Nat :=
  ec59007_799_1_193 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_245 :
    Nat → Nat :=
  Nat.add ec59007_799_1_217

@[reducible] noncomputable def ec59007_799_1_249 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 28983294)) ec59007_799_1_184

@[reducible] noncomputable def ec59007_799_1_250 :
    Nat :=
  ec59007_799_1_27 ec59007_799_1_192

@[reducible] noncomputable def ec59007_799_1_252 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec59007_799_1_160

@[reducible] noncomputable def ec59007_799_1_253 :
    Nat → Nat :=
  Nat.add ec59007_799_1_202

@[reducible] noncomputable def ec59007_799_1_255 :
    Nat :=
  ec59007_799_1_196 ec59007_799_1_0

@[reducible] noncomputable def ec59007_799_1_256 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_799_1_236

@[reducible] noncomputable def ec59007_799_1_257 :
    Nat :=
  ec59007_799_1_129 ec59007_799_1_56

@[reducible] noncomputable def ec59007_799_1_258 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_799_1_220

@[reducible] noncomputable def ec59007_799_1_259 :
    Nat :=
  ec59007_799_1_131 ec59007_799_1_52

@[reducible] noncomputable def ec59007_799_1_260 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_799_1_214

@[reducible] noncomputable def ec59007_799_1_261 :
    Nat :=
  Nat.mul (nat_lit 594) ec59007_799_1_212

@[reducible] noncomputable def ec59007_799_1_262 :
    Nat :=
  ec59007_799_1_139 ec59007_799_1_67

@[reducible] noncomputable def ec59007_799_1_263 :
    Nat :=
  ec59007_799_1_195 ec59007_799_1_25

@[reducible] noncomputable def ec59007_799_1_264 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_799_1_223

@[reducible] noncomputable def ec59007_799_1_265 :
    Nat :=
  ec59007_799_1_137 ec59007_799_1_57

@[reducible] noncomputable def ec59007_799_1_266 :
    Nat :=
  Nat.mul (nat_lit 20493) ec59007_799_1_214

@[reducible] noncomputable def ec59007_799_1_267 :
    Nat :=
  ec59007_799_1_198 ec59007_799_1_9

@[reducible] noncomputable def ec59007_799_1_268 :
    Nat :=
  ec59007_799_1_124 ec59007_799_1_69

@[reducible] noncomputable def ec59007_799_1_269 :
    Nat :=
  ec59007_799_1_199 ec59007_799_1_0

@[reducible] noncomputable def ec59007_799_1_270 :
    Nat :=
  ec59007_799_1_143 ec59007_799_1_62

@[reducible] noncomputable def ec59007_799_1_271 :
    Nat :=
  ec59007_799_1_120 ec59007_799_1_48

@[reducible] noncomputable def ec59007_799_1_272 :
    Nat :=
  ec59007_799_1_126 ec59007_799_1_69

@[reducible] noncomputable def ec59007_799_1_273 :
    Nat :=
  ec59007_799_1_140 ec59007_799_1_48

@[reducible] noncomputable def ec59007_799_1_275 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_799_1_203

@[reducible] noncomputable def ec59007_799_1_276 :
    Nat :=
  ec59007_799_1_134 ec59007_799_1_52

@[reducible] noncomputable def ec59007_799_1_277 :
    Nat :=
  ec59007_799_1_118 ec59007_799_1_55

@[reducible] noncomputable def ec59007_799_1_278 :
    Nat :=
  ec59007_799_1_197 ec59007_799_1_9

@[reducible] noncomputable def ec59007_799_1_279 :
    Nat :=
  ec59007_799_1_127 ec59007_799_1_56

@[reducible] noncomputable def ec59007_799_1_280 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_799_1_244

@[reducible] noncomputable def ec59007_799_1_281 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_799_1_233

@[reducible] noncomputable def ec59007_799_1_282 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_799_1_210

@[reducible] noncomputable def ec59007_799_1_283 :
    Nat :=
  ec59007_799_1_149 ec59007_799_1_67

@[reducible] noncomputable def ec59007_799_1_284 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_799_1_211

@[reducible] noncomputable def ec59007_799_1_285 :
    Nat :=
  ec59007_799_1_145 ec59007_799_1_55

@[reducible] noncomputable def ec59007_799_1_286 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_799_1_202

@[reducible] noncomputable def ec59007_799_1_287 :
    Nat :=
  ec59007_799_1_193 ec59007_799_1_25

@[reducible] noncomputable def ec59007_799_1_290 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_799_1_259

@[reducible] noncomputable def ec59007_799_1_291 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_799_1_267

@[reducible] noncomputable def ec59007_799_1_292 :
    Nat :=
  Nat.mul (nat_lit 12800) ec59007_799_1_276

@[reducible] noncomputable def ec59007_799_1_294 :
    Nat :=
  ec59007_799_1_196 ec59007_799_1_45

@[reducible] noncomputable def ec59007_799_1_295 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_799_1_257

@[reducible] noncomputable def ec59007_799_1_296 :
    Nat :=
  ec59007_799_1_199 ec59007_799_1_45

@[reducible] noncomputable def ec59007_799_1_297 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_799_1_287

@[reducible] noncomputable def ec59007_799_1_298 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_799_1_255

@[reducible] noncomputable def ec59007_799_1_299 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_799_1_271

@[reducible] noncomputable def ec59007_799_1_300 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_799_1_273

@[reducible] noncomputable def ec59007_799_1_301 :
    Nat :=
  ec59007_799_1_198 ec59007_799_1_43

@[reducible] noncomputable def ec59007_799_1_302 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_799_1_278

@[reducible] noncomputable def ec59007_799_1_303 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_799_1_272

@[reducible] noncomputable def ec59007_799_1_304 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_799_1_262

@[reducible] noncomputable def ec59007_799_1_305 :
    Nat :=
  ec59007_799_1_195 ec59007_799_1_49

@[reducible] noncomputable def ec59007_799_1_306 :
    Nat :=
  ec59007_799_1_197 ec59007_799_1_43

@[reducible] noncomputable def ec59007_799_1_307 :
    Nat :=
  Nat.mul (nat_lit 7) ec59007_799_1_287

@[reducible] noncomputable def ec59007_799_1_308 :
    Nat :=
  ec59007_799_1_193 ec59007_799_1_49

@[reducible] noncomputable def ec59007_799_1_309 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_799_1_283

@[reducible] noncomputable def ec59007_799_1_310 :
    Nat :=
  Nat.mul (nat_lit 439875) ec59007_799_1_263

@[reducible] noncomputable def ec59007_799_1_316 :
    Nat :=
  ec59007_799_1_197 ec59007_799_1_104

@[reducible] noncomputable def ec59007_799_1_317 :
    Nat :=
  ec59007_799_1_198 ec59007_799_1_104

@[reducible] noncomputable def ec59007_799_1_318 :
    Nat :=
  ec59007_799_1_199 ec59007_799_1_92

@[reducible] noncomputable def ec59007_799_1_319 :
    Nat :=
  ec59007_799_1_196 ec59007_799_1_92

@[reducible] noncomputable def ec59007_799_1_320 :
    Nat :=
  ec59007_799_1_193 ec59007_799_1_103

@[reducible] noncomputable def ec59007_799_1_321 :
    Nat :=
  Nat.add ec59007_799_1_305 (nat_lit 0)

@[reducible] noncomputable def ec59007_799_1_322 :
    Nat :=
  ec59007_799_1_195 ec59007_799_1_103

@[reducible] noncomputable def ec59007_799_1_323 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4370077)) ec59007_799_1_297

@[reducible] noncomputable def ec59007_799_1_328 :
    Nat :=
  Nat.add ec59007_799_1_152 ec59007_799_1_171

@[reducible] noncomputable def ec59007_799_1_329 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_799_1_322

@[reducible] noncomputable def ec59007_799_1_330 :
    Nat :=
  Nat.add ec59007_799_1_155 ec59007_799_1_157

@[reducible] noncomputable def ec59007_799_1_332 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_799_1_319

@[reducible] noncomputable def ec59007_799_1_333 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_799_1_320

@[reducible] noncomputable def ec59007_799_1_334 :
    Nat :=
  Nat.mul (nat_lit 1280) ec59007_799_1_316

@[reducible] noncomputable def ec59007_799_1_336 :
    Nat :=
  Nat.add ec59007_799_1_165 ec59007_799_1_175

@[reducible] noncomputable def ec59007_799_1_340 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec59007_799_1_321

@[reducible] noncomputable def ec59007_799_1_345 :
    Nat :=
  Nat.add ec59007_799_1_187 ec59007_799_1_206

@[reducible] noncomputable def ec59007_799_1_348 :
    Nat :=
  Nat.add ec59007_799_1_183 ec59007_799_1_206

@[reducible] noncomputable def ec59007_799_1_353 :
    Nat :=
  ec59007_799_1_18 ec59007_799_1_332

@[reducible] noncomputable def ec59007_799_1_359 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_799_1_347

@[reducible] noncomputable def ec59007_799_1_367 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_799_1_347

@[reducible] noncomputable def ec59007_799_1_369 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec59007_799_1_347

@[reducible] noncomputable def ec59007_799_1_370 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_799_1_347

@[reducible] noncomputable def ec59007_799_1_375 :
    Nat :=
  Nat.add ec59007_799_1_225 ec59007_799_1_275

@[reducible] noncomputable def ec59007_799_1_376 :
    Nat :=
  ec59007_799_1_245 ec59007_799_1_284

@[reducible] noncomputable def ec59007_799_1_377 :
    Nat :=
  ec59007_799_1_253 ec59007_799_1_273

@[reducible] noncomputable def ec59007_799_1_378 :
    Nat :=
  Nat.add ec59007_799_1_207 ec59007_799_1_268

@[reducible] noncomputable def ec59007_799_1_379 :
    Nat :=
  Nat.add ec59007_799_1_265 ec59007_799_1_224

@[reducible] noncomputable def ec59007_799_1_380 :
    Nat :=
  Nat.add ec59007_799_1_309 ec59007_799_1_173

@[reducible] noncomputable def ec59007_799_1_382 :
    Nat :=
  Nat.add ec59007_799_1_238 ec59007_799_1_256

@[reducible] noncomputable def ec59007_799_1_383 :
    Nat :=
  Nat.add ec59007_799_1_273 ec59007_799_1_211

@[reducible] noncomputable def ec59007_799_1_384 :
    Nat :=
  Nat.add ec59007_799_1_237 ec59007_799_1_281

@[reducible] noncomputable def ec59007_799_1_385 :
    Nat :=
  Nat.add ec59007_799_1_271 ec59007_799_1_211

@[reducible] noncomputable def ec59007_799_1_386 :
    Nat :=
  Nat.add ec59007_799_1_209 ec59007_799_1_277

@[reducible] noncomputable def ec59007_799_1_389 :
    Nat :=
  ec59007_799_1_253 ec59007_799_1_271

@[reducible] noncomputable def ec59007_799_1_393 :
    Nat :=
  Nat.add ec59007_799_1_219 ec59007_799_1_292

@[reducible] noncomputable def ec59007_799_1_394 :
    Nat :=
  Nat.add ec59007_799_1_290 ec59007_799_1_232

@[reducible] noncomputable def ec59007_799_1_395 :
    Nat :=
  Nat.add ec59007_799_1_303 ec59007_799_1_239

@[reducible] noncomputable def ec59007_799_1_397 :
    Nat :=
  Nat.add ec59007_799_1_299 ec59007_799_1_217

@[reducible] noncomputable def ec59007_799_1_398 :
    Nat :=
  ec59007_799_1_245 ec59007_799_1_300

@[reducible] noncomputable def ec59007_799_1_399 :
    Nat → Nat :=
  Nat.add ec59007_799_1_398

@[reducible] noncomputable def ec59007_799_1_400 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec59007_799_1_382

@[reducible] noncomputable def ec59007_799_1_402 :
    Nat :=
  ec59007_799_1_18 ec59007_799_1_377

@[reducible] noncomputable def ec59007_799_1_404 :
    Nat :=
  ec59007_799_1_18 ec59007_799_1_383

@[reducible] noncomputable def ec59007_799_1_405 :
    Nat :=
  ec59007_799_1_18 ec59007_799_1_389

@[reducible] noncomputable def ec59007_799_1_406 :
    Nat :=
  ec59007_799_1_6 ec59007_799_1_386

@[reducible] noncomputable def ec59007_799_1_407 :
    Nat :=
  ec59007_799_1_27 ec59007_799_1_378

@[reducible] noncomputable def ec59007_799_1_408 :
    Nat :=
  ec59007_799_1_18 ec59007_799_1_380

@[reducible] noncomputable def ec59007_799_1_410 :
    Nat :=
  ec59007_799_1_4 ec59007_799_1_384

@[reducible] noncomputable def ec59007_799_1_411 :
    Nat :=
  ec59007_799_1_18 ec59007_799_1_385

@[reducible] noncomputable def ec59007_799_1_412 :
    Nat → Nat :=
  Nat.add ec59007_799_1_397

@[reducible] noncomputable def ec59007_799_1_413 :
    Nat :=
  Nat.add ec59007_799_1_260 ec59007_799_1_302

@[reducible] noncomputable def ec59007_799_1_415 :
    Nat :=
  Nat.add ec59007_799_1_261 ec59007_799_1_295

@[reducible] noncomputable def ec59007_799_1_416 :
    Nat :=
  Nat.add ec59007_799_1_264 ec59007_799_1_298

@[reducible] noncomputable def ec59007_799_1_417 :
    Nat :=
  Nat.add ec59007_799_1_258 ec59007_799_1_304

@[reducible] noncomputable def ec59007_799_1_419 :
    Nat :=
  Nat.add ec59007_799_1_310 ec59007_799_1_280

@[reducible] noncomputable def ec59007_799_1_424 :
    Nat :=
  ec59007_799_1_15 ec59007_799_1_393

@[reducible] noncomputable def ec59007_799_1_425 :
    Nat :=
  ec59007_799_1_11 ec59007_799_1_394

@[reducible] noncomputable def ec59007_799_1_429 :
    Nat :=
  Nat.add ec59007_799_1_269 ec59007_799_1_318

@[reducible] noncomputable def ec59007_799_1_431 :
    Nat :=
  ec59007_799_1_6 ec59007_799_1_415

@[reducible] noncomputable def ec59007_799_1_432 :
    Nat :=
  ec59007_799_1_11 ec59007_799_1_413

@[reducible] noncomputable def ec59007_799_1_433 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec59007_799_1_417

@[reducible] noncomputable def ec59007_799_1_434 :
    Nat :=
  ec59007_799_1_15 ec59007_799_1_419

@[reducible] noncomputable def ec59007_799_1_435 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_799_1_144 ec59007_799_1_369

@[reducible] noncomputable def ec59007_799_1_436 :
    Nat :=
  Nat.add ec59007_799_1_266 ec59007_799_1_334

@[reducible] noncomputable def ec59007_799_1_437 :
    Nat :=
  Nat.add ec59007_799_1_291 ec59007_799_1_317

@[reducible] noncomputable def ec59007_799_1_443 :
    Nat :=
  Nat.add ec59007_799_1_329 ec59007_799_1_307

@[reducible] noncomputable def ec59007_799_1_445 :
    Nat :=
  Nat.add ec59007_799_1_270 ec59007_799_1_348

@[reducible] noncomputable def ec59007_799_1_448 :
    Nat :=
  ec59007_799_1_6 ec59007_799_1_436

@[reducible] noncomputable def ec59007_799_1_459 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec59007_799_1_443

@[reducible] noncomputable def ec59007_799_1_463 :
    Nat :=
  Nat.add ec59007_799_1_282 ec59007_799_1_379

@[reducible] noncomputable def ec59007_799_1_467 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_799_1_460

@[reducible] noncomputable def ec59007_799_1_478 :
    Nat :=
  ec59007_799_1_18 ec59007_799_1_463

@[reducible] noncomputable def ec59007_799_1_507 :
    Nat :=
  Nat.add ec59007_799_1_429 ec59007_799_1_294

@[reducible] noncomputable def ec59007_799_1_514 :
    Nat :=
  Nat.add ec59007_799_1_437 ec59007_799_1_306

@[reducible] noncomputable def ec59007_799_1_515 :
    Nat :=
  ec59007_799_1_18 ec59007_799_1_507

@[reducible] noncomputable def ec59007_799_1_517 :
    Nat :=
  Nat.add ec59007_799_1_434 ec59007_799_1_323

@[reducible] noncomputable def ec59007_799_1_520 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec59007_799_1_514

@[reducible] noncomputable def ec59007_799_1_539 :
    Nat :=
  ec59007_799_1_399 ec59007_799_1_411

@[reducible] noncomputable def ec59007_799_1_553 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547

@[reducible] noncomputable def ec59007_799_1_556 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547

@[reducible] noncomputable def ec59007_799_1_559 :
    Nat :=
  ec59007_799_1_556 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_560 :
    Nat :=
  ec59007_799_1_553 (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_564 :
    Nat :=
  Nat.add ec59007_799_1_340 ec59007_799_1_459

@[reducible] noncomputable def ec59007_799_1_566 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_23

@[reducible] noncomputable def ec59007_799_1_567 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_799_1_559

@[reducible] noncomputable def ec59007_799_1_569 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_799_1_560

@[reducible] noncomputable def ec59007_799_1_570 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_799_1_559

@[reducible] noncomputable def ec59007_799_1_572 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_23

@[reducible] noncomputable def ec59007_799_1_576 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_799_1_559

@[reducible] noncomputable def ec59007_799_1_583 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_54

@[reducible] noncomputable def ec59007_799_1_584 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_54

@[reducible] noncomputable def ec59007_799_1_591 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 950737950171172032675700866852978687)) ec59007_799_1_567

@[reducible] noncomputable def ec59007_799_1_596 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_91

@[reducible] noncomputable def ec59007_799_1_598 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_91

@[reducible] noncomputable def ec59007_799_1_601 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_799_1_598

@[reducible] noncomputable def ec59007_799_1_602 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_190

@[reducible] noncomputable def ec59007_799_1_603 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_190

@[reducible] noncomputable def ec59007_799_1_604 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_799_1_596

@[reducible] noncomputable def ec59007_799_1_606 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_240

@[reducible] noncomputable def ec59007_799_1_607 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_240

@[reducible] noncomputable def ec59007_799_1_610 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_274

@[reducible] noncomputable def ec59007_799_1_611 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_274

@[reducible] noncomputable def ec59007_799_1_617 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_293

@[reducible] noncomputable def ec59007_799_1_618 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_293

@[reducible] noncomputable def ec59007_799_1_620 :
    Nat :=
  Nat.add ec59007_799_1_353 ec59007_799_1_515

@[reducible] noncomputable def ec59007_799_1_628 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_315

@[reducible] noncomputable def ec59007_799_1_629 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_315

@[reducible] noncomputable def ec59007_799_1_641 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_799_1_629

@[reducible] noncomputable def ec59007_799_1_642 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_327

@[reducible] noncomputable def ec59007_799_1_643 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_327

@[reducible] noncomputable def ec59007_799_1_647 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_350

@[reducible] noncomputable def ec59007_799_1_648 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_350

@[reducible] noncomputable def ec59007_799_1_649 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_362

@[reducible] noncomputable def ec59007_799_1_650 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_362

@[reducible] noncomputable def ec59007_799_1_652 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_388

@[reducible] noncomputable def ec59007_799_1_653 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_388

@[reducible] noncomputable def ec59007_799_1_654 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_396

@[reducible] noncomputable def ec59007_799_1_655 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_396

@[reducible] noncomputable def ec59007_799_1_657 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_423

@[reducible] noncomputable def ec59007_799_1_658 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_423

@[reducible] noncomputable def ec59007_799_1_659 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_427

@[reducible] noncomputable def ec59007_799_1_660 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_427

@[reducible] noncomputable def ec59007_799_1_661 :
    Nat :=
  Nat.add ec59007_799_1_448 ec59007_799_1_520

@[reducible] noncomputable def ec59007_799_1_662 :
    Nat :=
  Nat.mul (nat_lit 995) ec59007_799_1_659

@[reducible] noncomputable def ec59007_799_1_663 :
    Nat :=
  Nat.mul (nat_lit 1000) ec59007_799_1_660

@[reducible] noncomputable def ec59007_799_1_664 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_438

@[reducible] noncomputable def ec59007_799_1_665 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_438

@[reducible] noncomputable def ec59007_799_1_667 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_444

@[reducible] noncomputable def ec59007_799_1_668 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_444

@[reducible] noncomputable def ec59007_799_1_669 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_457

@[reducible] noncomputable def ec59007_799_1_670 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_457

@[reducible] noncomputable def ec59007_799_1_678 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_464

@[reducible] noncomputable def ec59007_799_1_682 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_464

@[reducible] noncomputable def ec59007_799_1_686 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_475

@[reducible] noncomputable def ec59007_799_1_687 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_475

@[reducible] noncomputable def ec59007_799_1_691 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_479

@[reducible] noncomputable def ec59007_799_1_692 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_479

@[reducible] noncomputable def ec59007_799_1_700 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_496

@[reducible] noncomputable def ec59007_799_1_701 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_496

@[reducible] noncomputable def ec59007_799_1_705 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_508

@[reducible] noncomputable def ec59007_799_1_706 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_799_1_700

@[reducible] noncomputable def ec59007_799_1_707 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_508

@[reducible] noncomputable def ec59007_799_1_709 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_799_1_707

@[reducible] noncomputable def ec59007_799_1_710 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_512

@[reducible] noncomputable def ec59007_799_1_711 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_512

@[reducible] noncomputable def ec59007_799_1_712 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_516

@[reducible] noncomputable def ec59007_799_1_713 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_799_1_711

@[reducible] noncomputable def ec59007_799_1_714 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_516

@[reducible] noncomputable def ec59007_799_1_721 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_524

@[reducible] noncomputable def ec59007_799_1_723 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_799_1_712

@[reducible] noncomputable def ec59007_799_1_726 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_524

@[reducible] noncomputable def ec59007_799_1_728 :
    Nat :=
  ec59007_799_1_553 ec59007_799_1_534

@[reducible] noncomputable def ec59007_799_1_729 :
    Nat :=
  ec59007_799_1_556 ec59007_799_1_534

@[reducible] noncomputable def ec59007_799_1_741 :
    Nat :=
  Nat.add ec59007_799_1_572 ec59007_799_1_583

@[reducible] noncomputable def ec59007_799_1_742 :
    Nat :=
  Nat.add ec59007_799_1_601 ec59007_799_1_570

@[reducible] noncomputable def ec59007_799_1_743 :
    Nat :=
  Nat.add ec59007_799_1_584 ec59007_799_1_602

@[reducible] noncomputable def ec59007_799_1_745 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1376255)) ec59007_799_1_742

@[reducible] noncomputable def ec59007_799_1_747 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_743

@[reducible] noncomputable def ec59007_799_1_748 :
    Nat :=
  Nat.add ec59007_799_1_618 ec59007_799_1_603

@[reducible] noncomputable def ec59007_799_1_749 :
    Nat :=
  Nat.add ec59007_799_1_628 ec59007_799_1_596

@[reducible] noncomputable def ec59007_799_1_750 :
    Nat :=
  Nat.add ec59007_799_1_607 ec59007_799_1_610

@[reducible] noncomputable def ec59007_799_1_756 :
    Nat :=
  Nat.add ec59007_799_1_569 ec59007_799_1_650

@[reducible] noncomputable def ec59007_799_1_757 :
    Nat :=
  Nat.add ec59007_799_1_650 ec59007_799_1_576

@[reducible] noncomputable def ec59007_799_1_758 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 117964799)) ec59007_799_1_749

@[reducible] noncomputable def ec59007_799_1_759 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_748

@[reducible] noncomputable def ec59007_799_1_760 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 51539607551999998)) ec59007_799_1_756

@[reducible] noncomputable def ec59007_799_1_761 :
    Nat :=
  Nat.add ec59007_799_1_654 ec59007_799_1_576

@[reducible] noncomputable def ec59007_799_1_762 :
    Nat :=
  Nat.add ec59007_799_1_611 ec59007_799_1_641

@[reducible] noncomputable def ec59007_799_1_763 :
    Nat :=
  Nat.add ec59007_799_1_642 ec59007_799_1_617

@[reducible] noncomputable def ec59007_799_1_764 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_762

@[reducible] noncomputable def ec59007_799_1_767 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_763

@[reducible] noncomputable def ec59007_799_1_768 :
    Nat :=
  Nat.add ec59007_799_1_606 ec59007_799_1_659

@[reducible] noncomputable def ec59007_799_1_771 :
    Nat :=
  Nat.add ec59007_799_1_649 ec59007_799_1_647

@[reducible] noncomputable def ec59007_799_1_772 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_768

@[reducible] noncomputable def ec59007_799_1_773 :
    Nat :=
  ec59007_799_1_12 ec59007_799_1_771

@[reducible] noncomputable def ec59007_799_1_776 :
    Nat :=
  Nat.add ec59007_799_1_655 ec59007_799_1_653

@[reducible] noncomputable def ec59007_799_1_778 :
    Nat :=
  ec59007_799_1_19 ec59007_799_1_776

@[reducible] noncomputable def ec59007_799_1_780 :
    Nat :=
  Nat.add ec59007_799_1_652 ec59007_799_1_659

@[reducible] noncomputable def ec59007_799_1_781 :
    Nat :=
  ec59007_799_1_19 ec59007_799_1_780

@[reducible] noncomputable def ec59007_799_1_783 :
    Nat :=
  Nat.add ec59007_799_1_663 ec59007_799_1_657

@[reducible] noncomputable def ec59007_799_1_784 :
    Nat :=
  Nat.add ec59007_799_1_658 ec59007_799_1_664

@[reducible] noncomputable def ec59007_799_1_785 :
    Nat :=
  Nat.add ec59007_799_1_729 ec59007_799_1_604

@[reducible] noncomputable def ec59007_799_1_786 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_783

@[reducible] noncomputable def ec59007_799_1_787 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_784

@[reducible] noncomputable def ec59007_799_1_788 :
    Nat :=
  Nat.add ec59007_799_1_643 ec59007_799_1_705

@[reducible] noncomputable def ec59007_799_1_789 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_788

@[reducible] noncomputable def ec59007_799_1_791 :
    Nat :=
  Nat.add ec59007_799_1_669 ec59007_799_1_665

@[reducible] noncomputable def ec59007_799_1_792 :
    Nat :=
  Nat.add ec59007_799_1_648 ec59007_799_1_714

@[reducible] noncomputable def ec59007_799_1_793 :
    Nat :=
  Nat.add ec59007_799_1_668 ec59007_799_1_678

@[reducible] noncomputable def ec59007_799_1_795 :
    Nat :=
  ec59007_799_1_12 ec59007_799_1_792

@[reducible] noncomputable def ec59007_799_1_796 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_793

@[reducible] noncomputable def ec59007_799_1_798 :
    Nat :=
  Nat.add ec59007_799_1_591 ec59007_799_1_745

@[reducible] noncomputable def ec59007_799_1_799 :
    Nat :=
  Nat.add ec59007_799_1_687 ec59007_799_1_692

@[reducible] noncomputable def ec59007_799_1_800 :
    Nat :=
  Nat.add ec59007_799_1_726 ec59007_799_1_662

@[reducible] noncomputable def ec59007_799_1_801 :
    Nat :=
  Nat.add ec59007_799_1_566 ec59007_799_1_750

@[reducible] noncomputable def ec59007_799_1_802 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_801

@[reducible] noncomputable def ec59007_799_1_803 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_800

@[reducible] noncomputable def ec59007_799_1_804 :
    Nat :=
  Nat.add ec59007_799_1_670 ec59007_799_1_721

@[reducible] noncomputable def ec59007_799_1_807 :
    Nat :=
  Nat.add ec59007_799_1_709 ec59007_799_1_701

@[reducible] noncomputable def ec59007_799_1_808 :
    Nat :=
  ec59007_799_1_4 ec59007_799_1_807

@[reducible] noncomputable def ec59007_799_1_810 :
    Nat :=
  Nat.add ec59007_799_1_723 ec59007_799_1_710

@[reducible] noncomputable def ec59007_799_1_813 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5153960755199)) ec59007_799_1_810

@[reducible] noncomputable def ec59007_799_1_815 :
    Nat :=
  Nat.add ec59007_799_1_728 ec59007_799_1_741

@[reducible] noncomputable def ec59007_799_1_816 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_815

@[reducible] noncomputable def ec59007_799_1_818 :
    Nat :=
  Nat.add ec59007_799_1_706 ec59007_799_1_757

@[reducible] noncomputable def ec59007_799_1_821 :
    Nat :=
  Nat.add ec59007_799_1_713 ec59007_799_1_761

@[reducible] noncomputable def ec59007_799_1_822 :
    Nat :=
  ec59007_799_1_19 ec59007_799_1_821

@[reducible] noncomputable def ec59007_799_1_826 :
    Nat :=
  Nat.add ec59007_799_1_686 ec59007_799_1_785

@[reducible] noncomputable def ec59007_799_1_827 :
    Nat :=
  Nat.add ec59007_799_1_791 ec59007_799_1_667

@[reducible] noncomputable def ec59007_799_1_828 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_826

@[reducible] noncomputable def ec59007_799_1_829 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_827

@[reducible] noncomputable def ec59007_799_1_833 :
    Nat :=
  Nat.add ec59007_799_1_759 ec59007_799_1_764

@[reducible] noncomputable def ec59007_799_1_834 :
    Nat :=
  Nat.add ec59007_799_1_682 ec59007_799_1_799

@[reducible] noncomputable def ec59007_799_1_835 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_834

@[reducible] noncomputable def ec59007_799_1_837 :
    Nat :=
  Nat.add ec59007_799_1_691 ec59007_799_1_804

@[reducible] noncomputable def ec59007_799_1_838 :
    Nat :=
  ec59007_799_1_5 ec59007_799_1_837

@[reducible] noncomputable def ec59007_799_1_843 :
    Nat :=
  Nat.add ec59007_799_1_773 ec59007_799_1_778

@[reducible] noncomputable def ec59007_799_1_844 :
    Nat :=
  Nat.add ec59007_799_1_758 ec59007_799_1_795

@[reducible] noncomputable def ec59007_799_1_847 :
    Nat :=
  Nat.add ec59007_799_1_803 ec59007_799_1_747

@[reducible] noncomputable def ec59007_799_1_848 :
    Nat :=
  Nat.add ec59007_799_1_772 ec59007_799_1_798

@[reducible] noncomputable def ec59007_799_1_849 :
    Nat :=
  Nat.add ec59007_799_1_787 ec59007_799_1_789

@[reducible] noncomputable def ec59007_799_1_854 :
    Nat :=
  Nat.add ec59007_799_1_781 ec59007_799_1_818

@[reducible] noncomputable def ec59007_799_1_855 :
    Nat :=
  Nat.add ec59007_799_1_760 ec59007_799_1_828

@[reducible] noncomputable def ec59007_799_1_856 :
    Nat :=
  Nat.add ec59007_799_1_808 ec59007_799_1_813

@[reducible] noncomputable def ec59007_799_1_859 :
    Nat :=
  Nat.add ec59007_799_1_822 ec59007_799_1_802

@[reducible] noncomputable def ec59007_799_1_860 :
    Nat :=
  Nat.add ec59007_799_1_796 ec59007_799_1_829

@[reducible] noncomputable def ec59007_799_1_861 :
    Nat :=
  Nat.add ec59007_799_1_767 ec59007_799_1_844

@[reducible] noncomputable def ec59007_799_1_866 :
    Nat :=
  Nat.add ec59007_799_1_838 ec59007_799_1_816

@[reducible] noncomputable def ec59007_799_1_872 :
    Nat :=
  Nat.add ec59007_799_1_786 ec59007_799_1_856

@[reducible] noncomputable def ec59007_799_1_875 :
    Nat :=
  Nat.add ec59007_799_1_847 ec59007_799_1_833

@[reducible] noncomputable def ec59007_799_1_878 :
    Nat :=
  Nat.add ec59007_799_1_849 ec59007_799_1_843

@[reducible] noncomputable def ec59007_799_1_880 :
    Nat :=
  Nat.add ec59007_799_1_835 ec59007_799_1_866

@[reducible] noncomputable def ec59007_799_1_881 :
    Nat :=
  Nat.add ec59007_799_1_854 ec59007_799_1_859

@[reducible] noncomputable def ec59007_799_1_882 :
    Nat :=
  Nat.add ec59007_799_1_860 ec59007_799_1_855

@[reducible] noncomputable def ec59007_799_1_886 :
    Nat :=
  Nat.add ec59007_799_1_848 ec59007_799_1_878

@[reducible] noncomputable def ec59007_799_1_890 :
    Nat :=
  Nat.add ec59007_799_1_872 ec59007_799_1_875

@[reducible] noncomputable def ec59007_799_1_892 :
    Nat :=
  Nat.add ec59007_799_1_861 ec59007_799_1_881

@[reducible] noncomputable def ec59007_799_1_911 :
    Nat :=
  Nat.add ec59007_799_1_880 ec59007_799_1_882

@[reducible] noncomputable def ec59007_799_1_914 :
    Nat :=
  Nat.add ec59007_799_1_886 ec59007_799_1_890

@[reducible] noncomputable def ec59007_799_1_915 :
    Nat :=
  Nat.add ec59007_799_1_892 ec59007_799_1_911

@[reducible] noncomputable def ec59007_951_1_170 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_144

@[reducible] noncomputable def ec59007_951_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_132

@[reducible] noncomputable def ec59007_951_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_106

@[reducible] noncomputable def ec59007_951_1_173 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_951_1_97

@[reducible] noncomputable def ec59007_951_1_174 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_144

@[reducible] noncomputable def ec59007_951_1_176 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_951_1_87

@[reducible] noncomputable def ec59007_951_1_177 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_150

@[reducible] noncomputable def ec59007_951_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_106

@[reducible] noncomputable def ec59007_951_1_180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_156

@[reducible] noncomputable def ec59007_951_1_181 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_951_1_92

@[reducible] noncomputable def ec59007_951_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_148

@[reducible] noncomputable def ec59007_951_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_163

@[reducible] noncomputable def ec59007_951_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_163

@[reducible] noncomputable def ec59007_951_1_186 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_951_1_97

@[reducible] noncomputable def ec59007_951_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_146

@[reducible] noncomputable def ec59007_951_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec59007_951_1_97

@[reducible] noncomputable def ec59007_951_1_189 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_159

@[reducible] noncomputable def ec59007_951_1_190 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_133

@[reducible] noncomputable def ec59007_951_1_192 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_156

@[reducible] noncomputable def ec59007_951_1_193 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_146

@[reducible] noncomputable def ec59007_951_1_195 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_951_1_90

@[reducible] noncomputable def ec59007_951_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec59007_951_1_92

@[reducible] noncomputable def ec59007_951_1_197 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_951_1_87

@[reducible] noncomputable def ec59007_951_1_199 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec59007_951_1_94

@[reducible] noncomputable def ec59007_951_1_200 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_117

@[reducible] noncomputable def ec59007_951_1_201 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_951_1_95

@[reducible] noncomputable def ec59007_951_1_202 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_132

@[reducible] noncomputable def ec59007_951_1_203 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_159

@[reducible] noncomputable def ec59007_951_1_204 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_951_1_92

@[reducible] noncomputable def ec59007_951_1_206 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_150

@[reducible] noncomputable def ec59007_951_1_207 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_117

@[reducible] noncomputable def ec59007_951_1_208 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_133

@[reducible] noncomputable def ec59007_951_1_209 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_148

@[reducible] noncomputable def ec59007_951_1_210 :
    Nat :=
  ec59007_951_1_174 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_214 :
    Nat :=
  ec59007_951_1_200 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_217 :
    Nat :=
  ec59007_951_1_183 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_219 :
    Nat :=
  ec59007_951_1_185 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_222 :
    Nat :=
  ec59007_951_1_208 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_228 :
    Nat :=
  ec59007_951_1_180 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_253 :
    Nat :=
  ec59007_951_1_192 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_258 :
    Nat :=
  ec59007_951_1_170 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_289 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_246

@[reducible] noncomputable def ec59007_951_1_293 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_279

@[reducible] noncomputable def ec59007_951_1_294 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_230

@[reducible] noncomputable def ec59007_951_1_295 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_256

@[reducible] noncomputable def ec59007_951_1_297 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_239

@[reducible] noncomputable def ec59007_951_1_298 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_224

@[reducible] noncomputable def ec59007_951_1_299 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_215

@[reducible] noncomputable def ec59007_951_1_300 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_260

@[reducible] noncomputable def ec59007_951_1_301 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_226

@[reducible] noncomputable def ec59007_951_1_303 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_223

@[reducible] noncomputable def ec59007_951_1_305 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_257

@[reducible] noncomputable def ec59007_951_1_306 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_248

@[reducible] noncomputable def ec59007_951_1_307 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_212

@[reducible] noncomputable def ec59007_951_1_308 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_220

@[reducible] noncomputable def ec59007_951_1_309 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_248

@[reducible] noncomputable def ec59007_951_1_313 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_252

@[reducible] noncomputable def ec59007_951_1_314 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_215

@[reducible] noncomputable def ec59007_951_1_316 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_282

@[reducible] noncomputable def ec59007_951_1_321 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_256

@[reducible] noncomputable def ec59007_951_1_322 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_246

@[reducible] noncomputable def ec59007_951_1_323 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_235

@[reducible] noncomputable def ec59007_951_1_325 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_230

@[reducible] noncomputable def ec59007_951_1_326 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_235

@[reducible] noncomputable def ec59007_951_1_328 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_252

@[reducible] noncomputable def ec59007_951_1_329 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_223

@[reducible] noncomputable def ec59007_951_1_331 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_257

@[reducible] noncomputable def ec59007_951_1_334 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_239

@[reducible] noncomputable def ec59007_951_1_335 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_224

@[reducible] noncomputable def ec59007_951_1_336 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_282

@[reducible] noncomputable def ec59007_951_1_338 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_260

@[reducible] noncomputable def ec59007_951_1_339 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_226

@[reducible] noncomputable def ec59007_951_1_342 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_220

@[reducible] noncomputable def ec59007_951_1_343 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_279

@[reducible] noncomputable def ec59007_951_1_345 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_212

@[reducible] noncomputable def ec59007_951_1_347 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_218

@[reducible] noncomputable def ec59007_951_1_348 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_218

@[reducible] noncomputable def ec59007_951_1_357 :
    Nat :=
  ec59007_951_1_192 ec59007_951_1_19

@[reducible] noncomputable def ec59007_951_1_358 :
    Nat :=
  ec59007_951_1_342 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_360 :
    Nat :=
  ec59007_951_1_314 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_368 :
    Nat :=
  ec59007_951_1_308 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_370 :
    Nat :=
  ec59007_951_1_323 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_373 :
    Nat :=
  ec59007_951_1_305 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_374 :
    Nat :=
  ec59007_951_1_322 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_378 :
    Nat :=
  ec59007_951_1_331 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_384 :
    Nat :=
  ec59007_951_1_335 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_385 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_253

@[reducible] noncomputable def ec59007_951_1_396 :
    Nat :=
  ec59007_951_1_307 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_399 :
    Nat :=
  ec59007_951_1_295 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_403 :
    Nat :=
  ec59007_951_1_299 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_406 :
    Nat :=
  Nat.mul (nat_lit 2) ec59007_951_1_228

@[reducible] noncomputable def ec59007_951_1_407 :
    Nat :=
  ec59007_951_1_325 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_409 :
    Nat :=
  ec59007_951_1_316 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_412 :
    Nat :=
  ec59007_951_1_309 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_413 :
    Nat :=
  ec59007_951_1_174 ec59007_951_1_30

@[reducible] noncomputable def ec59007_951_1_419 :
    Nat :=
  ec59007_951_1_329 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_420 :
    Nat :=
  ec59007_951_1_348 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_425 :
    Nat :=
  ec59007_951_1_294 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_432 :
    Nat :=
  ec59007_951_1_328 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_440 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_951_1_258

@[reducible] noncomputable def ec59007_951_1_442 :
    Nat :=
  ec59007_951_1_321 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_444 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_210

@[reducible] noncomputable def ec59007_951_1_448 :
    Nat :=
  ec59007_951_1_338 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_451 :
    Nat :=
  ec59007_951_1_301 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_462 :
    Nat :=
  ec59007_951_1_293 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_464 :
    Nat :=
  ec59007_951_1_298 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_467 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_426

@[reducible] noncomputable def ec59007_951_1_468 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_449

@[reducible] noncomputable def ec59007_951_1_469 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_421

@[reducible] noncomputable def ec59007_951_1_471 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_422

@[reducible] noncomputable def ec59007_951_1_472 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_369

@[reducible] noncomputable def ec59007_951_1_473 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_361

@[reducible] noncomputable def ec59007_951_1_474 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_402

@[reducible] noncomputable def ec59007_951_1_475 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_369

@[reducible] noncomputable def ec59007_951_1_476 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_422

@[reducible] noncomputable def ec59007_951_1_477 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_389

@[reducible] noncomputable def ec59007_951_1_478 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_421

@[reducible] noncomputable def ec59007_951_1_479 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_426

@[reducible] noncomputable def ec59007_951_1_480 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_389

@[reducible] noncomputable def ec59007_951_1_481 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_402

@[reducible] noncomputable def ec59007_951_1_483 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_430

@[reducible] noncomputable def ec59007_951_1_484 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_361

@[reducible] noncomputable def ec59007_951_1_486 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_449

@[reducible] noncomputable def ec59007_951_1_487 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_430

@[reducible] noncomputable def ec59007_951_1_489 :
    Nat :=
  ec59007_951_1_336 ec59007_951_1_26

@[reducible] noncomputable def ec59007_951_1_501 :
    Nat :=
  ec59007_951_1_483 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_502 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_951_1_374

@[reducible] noncomputable def ec59007_951_1_506 :
    Nat :=
  ec59007_951_1_303 ec59007_951_1_20

@[reducible] noncomputable def ec59007_951_1_510 :
    Nat :=
  Nat.mul (nat_lit 322575) ec59007_951_1_373

@[reducible] noncomputable def ec59007_951_1_512 :
    Nat :=
  ec59007_951_1_326 ec59007_951_1_75

@[reducible] noncomputable def ec59007_951_1_515 :
    Nat :=
  ec59007_951_1_322 ec59007_951_1_11

@[reducible] noncomputable def ec59007_951_1_516 :
    Nat :=
  ec59007_951_1_289 ec59007_951_1_11

@[reducible] noncomputable def ec59007_951_1_518 :
    Nat :=
  ec59007_951_1_472 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_519 :
    Nat :=
  ec59007_951_1_295 ec59007_951_1_19

@[reducible] noncomputable def ec59007_951_1_522 :
    Nat :=
  ec59007_951_1_293 ec59007_951_1_54

@[reducible] noncomputable def ec59007_951_1_524 :
    Nat :=
  Nat.mul (nat_lit 2696300544) ec59007_951_1_360

@[reducible] noncomputable def ec59007_951_1_527 :
    Nat :=
  ec59007_951_1_347 ec59007_951_1_9

@[reducible] noncomputable def ec59007_951_1_528 :
    Nat :=
  Nat.mul (nat_lit 449383424) ec59007_951_1_432

@[reducible] noncomputable def ec59007_951_1_529 :
    Nat :=
  ec59007_951_1_339 ec59007_951_1_27

@[reducible] noncomputable def ec59007_951_1_531 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_464

@[reducible] noncomputable def ec59007_951_1_536 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_951_1_378

@[reducible] noncomputable def ec59007_951_1_537 :
    Nat :=
  ec59007_951_1_328 ec59007_951_1_43

@[reducible] noncomputable def ec59007_951_1_540 :
    Nat :=
  ec59007_951_1_474 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_541 :
    Nat :=
  ec59007_951_1_331 ec59007_951_1_4

@[reducible] noncomputable def ec59007_951_1_542 :
    Nat :=
  ec59007_951_1_316 ec59007_951_1_26

@[reducible] noncomputable def ec59007_951_1_547 :
    Nat :=
  ec59007_951_1_323 ec59007_951_1_75

@[reducible] noncomputable def ec59007_951_1_548 :
    Nat :=
  ec59007_951_1_306 ec59007_951_1_64

@[reducible] noncomputable def ec59007_951_1_549 :
    Nat :=
  ec59007_951_1_477 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_554 :
    Nat :=
  ec59007_951_1_321 ec59007_951_1_19

@[reducible] noncomputable def ec59007_951_1_555 :
    Nat :=
  ec59007_951_1_334 ec59007_951_1_29

@[reducible] noncomputable def ec59007_951_1_558 :
    Nat :=
  ec59007_951_1_473 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_560 :
    Nat :=
  ec59007_951_1_469 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_563 :
    Nat :=
  ec59007_951_1_313 ec59007_951_1_43

@[reducible] noncomputable def ec59007_951_1_564 :
    Nat :=
  Nat.mul (nat_lit 20493) ec59007_951_1_448

@[reducible] noncomputable def ec59007_951_1_566 :
    Nat :=
  ec59007_951_1_299 ec59007_951_1_25

@[reducible] noncomputable def ec59007_951_1_567 :
    Nat :=
  ec59007_951_1_478 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_570 :
    Nat :=
  Nat.mul (nat_lit 176704751403008) ec59007_951_1_396

@[reducible] noncomputable def ec59007_951_1_572 :
    Nat :=
  ec59007_951_1_476 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_576 :
    Nat :=
  ec59007_951_1_308 ec59007_951_1_57

@[reducible] noncomputable def ec59007_951_1_578 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_951_1_419

@[reducible] noncomputable def ec59007_951_1_585 :
    Nat :=
  ec59007_951_1_325 ec59007_951_1_82

@[reducible] noncomputable def ec59007_951_1_588 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_951_1_403

@[reducible] noncomputable def ec59007_951_1_590 :
    Nat :=
  ec59007_951_1_345 ec59007_951_1_23

@[reducible] noncomputable def ec59007_951_1_592 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_951_1_358

@[reducible] noncomputable def ec59007_951_1_597 :
    Nat :=
  ec59007_951_1_342 ec59007_951_1_57

@[reducible] noncomputable def ec59007_951_1_599 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_399

@[reducible] noncomputable def ec59007_951_1_600 :
    Nat :=
  Nat.mul (nat_lit 2827281050509312) ec59007_951_1_384

@[reducible] noncomputable def ec59007_951_1_607 :
    Nat :=
  ec59007_951_1_300 ec59007_951_1_37

@[reducible] noncomputable def ec59007_951_1_608 :
    Nat :=
  ec59007_951_1_486 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_611 :
    Nat :=
  Nat.mul (nat_lit 146625) ec59007_951_1_407

@[reducible] noncomputable def ec59007_951_1_612 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_951_1_425

@[reducible] noncomputable def ec59007_951_1_613 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_951_1_462

@[reducible] noncomputable def ec59007_951_1_615 :
    Nat :=
  ec59007_951_1_294 ec59007_951_1_82

@[reducible] noncomputable def ec59007_951_1_616 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_951_1_451

@[reducible] noncomputable def ec59007_951_1_618 :
    Nat :=
  Nat.mul (nat_lit 353410131313664) ec59007_951_1_412

@[reducible] noncomputable def ec59007_951_1_620 :
    Nat :=
  ec59007_951_1_467 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_622 :
    Nat :=
  ec59007_951_1_343 ec59007_951_1_54

@[reducible] noncomputable def ec59007_951_1_625 :
    Nat :=
  ec59007_951_1_481 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_627 :
    Nat :=
  Nat.mul (nat_lit 439875) ec59007_951_1_368

@[reducible] noncomputable def ec59007_951_1_628 :
    Nat :=
  ec59007_951_1_479 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_635 :
    Nat → Nat :=
  Nat.add ec59007_951_1_502

@[reducible] noncomputable def ec59007_951_1_640 :
    Nat :=
  ec59007_951_1_58 ec59007_951_1_444

@[reducible] noncomputable def ec59007_951_1_644 :
    Nat → Nat :=
  Nat.add ec59007_951_1_599

@[reducible] noncomputable def ec59007_951_1_645 :
    Nat :=
  ec59007_951_1_70 ec59007_951_1_385

@[reducible] noncomputable def ec59007_951_1_653 :
    Nat :=
  ec59007_951_1_468 ec59007_951_1_74

@[reducible] noncomputable def ec59007_951_1_654 :
    Nat :=
  ec59007_951_1_467 ec59007_951_1_16

@[reducible] noncomputable def ec59007_951_1_655 :
    Nat :=
  ec59007_951_1_478 ec59007_951_1_83

@[reducible] noncomputable def ec59007_951_1_656 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_951_1_576

@[reducible] noncomputable def ec59007_951_1_657 :
    Nat :=
  ec59007_951_1_313 ec59007_951_1_162

@[reducible] noncomputable def ec59007_951_1_658 :
    Nat :=
  ec59007_951_1_345 ec59007_951_1_135

@[reducible] noncomputable def ec59007_951_1_662 :
    Nat :=
  ec59007_951_1_329 ec59007_951_1_137

@[reducible] noncomputable def ec59007_951_1_663 :
    Nat :=
  ec59007_951_1_306 ec59007_951_1_115

@[reducible] noncomputable def ec59007_951_1_665 :
    Nat :=
  ec59007_951_1_331 ec59007_951_1_155

@[reducible] noncomputable def ec59007_951_1_666 :
    Nat :=
  ec59007_951_1_336 ec59007_951_1_109

@[reducible] noncomputable def ec59007_951_1_667 :
    Nat :=
  Nat.mul (nat_lit 299239424) ec59007_951_1_558

@[reducible] noncomputable def ec59007_951_1_668 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_951_1_537

@[reducible] noncomputable def ec59007_951_1_669 :
    Nat :=
  ec59007_951_1_307 ec59007_951_1_135

@[reducible] noncomputable def ec59007_951_1_670 :
    Nat :=
  ec59007_951_1_474 ec59007_951_1_80

@[reducible] noncomputable def ec59007_951_1_673 :
    Nat :=
  Nat.mul (nat_lit 299239424) ec59007_951_1_572

@[reducible] noncomputable def ec59007_951_1_675 :
    Nat :=
  Nat.mul (nat_lit 7) ec59007_951_1_560

@[reducible] noncomputable def ec59007_951_1_676 :
    Nat :=
  ec59007_951_1_314 ec59007_951_1_158

@[reducible] noncomputable def ec59007_951_1_678 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_951_1_597

@[reducible] noncomputable def ec59007_951_1_679 :
    Nat :=
  ec59007_951_1_475 ec59007_951_1_66

@[reducible] noncomputable def ec59007_951_1_682 :
    Nat :=
  ec59007_951_1_480 ec59007_951_1_71

@[reducible] noncomputable def ec59007_951_1_684 :
    Nat :=
  ec59007_951_1_321 ec59007_951_1_156

@[reducible] noncomputable def ec59007_951_1_685 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_951_1_585

@[reducible] noncomputable def ec59007_951_1_686 :
    Nat :=
  ec59007_951_1_477 ec59007_951_1_71

@[reducible] noncomputable def ec59007_951_1_687 :
    Nat :=
  Nat.mul (nat_lit 322575) ec59007_951_1_501

@[reducible] noncomputable def ec59007_951_1_689 :
    Nat :=
  ec59007_951_1_303 ec59007_951_1_137

@[reducible] noncomputable def ec59007_951_1_690 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_951_1_622

@[reducible] noncomputable def ec59007_951_1_693 :
    Nat :=
  ec59007_951_1_326 ec59007_951_1_107

@[reducible] noncomputable def ec59007_951_1_695 :
    Nat :=
  ec59007_951_1_298 ec59007_951_1_160

@[reducible] noncomputable def ec59007_951_1_696 :
    Nat :=
  ec59007_951_1_300 ec59007_951_1_161

@[reducible] noncomputable def ec59007_951_1_698 :
    Nat :=
  ec59007_951_1_343 ec59007_951_1_151

@[reducible] noncomputable def ec59007_951_1_699 :
    Nat :=
  ec59007_951_1_322 ec59007_951_1_134

@[reducible] noncomputable def ec59007_951_1_700 :
    Nat :=
  ec59007_951_1_294 ec59007_951_1_105

@[reducible] noncomputable def ec59007_951_1_701 :
    Nat :=
  Nat.mul (nat_lit 20493) ec59007_951_1_518

@[reducible] noncomputable def ec59007_951_1_703 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_951_1_527

@[reducible] noncomputable def ec59007_951_1_704 :
    Nat :=
  ec59007_951_1_486 ec59007_951_1_74

@[reducible] noncomputable def ec59007_951_1_705 :
    Nat :=
  Nat.mul (nat_lit 329268224) ec59007_951_1_558

@[reducible] noncomputable def ec59007_951_1_707 :
    Nat :=
  ec59007_951_1_342 ec59007_951_1_141

@[reducible] noncomputable def ec59007_951_1_708 :
    Nat :=
  Nat.mul (nat_lit 32) ec59007_951_1_615

@[reducible] noncomputable def ec59007_951_1_710 :
    Nat :=
  ec59007_951_1_309 ec59007_951_1_115

@[reducible] noncomputable def ec59007_951_1_712 :
    Nat :=
  ec59007_951_1_348 ec59007_951_1_112

@[reducible] noncomputable def ec59007_951_1_713 :
    Nat :=
  Nat.mul (nat_lit 594) ec59007_951_1_522

@[reducible] noncomputable def ec59007_951_1_714 :
    Nat :=
  ec59007_951_1_339 ec59007_951_1_110

@[reducible] noncomputable def ec59007_951_1_715 :
    Nat :=
  ec59007_951_1_289 ec59007_951_1_134

@[reducible] noncomputable def ec59007_951_1_716 :
    Nat :=
  Nat.mul (nat_lit 439875) ec59007_951_1_567

@[reducible] noncomputable def ec59007_951_1_717 :
    Nat :=
  ec59007_951_1_297 ec59007_951_1_118

@[reducible] noncomputable def ec59007_951_1_718 :
    Nat :=
  Nat.mul (nat_lit 2696300544) ec59007_951_1_608

@[reducible] noncomputable def ec59007_951_1_719 :
    Nat :=
  Nat.mul (nat_lit 32) ec59007_951_1_628

@[reducible] noncomputable def ec59007_951_1_720 :
    Nat :=
  ec59007_951_1_347 ec59007_951_1_112

@[reducible] noncomputable def ec59007_951_1_721 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_951_1_554

@[reducible] noncomputable def ec59007_951_1_723 :
    Nat :=
  ec59007_951_1_487 ec59007_951_1_10

@[reducible] noncomputable def ec59007_951_1_724 :
    Nat :=
  ec59007_951_1_305 ec59007_951_1_155

@[reducible] noncomputable def ec59007_951_1_725 :
    Nat :=
  ec59007_951_1_338 ec59007_951_1_161

@[reducible] noncomputable def ec59007_951_1_726 :
    Nat :=
  ec59007_951_1_299 ec59007_951_1_158

@[reducible] noncomputable def ec59007_951_1_727 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_560

@[reducible] noncomputable def ec59007_951_1_729 :
    Nat :=
  Nat.mul (nat_lit 146625) ec59007_951_1_549

@[reducible] noncomputable def ec59007_951_1_730 :
    Nat :=
  ec59007_951_1_484 ec59007_951_1_13

@[reducible] noncomputable def ec59007_951_1_731 :
    Nat :=
  ec59007_951_1_295 ec59007_951_1_156

@[reducible] noncomputable def ec59007_951_1_732 :
    Nat :=
  ec59007_951_1_301 ec59007_951_1_110

@[reducible] noncomputable def ec59007_951_1_733 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_547

@[reducible] noncomputable def ec59007_951_1_736 :
    Nat :=
  Nat.mul (nat_lit 353410131313664) ec59007_951_1_625

@[reducible] noncomputable def ec59007_951_1_737 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_516

@[reducible] noncomputable def ec59007_951_1_738 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_951_1_518

@[reducible] noncomputable def ec59007_951_1_739 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_519

@[reducible] noncomputable def ec59007_951_1_740 :
    Nat :=
  ec59007_951_1_483 ec59007_951_1_10

@[reducible] noncomputable def ec59007_951_1_742 :
    Nat :=
  ec59007_951_1_471 ec59007_951_1_21

@[reducible] noncomputable def ec59007_951_1_744 :
    Nat :=
  ec59007_951_1_481 ec59007_951_1_80

@[reducible] noncomputable def ec59007_951_1_749 :
    Nat → Nat :=
  Nat.add ec59007_951_1_687

@[reducible] noncomputable def ec59007_951_1_750 :
    Nat → Nat :=
  Nat.add ec59007_951_1_739

@[reducible] noncomputable def ec59007_951_1_753 :
    Nat → Nat :=
  Nat.add ec59007_951_1_684

@[reducible] noncomputable def ec59007_951_1_754 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2827281050509295)) ec59007_951_1_531

@[reducible] noncomputable def ec59007_951_1_756 :
    Nat → Nat :=
  Nat.add ec59007_951_1_729

@[reducible] noncomputable def ec59007_951_1_759 :
    Nat :=
  ec59007_951_1_487 ec59007_951_1_136

@[reducible] noncomputable def ec59007_951_1_760 :
    Nat :=
  ec59007_951_1_474 ec59007_951_1_129

@[reducible] noncomputable def ec59007_951_1_762 :
    Nat :=
  Nat.mul (nat_lit 2) ec59007_951_1_669

@[reducible] noncomputable def ec59007_951_1_763 :
    Nat :=
  ec59007_951_1_472 ec59007_951_1_108

@[reducible] noncomputable def ec59007_951_1_764 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_731

@[reducible] noncomputable def ec59007_951_1_765 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_951_1_732

@[reducible] noncomputable def ec59007_951_1_766 :
    Nat :=
  Nat.mul (nat_lit 200) ec59007_951_1_720

@[reducible] noncomputable def ec59007_951_1_767 :
    Nat :=
  ec59007_951_1_480 ec59007_951_1_116

@[reducible] noncomputable def ec59007_951_1_768 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_689

@[reducible] noncomputable def ec59007_951_1_769 :
    Nat :=
  ec59007_951_1_476 ec59007_951_1_123

@[reducible] noncomputable def ec59007_951_1_770 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_951_1_676

@[reducible] noncomputable def ec59007_951_1_772 :
    Nat :=
  ec59007_951_1_471 ec59007_951_1_123

@[reducible] noncomputable def ec59007_951_1_773 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_951_1_723

@[reducible] noncomputable def ec59007_951_1_776 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_951_1_725

@[reducible] noncomputable def ec59007_951_1_777 :
    Nat :=
  Nat.mul (nat_lit 12800) ec59007_951_1_696

@[reducible] noncomputable def ec59007_951_1_778 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_714

@[reducible] noncomputable def ec59007_951_1_780 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_951_1_724

@[reducible] noncomputable def ec59007_951_1_781 :
    Nat :=
  ec59007_951_1_481 ec59007_951_1_129

@[reducible] noncomputable def ec59007_951_1_782 :
    Nat :=
  Nat.add ec59007_951_1_655 (nat_lit 0)

@[reducible] noncomputable def ec59007_951_1_783 :
    Nat :=
  ec59007_951_1_468 ec59007_951_1_145

@[reducible] noncomputable def ec59007_951_1_784 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_715

@[reducible] noncomputable def ec59007_951_1_787 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_951_1_693

@[reducible] noncomputable def ec59007_951_1_788 :
    Nat :=
  Nat.mul (nat_lit 8) ec59007_951_1_710

@[reducible] noncomputable def ec59007_951_1_789 :
    Nat :=
  Nat.mul (nat_lit 32) ec59007_951_1_682

@[reducible] noncomputable def ec59007_951_1_790 :
    Nat :=
  ec59007_951_1_478 ec59007_951_1_140

@[reducible] noncomputable def ec59007_951_1_792 :
    Nat :=
  ec59007_951_1_484 ec59007_951_1_149

@[reducible] noncomputable def ec59007_951_1_793 :
    Nat :=
  ec59007_951_1_477 ec59007_951_1_116

@[reducible] noncomputable def ec59007_951_1_794 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_698

@[reducible] noncomputable def ec59007_951_1_795 :
    Nat :=
  Nat.mul (nat_lit 628507648) ec59007_951_1_744

@[reducible] noncomputable def ec59007_951_1_796 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_951_1_665

@[reducible] noncomputable def ec59007_951_1_800 :
    Nat :=
  Nat.mul (nat_lit 146625) ec59007_951_1_654

@[reducible] noncomputable def ec59007_951_1_802 :
    Nat :=
  Nat.mul (nat_lit 29325) ec59007_951_1_654

@[reducible] noncomputable def ec59007_951_1_803 :
    Nat :=
  Nat.mul (nat_lit 20) ec59007_951_1_662

@[reducible] noncomputable def ec59007_951_1_804 :
    Nat :=
  ec59007_951_1_475 ec59007_951_1_108

@[reducible] noncomputable def ec59007_951_1_805 :
    Nat :=
  ec59007_951_1_473 ec59007_951_1_149

@[reducible] noncomputable def ec59007_951_1_806 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_712

@[reducible] noncomputable def ec59007_951_1_807 :
    Nat :=
  ec59007_951_1_479 ec59007_951_1_147

@[reducible] noncomputable def ec59007_951_1_809 :
    Nat :=
  Nat.mul (nat_lit 353409502806016) ec59007_951_1_744

@[reducible] noncomputable def ec59007_951_1_813 :
    Nat → Nat :=
  Nat.add ec59007_951_1_764

@[reducible] noncomputable def ec59007_951_1_815 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4370077)) ec59007_951_1_727

@[reducible] noncomputable def ec59007_951_1_821 :
    Nat :=
  Nat.mul (nat_lit 32) ec59007_951_1_767

@[reducible] noncomputable def ec59007_951_1_823 :
    Nat :=
  ec59007_951_1_471 ec59007_951_1_261

@[reducible] noncomputable def ec59007_951_1_824 :
    Nat :=
  ec59007_951_1_475 ec59007_951_1_245

@[reducible] noncomputable def ec59007_951_1_825 :
    Nat :=
  ec59007_951_1_473 ec59007_951_1_237

@[reducible] noncomputable def ec59007_951_1_826 :
    Nat :=
  ec59007_951_1_481 ec59007_951_1_265

@[reducible] noncomputable def ec59007_951_1_829 :
    Nat :=
  ec59007_951_1_480 ec59007_951_1_213

@[reducible] noncomputable def ec59007_951_1_830 :
    Nat :=
  ec59007_951_1_469 ec59007_951_1_227

@[reducible] noncomputable def ec59007_951_1_833 :
    Nat :=
  ec59007_951_1_472 ec59007_951_1_245

@[reducible] noncomputable def ec59007_951_1_834 :
    Nat :=
  ec59007_951_1_474 ec59007_951_1_265

@[reducible] noncomputable def ec59007_951_1_835 :
    Nat :=
  ec59007_951_1_487 ec59007_951_1_229

@[reducible] noncomputable def ec59007_951_1_836 :
    Nat :=
  ec59007_951_1_484 ec59007_951_1_237

@[reducible] noncomputable def ec59007_951_1_837 :
    Nat :=
  ec59007_951_1_486 ec59007_951_1_266

@[reducible] noncomputable def ec59007_951_1_838 :
    Nat :=
  Nat.mul (nat_lit 1280) ec59007_951_1_804

@[reducible] noncomputable def ec59007_951_1_840 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_951_1_790

@[reducible] noncomputable def ec59007_951_1_843 :
    Nat :=
  ec59007_951_1_483 ec59007_951_1_229

@[reducible] noncomputable def ec59007_951_1_845 :
    Nat :=
  ec59007_951_1_476 ec59007_951_1_261

@[reducible] noncomputable def ec59007_951_1_846 :
    Nat :=
  ec59007_951_1_467 ec59007_951_1_238

@[reducible] noncomputable def ec59007_951_1_847 :
    Nat :=
  ec59007_951_1_479 ec59007_951_1_238

@[reducible] noncomputable def ec59007_951_1_851 :
    Nat :=
  ec59007_951_1_477 ec59007_951_1_213

@[reducible] noncomputable def ec59007_951_1_852 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec59007_951_1_782

@[reducible] noncomputable def ec59007_951_1_860 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_951_1_824

@[reducible] noncomputable def ec59007_951_1_863 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_951_1_830

@[reducible] noncomputable def ec59007_951_1_871 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_823

@[reducible] noncomputable def ec59007_951_1_873 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_951_1_835

@[reducible] noncomputable def ec59007_951_1_879 :
    Nat :=
  Nat.add ec59007_951_1_406 ec59007_951_1_357

@[reducible] noncomputable def ec59007_951_1_883 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_951_1_833

@[reducible] noncomputable def ec59007_951_1_885 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_951_1_847

@[reducible] noncomputable def ec59007_951_1_888 :
    Nat :=
  Nat.add ec59007_951_1_440 ec59007_951_1_413

@[reducible] noncomputable def ec59007_951_1_900 :
    Nat :=
  Nat.add ec59007_951_1_442 ec59007_951_1_554

@[reducible] noncomputable def ec59007_951_1_933 :
    Nat :=
  Nat.add ec59007_951_1_566 ec59007_951_1_588

@[reducible] noncomputable def ec59007_951_1_935 :
    Nat :=
  Nat.add ec59007_951_1_528 ec59007_951_1_563

@[reducible] noncomputable def ec59007_951_1_946 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec59007_951_1_910

@[reducible] noncomputable def ec59007_951_1_955 :
    Nat :=
  ec59007_951_1_753 ec59007_951_1_442

@[reducible] noncomputable def ec59007_951_1_956 :
    Nat :=
  Nat.add ec59007_951_1_541 ec59007_951_1_536

@[reducible] noncomputable def ec59007_951_1_979 :
    Nat :=
  Nat.add ec59007_951_1_611 ec59007_951_1_708

@[reducible] noncomputable def ec59007_951_1_982 :
    Nat :=
  Nat.add ec59007_951_1_489 ec59007_951_1_666

@[reducible] noncomputable def ec59007_951_1_983 :
    Nat :=
  ec59007_951_1_635 ec59007_951_1_737

@[reducible] noncomputable def ec59007_951_1_989 :
    Nat :=
  Nat.add ec59007_951_1_707 ec59007_951_1_592

@[reducible] noncomputable def ec59007_951_1_990 :
    Nat :=
  Nat.add ec59007_951_1_627 ec59007_951_1_678

@[reducible] noncomputable def ec59007_951_1_992 :
    Nat :=
  Nat.add ec59007_951_1_554 ec59007_951_1_684

@[reducible] noncomputable def ec59007_951_1_993 :
    Nat :=
  ec59007_951_1_753 ec59007_951_1_554

@[reducible] noncomputable def ec59007_951_1_994 :
    Nat :=
  Nat.add ec59007_951_1_515 ec59007_951_1_715

@[reducible] noncomputable def ec59007_951_1_995 :
    Nat :=
  Nat.add ec59007_951_1_524 ec59007_951_1_726

@[reducible] noncomputable def ec59007_951_1_996 :
    Nat :=
  Nat.add ec59007_951_1_700 ec59007_951_1_612

@[reducible] noncomputable def ec59007_951_1_997 :
    Nat :=
  Nat.add ec59007_951_1_613 ec59007_951_1_690

@[reducible] noncomputable def ec59007_951_1_999 :
    Nat :=
  Nat.add ec59007_951_1_555 ec59007_951_1_717

@[reducible] noncomputable def ec59007_951_1_1000 :
    Nat :=
  Nat.add ec59007_951_1_600 ec59007_951_1_695

@[reducible] noncomputable def ec59007_951_1_1001 :
    Nat :=
  Nat.add ec59007_951_1_618 ec59007_951_1_663

@[reducible] noncomputable def ec59007_951_1_1002 :
    Nat :=
  Nat.add ec59007_951_1_766 ec59007_951_1_420

@[reducible] noncomputable def ec59007_951_1_1005 :
    Nat :=
  Nat.add ec59007_951_1_542 ec59007_951_1_666

@[reducible] noncomputable def ec59007_951_1_1007 :
    Nat :=
  Nat.add ec59007_951_1_570 ec59007_951_1_658

@[reducible] noncomputable def ec59007_951_1_1008 :
    Nat :=
  Nat.add ec59007_951_1_699 ec59007_951_1_516

@[reducible] noncomputable def ec59007_951_1_1015 :
    Nat :=
  ec59007_951_1_58 ec59007_951_1_935

@[reducible] noncomputable def ec59007_951_1_1020 :
    Nat :=
  Nat.add ec59007_951_1_736 ec59007_951_1_670

@[reducible] noncomputable def ec59007_951_1_1021 :
    Nat :=
  Nat.add ec59007_951_1_776 ec59007_951_1_607

@[reducible] noncomputable def ec59007_951_1_1024 :
    Nat :=
  Nat.add ec59007_951_1_721 ec59007_951_1_684

@[reducible] noncomputable def ec59007_951_1_1025 :
    Nat :=
  Nat.add ec59007_951_1_787 ec59007_951_1_512

@[reducible] noncomputable def ec59007_951_1_1027 :
    Nat :=
  Nat.add ec59007_951_1_564 ec59007_951_1_777

@[reducible] noncomputable def ec59007_951_1_1028 :
    Nat :=
  Nat.add ec59007_951_1_616 ec59007_951_1_778

@[reducible] noncomputable def ec59007_951_1_1031 :
    Nat :=
  Nat.add ec59007_951_1_803 ec59007_951_1_506

@[reducible] noncomputable def ec59007_951_1_1032 :
    Nat :=
  Nat.add ec59007_951_1_578 ec59007_951_1_768

@[reducible] noncomputable def ec59007_951_1_1037 :
    Nat :=
  Nat.add ec59007_951_1_762 ec59007_951_1_590

@[reducible] noncomputable def ec59007_951_1_1038 :
    Nat :=
  ec59007_951_1_635 ec59007_951_1_784

@[reducible] noncomputable def ec59007_951_1_1039 :
    Nat :=
  Nat.add ec59007_951_1_718 ec59007_951_1_653

@[reducible] noncomputable def ec59007_951_1_1040 :
    Nat :=
  Nat.add ec59007_951_1_510 ec59007_951_1_796

@[reducible] noncomputable def ec59007_951_1_1041 :
    Nat :=
  Nat.add ec59007_951_1_788 ec59007_951_1_548

@[reducible] noncomputable def ec59007_951_1_1042 :
    Nat :=
  Nat.add ec59007_951_1_668 ec59007_951_1_657

@[reducible] noncomputable def ec59007_951_1_1043 :
    Nat :=
  Nat.add ec59007_951_1_765 ec59007_951_1_529

@[reducible] noncomputable def ec59007_951_1_1044 :
    Nat :=
  ec59007_951_1_2 ec59007_951_1_997

@[reducible] noncomputable def ec59007_951_1_1045 :
    Nat :=
  ec59007_951_1_60 ec59007_951_1_979

@[reducible] noncomputable def ec59007_951_1_1046 :
    Nat :=
  ec59007_951_1_56 ec59007_951_1_1002

@[reducible] noncomputable def ec59007_951_1_1047 :
    Nat :=
  ec59007_951_1_60 ec59007_951_1_995

@[reducible] noncomputable def ec59007_951_1_1048 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec59007_951_1_1001

@[reducible] noncomputable def ec59007_951_1_1049 :
    Nat :=
  ec59007_951_1_56 ec59007_951_1_994

@[reducible] noncomputable def ec59007_951_1_1050 :
    Nat :=
  ec59007_951_1_70 ec59007_951_1_1007

@[reducible] noncomputable def ec59007_951_1_1052 :
    Nat :=
  ec59007_951_1_8 ec59007_951_1_999

@[reducible] noncomputable def ec59007_951_1_1053 :
    Nat :=
  ec59007_951_1_60 ec59007_951_1_990

@[reducible] noncomputable def ec59007_951_1_1054 :
    Nat :=
  ec59007_951_1_56 ec59007_951_1_1008

@[reducible] noncomputable def ec59007_951_1_1055 :
    Nat :=
  ec59007_951_1_756 ec59007_951_1_789

@[reducible] noncomputable def ec59007_951_1_1056 :
    Nat :=
  Nat.add ec59007_951_1_713 ec59007_951_1_794

@[reducible] noncomputable def ec59007_951_1_1058 :
    Nat :=
  Nat.add ec59007_951_1_793 ec59007_951_1_686

@[reducible] noncomputable def ec59007_951_1_1059 :
    Nat :=
  Nat.add ec59007_951_1_703 ec59007_951_1_806

@[reducible] noncomputable def ec59007_951_1_1064 :
    Nat :=
  Nat.add ec59007_951_1_673 ec59007_951_1_772

@[reducible] noncomputable def ec59007_951_1_1066 :
    Nat :=
  Nat.add ec59007_951_1_846 ec59007_951_1_620

@[reducible] noncomputable def ec59007_951_1_1068 :
    Nat :=
  ec59007_951_1_749 ec59007_951_1_773

@[reducible] noncomputable def ec59007_951_1_1071 :
    Nat :=
  Nat.add ec59007_951_1_800 ec59007_951_1_719

@[reducible] noncomputable def ec59007_951_1_1075 :
    Nat :=
  Nat.add ec59007_951_1_667 ec59007_951_1_792

@[reducible] noncomputable def ec59007_951_1_1077 :
    Nat :=
  ec59007_951_1_60 ec59007_951_1_1040

@[reducible] noncomputable def ec59007_951_1_1079 :
    Nat :=
  ec59007_951_1_56 ec59007_951_1_1043

@[reducible] noncomputable def ec59007_951_1_1080 :
    Nat :=
  ec59007_951_1_48 ec59007_951_1_1027

@[reducible] noncomputable def ec59007_951_1_1081 :
    Nat :=
  ec59007_951_1_56 ec59007_951_1_1031

@[reducible] noncomputable def ec59007_951_1_1082 :
    Nat :=
  ec59007_951_1_31 ec59007_951_1_1028

@[reducible] noncomputable def ec59007_951_1_1083 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19)) ec59007_951_1_1032

@[reducible] noncomputable def ec59007_951_1_1084 :
    Nat :=
  ec59007_951_1_49 ec59007_951_1_1021

@[reducible] noncomputable def ec59007_951_1_1085 :
    Nat :=
  Nat.add ec59007_951_1_705 ec59007_951_1_836

@[reducible] noncomputable def ec59007_951_1_1086 :
    Nat :=
  ec59007_951_1_756 ec59007_951_1_821

@[reducible] noncomputable def ec59007_951_1_1092 :
    Nat :=
  Nat.add ec59007_951_1_701 ec59007_951_1_838

@[reducible] noncomputable def ec59007_951_1_1095 :
    Nat :=
  Nat.add ec59007_951_1_837 ec59007_951_1_704

@[reducible] noncomputable def ec59007_951_1_1097 :
    Nat :=
  Nat.add ec59007_951_1_843 ec59007_951_1_740

@[reducible] noncomputable def ec59007_951_1_1099 :
    Nat :=
  Nat.add ec59007_951_1_795 ec59007_951_1_760

@[reducible] noncomputable def ec59007_951_1_1100 :
    Nat :=
  Nat.add ec59007_951_1_840 ec59007_951_1_675

@[reducible] noncomputable def ec59007_951_1_1101 :
    Nat :=
  Nat.add ec59007_951_1_740 ec59007_951_1_843

@[reducible] noncomputable def ec59007_951_1_1104 :
    Nat :=
  Nat.add ec59007_951_1_826 ec59007_951_1_744

@[reducible] noncomputable def ec59007_951_1_1108 :
    Nat :=
  Nat.add ec59007_951_1_645 ec59007_951_1_879

@[reducible] noncomputable def ec59007_951_1_1109 :
    Nat :=
  ec59007_951_1_8 ec59007_951_1_1056

@[reducible] noncomputable def ec59007_951_1_1110 :
    Nat :=
  ec59007_951_1_41 ec59007_951_1_1059

@[reducible] noncomputable def ec59007_951_1_1111 :
    Nat :=
  ec59007_951_1_78 ec59007_951_1_1071

@[reducible] noncomputable def ec59007_951_1_1113 :
    Nat :=
  Nat.add ec59007_951_1_640 ec59007_951_1_888

@[reducible] noncomputable def ec59007_951_1_1114 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_310 ec59007_951_1_946

@[reducible] noncomputable def ec59007_951_1_1117 :
    Nat :=
  Nat.add ec59007_951_1_851 ec59007_951_1_793

@[reducible] noncomputable def ec59007_951_1_1118 :
    Nat :=
  ec59007_951_1_749 ec59007_951_1_873

@[reducible] noncomputable def ec59007_951_1_1120 :
    Nat :=
  Nat.add ec59007_951_1_809 ec59007_951_1_834

@[reducible] noncomputable def ec59007_951_1_1122 :
    Nat :=
  Nat.add ec59007_951_1_716 ec59007_951_1_863

@[reducible] noncomputable def ec59007_951_1_1123 :
    Nat :=
  Nat.add ec59007_951_1_769 ec59007_951_1_845

@[reducible] noncomputable def ec59007_951_1_1124 :
    Nat :=
  Nat.add ec59007_951_1_738 ec59007_951_1_860

@[reducible] noncomputable def ec59007_951_1_1126 :
    Nat :=
  Nat.add ec59007_951_1_781 ec59007_951_1_826

@[reducible] noncomputable def ec59007_951_1_1127 :
    Nat :=
  Nat.add ec59007_951_1_805 ec59007_951_1_825

@[reducible] noncomputable def ec59007_951_1_1132 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec59007_951_1_1100

@[reducible] noncomputable def ec59007_951_1_1135 :
    Nat :=
  ec59007_951_1_8 ec59007_951_1_1092

@[reducible] noncomputable def ec59007_951_1_1143 :
    Nat :=
  Nat.add ec59007_951_1_802 ec59007_951_1_885

@[reducible] noncomputable def ec59007_951_1_1146 :
    Nat :=
  Nat.add ec59007_951_1_900 ec59007_951_1_731

@[reducible] noncomputable def ec59007_951_1_1147 :
    Nat :=
  Nat.add ec59007_951_1_955 ec59007_951_1_519

@[reducible] noncomputable def ec59007_951_1_1149 :
    Nat :=
  Nat.add ec59007_951_1_883 ec59007_951_1_763

@[reducible] noncomputable def ec59007_951_1_1152 :
    Nat :=
  Nat.add ec59007_951_1_409 ec59007_951_1_982

@[reducible] noncomputable def ec59007_951_1_1153 :
    Nat :=
  Nat.add ec59007_951_1_993 ec59007_951_1_399

@[reducible] noncomputable def ec59007_951_1_1157 :
    Nat :=
  Nat.add ec59007_951_1_992 ec59007_951_1_399

@[reducible] noncomputable def ec59007_951_1_1160 :
    Nat :=
  ec59007_951_1_49 ec59007_951_1_1124

@[reducible] noncomputable def ec59007_951_1_1161 :
    Nat :=
  ec59007_951_1_48 ec59007_951_1_1122

@[reducible] noncomputable def ec59007_951_1_1166 :
    Nat :=
  Nat.add ec59007_951_1_1025 ec59007_951_1_370

@[reducible] noncomputable def ec59007_951_1_1177 :
    Nat :=
  Nat.add ec59007_951_1_1024 ec59007_951_1_399

@[reducible] noncomputable def ec59007_951_1_1184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1176

@[reducible] noncomputable def ec59007_951_1_1186 :
    Nat :=
  ec59007_951_1_40 ec59007_951_1_1143

@[reducible] noncomputable def ec59007_951_1_1192 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1176

@[reducible] noncomputable def ec59007_951_1_1201 :
    Nat :=
  Nat.add ec59007_951_1_656 ec59007_951_1_989

@[reducible] noncomputable def ec59007_951_1_1205 :
    Nat :=
  Nat.add ec59007_951_1_780 ec59007_951_1_956

@[reducible] noncomputable def ec59007_951_1_1206 :
    Nat :=
  ec59007_951_1_1184 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1207 :
    Nat :=
  ec59007_951_1_1192 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1208 :
    Nat :=
  Nat.add ec59007_951_1_685 ec59007_951_1_996

@[reducible] noncomputable def ec59007_951_1_1214 :
    Nat :=
  Nat.add ec59007_951_1_770 ec59007_951_1_933

@[reducible] noncomputable def ec59007_951_1_1219 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_951_1_1181

@[reducible] noncomputable def ec59007_951_1_1222 :
    Nat :=
  Nat.add ec59007_951_1_1000 ec59007_951_1_754

@[reducible] noncomputable def ec59007_951_1_1225 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_7

@[reducible] noncomputable def ec59007_951_1_1226 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_7

@[reducible] noncomputable def ec59007_951_1_1231 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_951_1_1207

@[reducible] noncomputable def ec59007_951_1_1237 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_1206

@[reducible] noncomputable def ec59007_951_1_1243 :
    Nat :=
  ec59007_951_1_78 ec59007_951_1_1205

@[reducible] noncomputable def ec59007_951_1_1255 :
    Nat :=
  ec59007_951_1_40 ec59007_951_1_1208

@[reducible] noncomputable def ec59007_951_1_1256 :
    Nat :=
  ec59007_951_1_78 ec59007_951_1_1201

@[reducible] noncomputable def ec59007_951_1_1259 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_138

@[reducible] noncomputable def ec59007_951_1_1261 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_138

@[reducible] noncomputable def ec59007_951_1_1275 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 29324)) ec59007_951_1_1237

@[reducible] noncomputable def ec59007_951_1_1296 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_951_1_1259

@[reducible] noncomputable def ec59007_951_1_1297 :
    Nat :=
  Nat.mul (nat_lit 594) ec59007_951_1_1261

@[reducible] noncomputable def ec59007_951_1_1299 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_274

@[reducible] noncomputable def ec59007_951_1_1306 :
    Nat :=
  Nat.add ec59007_951_1_1126 ec59007_951_1_540

@[reducible] noncomputable def ec59007_951_1_1307 :
    Nat :=
  Nat.add ec59007_951_1_1066 ec59007_951_1_807

@[reducible] noncomputable def ec59007_951_1_1318 :
    Nat :=
  Nat.add ec59007_951_1_1117 ec59007_951_1_682

@[reducible] noncomputable def ec59007_951_1_1319 :
    Nat :=
  Nat.add ec59007_951_1_1101 ec59007_951_1_759

@[reducible] noncomputable def ec59007_951_1_1320 :
    Nat :=
  ec59007_951_1_644 ec59007_951_1_1147

@[reducible] noncomputable def ec59007_951_1_1322 :
    Nat :=
  Nat.add ec59007_951_1_1104 ec59007_951_1_760

@[reducible] noncomputable def ec59007_951_1_1324 :
    Nat :=
  Nat.add ec59007_951_1_1123 ec59007_951_1_742

@[reducible] noncomputable def ec59007_951_1_1325 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_414

@[reducible] noncomputable def ec59007_951_1_1327 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_414

@[reducible] noncomputable def ec59007_951_1_1330 :
    Nat :=
  Nat.add ec59007_951_1_1058 ec59007_951_1_829

@[reducible] noncomputable def ec59007_951_1_1331 :
    Nat :=
  Nat.add ec59007_951_1_1095 ec59007_951_1_783

@[reducible] noncomputable def ec59007_951_1_1332 :
    Nat :=
  Nat.add ec59007_951_1_1097 ec59007_951_1_759

@[reducible] noncomputable def ec59007_951_1_1335 :
    Nat :=
  Nat.add ec59007_951_1_1127 ec59007_951_1_730

@[reducible] noncomputable def ec59007_951_1_1340 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317

@[reducible] noncomputable def ec59007_951_1_1341 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317

@[reducible] noncomputable def ec59007_951_1_1343 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334

@[reducible] noncomputable def ec59007_951_1_1344 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec59007_951_1_1307

@[reducible] noncomputable def ec59007_951_1_1345 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334

@[reducible] noncomputable def ec59007_951_1_1349 :
    Nat :=
  ec59007_951_1_750 ec59007_951_1_1146

@[reducible] noncomputable def ec59007_951_1_1350 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_596

@[reducible] noncomputable def ec59007_951_1_1351 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_596

@[reducible] noncomputable def ec59007_951_1_1353 :
    Nat :=
  ec59007_951_1_1341 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1355 :
    Nat :=
  ec59007_951_1_1345 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1357 :
    Nat :=
  ec59007_951_1_750 ec59007_951_1_1153

@[reducible] noncomputable def ec59007_951_1_1358 :
    Nat :=
  Nat.add ec59007_951_1_1149 ec59007_951_1_679

@[reducible] noncomputable def ec59007_951_1_1361 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_951_1_1327

@[reducible] noncomputable def ec59007_951_1_1362 :
    Nat :=
  ec59007_951_1_1343 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1363 :
    Nat :=
  ec59007_951_1_1340 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1367 :
    Nat :=
  ec59007_951_1_40 ec59007_951_1_1330

@[reducible] noncomputable def ec59007_951_1_1368 :
    Nat :=
  ec59007_951_1_78 ec59007_951_1_1319

@[reducible] noncomputable def ec59007_951_1_1372 :
    Nat :=
  ec59007_951_1_40 ec59007_951_1_1318

@[reducible] noncomputable def ec59007_951_1_1373 :
    Nat :=
  ec59007_951_1_78 ec59007_951_1_1332

@[reducible] noncomputable def ec59007_951_1_1376 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_951_1_1363

@[reducible] noncomputable def ec59007_951_1_1378 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_63

@[reducible] noncomputable def ec59007_951_1_1379 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_1353

@[reducible] noncomputable def ec59007_951_1_1380 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_35

@[reducible] noncomputable def ec59007_951_1_1381 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_728

@[reducible] noncomputable def ec59007_951_1_1382 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_951_1_1353

@[reducible] noncomputable def ec59007_951_1_1384 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_728

@[reducible] noncomputable def ec59007_951_1_1385 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_951_1_1363

@[reducible] noncomputable def ec59007_951_1_1386 :
    Nat :=
  Nat.add ec59007_951_1_733 ec59007_951_1_1166

@[reducible] noncomputable def ec59007_951_1_1388 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_63

@[reducible] noncomputable def ec59007_951_1_1389 :
    Nat :=
  ec59007_951_1_813 ec59007_951_1_1157

@[reducible] noncomputable def ec59007_951_1_1390 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_35

@[reducible] noncomputable def ec59007_951_1_1394 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1377

@[reducible] noncomputable def ec59007_951_1_1398 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377

@[reducible] noncomputable def ec59007_951_1_1402 :
    Nat :=
  ec59007_951_1_33 ec59007_951_1_1358

@[reducible] noncomputable def ec59007_951_1_1405 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_797

@[reducible] noncomputable def ec59007_951_1_1407 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_157

@[reducible] noncomputable def ec59007_951_1_1410 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_951_1_1388

@[reducible] noncomputable def ec59007_951_1_1411 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_154

@[reducible] noncomputable def ec59007_951_1_1412 :
    Nat :=
  Nat.add ec59007_951_1_852 ec59007_951_1_1132

@[reducible] noncomputable def ec59007_951_1_1413 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_797

@[reducible] noncomputable def ec59007_951_1_1414 :
    Nat :=
  Nat.add ec59007_951_1_1161 ec59007_951_1_815

@[reducible] noncomputable def ec59007_951_1_1415 :
    Nat :=
  ec59007_951_1_1398 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1416 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_154

@[reducible] noncomputable def ec59007_951_1_1417 :
    Nat :=
  ec59007_951_1_1394 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1418 :
    Nat :=
  ec59007_951_1_813 ec59007_951_1_1177

@[reducible] noncomputable def ec59007_951_1_1419 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_157

@[reducible] noncomputable def ec59007_951_1_1420 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_1378

@[reducible] noncomputable def ec59007_951_1_1423 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1856910058928070496641345814)) ec59007_951_1_1379

@[reducible] noncomputable def ec59007_951_1_1427 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408

@[reducible] noncomputable def ec59007_951_1_1428 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408

@[reducible] noncomputable def ec59007_951_1_1431 :
    Nat :=
  Nat.add ec59007_951_1_983 ec59007_951_1_1049

@[reducible] noncomputable def ec59007_951_1_1433 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_848

@[reducible] noncomputable def ec59007_951_1_1434 :
    Nat :=
  ec59007_951_1_1428 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1435 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_951_1_1415

@[reducible] noncomputable def ec59007_951_1_1436 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_951_1_1417

@[reducible] noncomputable def ec59007_951_1_1437 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_951_1_1415

@[reducible] noncomputable def ec59007_951_1_1438 :
    Nat :=
  Nat.mul (nat_lit 594) ec59007_951_1_1416

@[reducible] noncomputable def ec59007_951_1_1440 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_270

@[reducible] noncomputable def ec59007_951_1_1441 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_47

@[reducible] noncomputable def ec59007_951_1_1449 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_254

@[reducible] noncomputable def ec59007_951_1_1450 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_270

@[reducible] noncomputable def ec59007_951_1_1451 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_848

@[reducible] noncomputable def ec59007_951_1_1452 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_47

@[reducible] noncomputable def ec59007_951_1_1454 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_1415

@[reducible] noncomputable def ec59007_951_1_1455 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_951_1_1411

@[reducible] noncomputable def ec59007_951_1_1458 :
    Nat :=
  ec59007_951_1_1427 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1459 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2888477)) ec59007_951_1_1420

@[reducible] noncomputable def ec59007_951_1_1462 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447

@[reducible] noncomputable def ec59007_951_1_1466 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447

@[reducible] noncomputable def ec59007_951_1_1468 :
    Nat :=
  Nat.mul (nat_lit 1833) ec59007_951_1_1440

@[reducible] noncomputable def ec59007_951_1_1472 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_15

@[reducible] noncomputable def ec59007_951_1_1474 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_951_1_1440

@[reducible] noncomputable def ec59007_951_1_1475 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_121

@[reducible] noncomputable def ec59007_951_1_1477 :
    Nat :=
  ec59007_951_1_1462 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1479 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_951_1_1452

@[reducible] noncomputable def ec59007_951_1_1480 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_951_1_1441

@[reducible] noncomputable def ec59007_951_1_1481 :
    Nat :=
  Nat.mul (nat_lit 719) ec59007_951_1_1440

@[reducible] noncomputable def ec59007_951_1_1482 :
    Nat :=
  Nat.mul (nat_lit 594) ec59007_951_1_1450

@[reducible] noncomputable def ec59007_951_1_1486 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_15

@[reducible] noncomputable def ec59007_951_1_1489 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_121

@[reducible] noncomputable def ec59007_951_1_1491 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_363

@[reducible] noncomputable def ec59007_951_1_1492 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_867

@[reducible] noncomputable def ec59007_951_1_1494 :
    Nat :=
  ec59007_951_1_1466 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1495 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_867

@[reducible] noncomputable def ec59007_951_1_1496 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_386

@[reducible] noncomputable def ec59007_951_1_1497 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_363

@[reducible] noncomputable def ec59007_951_1_1500 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476

@[reducible] noncomputable def ec59007_951_1_1506 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 71305339009282986127961578238986682367)) ec59007_951_1_1454

@[reducible] noncomputable def ec59007_951_1_1507 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1476

@[reducible] noncomputable def ec59007_951_1_1509 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_111

@[reducible] noncomputable def ec59007_951_1_1514 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_951_1_1491

@[reducible] noncomputable def ec59007_951_1_1518 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_581

@[reducible] noncomputable def ec59007_951_1_1519 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_280

@[reducible] noncomputable def ec59007_951_1_1521 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_907

@[reducible] noncomputable def ec59007_951_1_1522 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_907

@[reducible] noncomputable def ec59007_951_1_1524 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_951_1_1472

@[reducible] noncomputable def ec59007_951_1_1525 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_546

@[reducible] noncomputable def ec59007_951_1_1529 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_280

@[reducible] noncomputable def ec59007_951_1_1530 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_111

@[reducible] noncomputable def ec59007_951_1_1531 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_581

@[reducible] noncomputable def ec59007_951_1_1532 :
    Nat :=
  Nat.mul (nat_lit 16) ec59007_951_1_1486

@[reducible] noncomputable def ec59007_951_1_1533 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_951_1_1472

@[reducible] noncomputable def ec59007_951_1_1534 :
    Nat :=
  ec59007_951_1_1500 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1537 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_0

@[reducible] noncomputable def ec59007_951_1_1538 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_546

@[reducible] noncomputable def ec59007_951_1_1539 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_951_1_1486

@[reducible] noncomputable def ec59007_951_1_1540 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_0

@[reducible] noncomputable def ec59007_951_1_1541 :
    Nat :=
  ec59007_951_1_1507 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1543 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_1486

@[reducible] noncomputable def ec59007_951_1_1553 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_951

@[reducible] noncomputable def ec59007_951_1_1555 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_692

@[reducible] noncomputable def ec59007_951_1_1556 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_18

@[reducible] noncomputable def ec59007_951_1_1557 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_263

@[reducible] noncomputable def ec59007_951_1_1558 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_263

@[reducible] noncomputable def ec59007_951_1_1559 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_951_1_1537

@[reducible] noncomputable def ec59007_951_1_1560 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_683

@[reducible] noncomputable def ec59007_951_1_1561 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_18

@[reducible] noncomputable def ec59007_951_1_1562 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_434

@[reducible] noncomputable def ec59007_951_1_1563 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_692

@[reducible] noncomputable def ec59007_951_1_1564 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_122

@[reducible] noncomputable def ec59007_951_1_1565 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_434

@[reducible] noncomputable def ec59007_951_1_1566 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_683

@[reducible] noncomputable def ec59007_951_1_1567 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_122

@[reducible] noncomputable def ec59007_951_1_1568 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_1538

@[reducible] noncomputable def ec59007_951_1_1569 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_951_1_1518

@[reducible] noncomputable def ec59007_951_1_1571 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_1540

@[reducible] noncomputable def ec59007_951_1_1572 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_951_1_1540

@[reducible] noncomputable def ec59007_951_1_1573 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_951_1_1540

@[reducible] noncomputable def ec59007_951_1_1574 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_951_1_1525

@[reducible] noncomputable def ec59007_951_1_1575 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_951

@[reducible] noncomputable def ec59007_951_1_1577 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 181338872942194376177565695)) ec59007_951_1_1543

@[reducible] noncomputable def ec59007_951_1_1579 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_1010

@[reducible] noncomputable def ec59007_951_1_1580 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_775

@[reducible] noncomputable def ec59007_951_1_1581 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_951_1_1567

@[reducible] noncomputable def ec59007_951_1_1582 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_951_1_1556

@[reducible] noncomputable def ec59007_951_1_1583 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_401

@[reducible] noncomputable def ec59007_951_1_1589 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_125

@[reducible] noncomputable def ec59007_951_1_1590 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_775

@[reducible] noncomputable def ec59007_951_1_1591 :
    Nat :=
  ec59007_951_1_813 ec59007_951_1_1320

@[reducible] noncomputable def ec59007_951_1_1592 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_551

@[reducible] noncomputable def ec59007_951_1_1593 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_221

@[reducible] noncomputable def ec59007_951_1_1595 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_401

@[reducible] noncomputable def ec59007_951_1_1597 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_221

@[reducible] noncomputable def ec59007_951_1_1599 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_808

@[reducible] noncomputable def ec59007_951_1_1602 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_125

@[reducible] noncomputable def ec59007_951_1_1603 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_951_1_1561

@[reducible] noncomputable def ec59007_951_1_1605 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_1556

@[reducible] noncomputable def ec59007_951_1_1606 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_551

@[reducible] noncomputable def ec59007_951_1_1607 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_951_1_1564

@[reducible] noncomputable def ec59007_951_1_1609 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_1010

@[reducible] noncomputable def ec59007_951_1_1611 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_808

@[reducible] noncomputable def ec59007_951_1_1612 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_951_1_1556

@[reducible] noncomputable def ec59007_951_1_1615 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 71067661773119040269365986509732446207)) ec59007_951_1_1571

@[reducible] noncomputable def ec59007_951_1_1621 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_264

@[reducible] noncomputable def ec59007_951_1_1622 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_264

@[reducible] noncomputable def ec59007_951_1_1623 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_951_1_1592

@[reducible] noncomputable def ec59007_951_1_1625 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_561

@[reducible] noncomputable def ec59007_951_1_1626 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_951_1_1583

@[reducible] noncomputable def ec59007_951_1_1627 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_828

@[reducible] noncomputable def ec59007_951_1_1628 :
    Nat :=
  ec59007_951_1_750 ec59007_951_1_1389

@[reducible] noncomputable def ec59007_951_1_1629 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_828

@[reducible] noncomputable def ec59007_951_1_1631 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_674

@[reducible] noncomputable def ec59007_951_1_1632 :
    Nat :=
  Nat.mul (nat_lit 4) ec59007_951_1_1589

@[reducible] noncomputable def ec59007_951_1_1633 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_1030

@[reducible] noncomputable def ec59007_951_1_1635 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_951_1_1602

@[reducible] noncomputable def ec59007_951_1_1636 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_404

@[reducible] noncomputable def ec59007_951_1_1637 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_1611

@[reducible] noncomputable def ec59007_951_1_1638 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_1030

@[reducible] noncomputable def ec59007_951_1_1639 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_674

@[reducible] noncomputable def ec59007_951_1_1640 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_849

@[reducible] noncomputable def ec59007_951_1_1642 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_561

@[reducible] noncomputable def ec59007_951_1_1643 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_951_1_1589

@[reducible] noncomputable def ec59007_951_1_1644 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_404

@[reducible] noncomputable def ec59007_951_1_1645 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_849

@[reducible] noncomputable def ec59007_951_1_1646 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 71067661773119044327649682726023200767)) ec59007_951_1_1605

@[reducible] noncomputable def ec59007_951_1_1649 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_743

@[reducible] noncomputable def ec59007_951_1_1650 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_951_1_1633

@[reducible] noncomputable def ec59007_951_1_1651 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_630

@[reducible] noncomputable def ec59007_951_1_1652 :
    Nat :=
  Nat.add ec59007_951_1_871 ec59007_951_1_1324

@[reducible] noncomputable def ec59007_951_1_1653 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_866

@[reducible] noncomputable def ec59007_951_1_1654 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_1067

@[reducible] noncomputable def ec59007_951_1_1655 :
    Nat :=
  Nat.mul (nat_lit 8) ec59007_951_1_1642

@[reducible] noncomputable def ec59007_951_1_1656 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_951_1_1629

@[reducible] noncomputable def ec59007_951_1_1657 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_372

@[reducible] noncomputable def ec59007_951_1_1658 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_372

@[reducible] noncomputable def ec59007_951_1_1659 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_786

@[reducible] noncomputable def ec59007_951_1_1660 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_1638

@[reducible] noncomputable def ec59007_951_1_1661 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_630

@[reducible] noncomputable def ec59007_951_1_1662 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_866

@[reducible] noncomputable def ec59007_951_1_1663 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_786

@[reducible] noncomputable def ec59007_951_1_1664 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_743

@[reducible] noncomputable def ec59007_951_1_1665 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_884

@[reducible] noncomputable def ec59007_951_1_1666 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_884

@[reducible] noncomputable def ec59007_951_1_1671 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_1091

@[reducible] noncomputable def ec59007_951_1_1672 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_919

@[reducible] noncomputable def ec59007_951_1_1673 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_1091

@[reducible] noncomputable def ec59007_951_1_1674 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_908

@[reducible] noncomputable def ec59007_951_1_1676 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_822

@[reducible] noncomputable def ec59007_951_1_1677 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_774

@[reducible] noncomputable def ec59007_951_1_1678 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_688

@[reducible] noncomputable def ec59007_951_1_1679 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_908

@[reducible] noncomputable def ec59007_951_1_1680 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_774

@[reducible] noncomputable def ec59007_951_1_1681 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_919

@[reducible] noncomputable def ec59007_951_1_1682 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_688

@[reducible] noncomputable def ec59007_951_1_1683 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_491

@[reducible] noncomputable def ec59007_951_1_1684 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_822

@[reducible] noncomputable def ec59007_951_1_1685 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_491

@[reducible] noncomputable def ec59007_951_1_1688 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_1115

@[reducible] noncomputable def ec59007_951_1_1689 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_761

@[reducible] noncomputable def ec59007_951_1_1690 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_880

@[reducible] noncomputable def ec59007_951_1_1691 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_1115

@[reducible] noncomputable def ec59007_951_1_1692 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_937

@[reducible] noncomputable def ec59007_951_1_1693 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_711

@[reducible] noncomputable def ec59007_951_1_1695 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_711

@[reducible] noncomputable def ec59007_951_1_1696 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_831

@[reducible] noncomputable def ec59007_951_1_1698 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_761

@[reducible] noncomputable def ec59007_951_1_1699 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_937

@[reducible] noncomputable def ec59007_951_1_1700 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_880

@[reducible] noncomputable def ec59007_951_1_1701 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_831

@[reducible] noncomputable def ec59007_951_1_1702 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_938

@[reducible] noncomputable def ec59007_951_1_1703 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_938

@[reducible] noncomputable def ec59007_951_1_1704 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_951_1_1683

@[reducible] noncomputable def ec59007_951_1_1718 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_986

@[reducible] noncomputable def ec59007_951_1_1720 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_850

@[reducible] noncomputable def ec59007_951_1_1722 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_987

@[reducible] noncomputable def ec59007_951_1_1723 :
    Nat :=
  ec59007_951_1_1192 ec59007_951_1_1139

@[reducible] noncomputable def ec59007_951_1_1724 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_799

@[reducible] noncomputable def ec59007_951_1_1728 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_987

@[reducible] noncomputable def ec59007_951_1_1730 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_799

@[reducible] noncomputable def ec59007_951_1_1731 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_850

@[reducible] noncomputable def ec59007_951_1_1732 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_913

@[reducible] noncomputable def ec59007_951_1_1733 :
    Nat :=
  ec59007_951_1_1184 ec59007_951_1_1139

@[reducible] noncomputable def ec59007_951_1_1734 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_886

@[reducible] noncomputable def ec59007_951_1_1735 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_913

@[reducible] noncomputable def ec59007_951_1_1736 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_986

@[reducible] noncomputable def ec59007_951_1_1737 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_886

@[reducible] noncomputable def ec59007_951_1_1746 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_1026

@[reducible] noncomputable def ec59007_951_1_1747 :
    Nat :=
  Nat.mul (nat_lit 20) ec59007_951_1_1723

@[reducible] noncomputable def ec59007_951_1_1748 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_945

@[reducible] noncomputable def ec59007_951_1_1749 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_915

@[reducible] noncomputable def ec59007_951_1_1750 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_869

@[reducible] noncomputable def ec59007_951_1_1752 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_915

@[reducible] noncomputable def ec59007_951_1_1753 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_820

@[reducible] noncomputable def ec59007_951_1_1754 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_1033

@[reducible] noncomputable def ec59007_951_1_1756 :
    Nat :=
  Nat.add ec59007_951_1_1039 ec59007_951_1_1331

@[reducible] noncomputable def ec59007_951_1_1758 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_1026

@[reducible] noncomputable def ec59007_951_1_1759 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_869

@[reducible] noncomputable def ec59007_951_1_1761 :
    Nat :=
  Nat.add ec59007_951_1_1020 ec59007_951_1_1322

@[reducible] noncomputable def ec59007_951_1_1762 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_820

@[reducible] noncomputable def ec59007_951_1_1763 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_1033

@[reducible] noncomputable def ec59007_951_1_1764 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_945

@[reducible] noncomputable def ec59007_951_1_1768 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_1063

@[reducible] noncomputable def ec59007_951_1_1769 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_911

@[reducible] noncomputable def ec59007_951_1_1770 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_948

@[reducible] noncomputable def ec59007_951_1_1772 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_1004

@[reducible] noncomputable def ec59007_951_1_1773 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_951_1_1758

@[reducible] noncomputable def ec59007_951_1_1774 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_1057

@[reducible] noncomputable def ec59007_951_1_1777 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_1057

@[reducible] noncomputable def ec59007_951_1_1778 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_870

@[reducible] noncomputable def ec59007_951_1_1781 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_948

@[reducible] noncomputable def ec59007_951_1_1782 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_1063

@[reducible] noncomputable def ec59007_951_1_1784 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_911

@[reducible] noncomputable def ec59007_951_1_1785 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_1004

@[reducible] noncomputable def ec59007_951_1_1794 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_920

@[reducible] noncomputable def ec59007_951_1_1795 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_980

@[reducible] noncomputable def ec59007_951_1_1796 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_1107

@[reducible] noncomputable def ec59007_951_1_1798 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_1018

@[reducible] noncomputable def ec59007_951_1_1799 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_1088

@[reducible] noncomputable def ec59007_951_1_1801 :
    Nat :=
  Nat.add ec59007_951_1_1120 ec59007_951_1_1306

@[reducible] noncomputable def ec59007_951_1_1802 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_980

@[reducible] noncomputable def ec59007_951_1_1805 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_1018

@[reducible] noncomputable def ec59007_951_1_1806 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_957

@[reducible] noncomputable def ec59007_951_1_1808 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_957

@[reducible] noncomputable def ec59007_951_1_1810 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_1107

@[reducible] noncomputable def ec59007_951_1_1811 :
    Nat :=
  Nat.add ec59007_951_1_1085 ec59007_951_1_1335

@[reducible] noncomputable def ec59007_951_1_1812 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_1088

@[reducible] noncomputable def ec59007_951_1_1813 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_920

@[reducible] noncomputable def ec59007_951_1_1815 :
    Nat :=
  Nat.add ec59007_951_1_1055 ec59007_951_1_1367

@[reducible] noncomputable def ec59007_951_1_1819 :
    Nat :=
  Nat.add ec59007_951_1_1068 ec59007_951_1_1373

@[reducible] noncomputable def ec59007_951_1_1822 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_981

@[reducible] noncomputable def ec59007_951_1_1823 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_1128

@[reducible] noncomputable def ec59007_951_1_1824 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_951_1_1798

@[reducible] noncomputable def ec59007_951_1_1825 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_1131

@[reducible] noncomputable def ec59007_951_1_1826 :
    Nat :=
  Nat.add ec59007_951_1_1111 ec59007_951_1_1344

@[reducible] noncomputable def ec59007_951_1_1827 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_1070

@[reducible] noncomputable def ec59007_951_1_1828 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_1128

@[reducible] noncomputable def ec59007_951_1_1829 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_1131

@[reducible] noncomputable def ec59007_951_1_1830 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_981

@[reducible] noncomputable def ec59007_951_1_1832 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_1070

@[reducible] noncomputable def ec59007_951_1_1833 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_1019

@[reducible] noncomputable def ec59007_951_1_1834 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_939

@[reducible] noncomputable def ec59007_951_1_1835 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_939

@[reducible] noncomputable def ec59007_951_1_1837 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_1019

@[reducible] noncomputable def ec59007_951_1_1840 :
    Nat :=
  Nat.add ec59007_951_1_1086 ec59007_951_1_1372

@[reducible] noncomputable def ec59007_951_1_1841 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_1144

@[reducible] noncomputable def ec59007_951_1_1842 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_1036

@[reducible] noncomputable def ec59007_951_1_1843 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_1829

@[reducible] noncomputable def ec59007_951_1_1844 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_1144

@[reducible] noncomputable def ec59007_951_1_1845 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1036

@[reducible] noncomputable def ec59007_951_1_1846 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_1137

@[reducible] noncomputable def ec59007_951_1_1847 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_1833

@[reducible] noncomputable def ec59007_951_1_1848 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_1060

@[reducible] noncomputable def ec59007_951_1_1849 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_1060

@[reducible] noncomputable def ec59007_951_1_1850 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_1106

@[reducible] noncomputable def ec59007_951_1_1851 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_1106

@[reducible] noncomputable def ec59007_951_1_1852 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_985

@[reducible] noncomputable def ec59007_951_1_1853 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_985

@[reducible] noncomputable def ec59007_951_1_1854 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_951_1_1825

@[reducible] noncomputable def ec59007_951_1_1855 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_1137

@[reducible] noncomputable def ec59007_951_1_1856 :
    Nat :=
  Nat.add ec59007_951_1_1118 ec59007_951_1_1368

@[reducible] noncomputable def ec59007_951_1_1857 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_1171

@[reducible] noncomputable def ec59007_951_1_1858 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_1102

@[reducible] noncomputable def ec59007_951_1_1861 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_1061

@[reducible] noncomputable def ec59007_951_1_1862 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_1121

@[reducible] noncomputable def ec59007_951_1_1863 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_1168

@[reducible] noncomputable def ec59007_951_1_1864 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1034

@[reducible] noncomputable def ec59007_951_1_1865 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1034

@[reducible] noncomputable def ec59007_951_1_1866 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_1102

@[reducible] noncomputable def ec59007_951_1_1867 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_1168

@[reducible] noncomputable def ec59007_951_1_1868 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_1121

@[reducible] noncomputable def ec59007_951_1_1872 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_1171

@[reducible] noncomputable def ec59007_951_1_1874 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1061

@[reducible] noncomputable def ec59007_951_1_1876 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9830374)) ec59007_951_1_1847

@[reducible] noncomputable def ec59007_951_1_1877 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1073

@[reducible] noncomputable def ec59007_951_1_1878 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_1199

@[reducible] noncomputable def ec59007_951_1_1880 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_951_1_1861

@[reducible] noncomputable def ec59007_951_1_1881 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1073

@[reducible] noncomputable def ec59007_951_1_1882 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_1105

@[reducible] noncomputable def ec59007_951_1_1883 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_1156

@[reducible] noncomputable def ec59007_951_1_1884 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1105

@[reducible] noncomputable def ec59007_951_1_1885 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_1212

@[reducible] noncomputable def ec59007_951_1_1886 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_951_1_1858

@[reducible] noncomputable def ec59007_951_1_1887 :
    Nat :=
  Nat.add ec59007_951_1_1135 ec59007_951_1_1402

@[reducible] noncomputable def ec59007_951_1_1888 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_1156

@[reducible] noncomputable def ec59007_951_1_1889 :
    Nat :=
  Nat.add ec59007_951_1_1231 ec59007_951_1_1296

@[reducible] noncomputable def ec59007_951_1_1890 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_1130

@[reducible] noncomputable def ec59007_951_1_1891 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_1130

@[reducible] noncomputable def ec59007_951_1_1892 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_1199

@[reducible] noncomputable def ec59007_951_1_1894 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_1169

@[reducible] noncomputable def ec59007_951_1_1895 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1087

@[reducible] noncomputable def ec59007_951_1_1896 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_951_1_1877

@[reducible] noncomputable def ec59007_951_1_1897 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_1169

@[reducible] noncomputable def ec59007_951_1_1899 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_1125

@[reducible] noncomputable def ec59007_951_1_1900 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_1140

@[reducible] noncomputable def ec59007_951_1_1901 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_1140

@[reducible] noncomputable def ec59007_951_1_1902 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1125

@[reducible] noncomputable def ec59007_951_1_1903 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1087

@[reducible] noncomputable def ec59007_951_1_1904 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_1230

@[reducible] noncomputable def ec59007_951_1_1905 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_951_1_1878

@[reducible] noncomputable def ec59007_951_1_1906 :
    Nat :=
  Nat.mul (nat_lit 2) ec59007_951_1_1890

@[reducible] noncomputable def ec59007_951_1_1907 :
    Nat :=
  Nat.mul (nat_lit 16) ec59007_951_1_1891

@[reducible] noncomputable def ec59007_951_1_1908 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_1892

@[reducible] noncomputable def ec59007_951_1_1909 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_1230

@[reducible] noncomputable def ec59007_951_1_1910 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_1233

@[reducible] noncomputable def ec59007_951_1_1911 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 424)) ec59007_951_1_1889

@[reducible] noncomputable def ec59007_951_1_1912 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_1172

@[reducible] noncomputable def ec59007_951_1_1913 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1116

@[reducible] noncomputable def ec59007_951_1_1914 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_1204

@[reducible] noncomputable def ec59007_951_1_1915 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_1266

@[reducible] noncomputable def ec59007_951_1_1916 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_1138

@[reducible] noncomputable def ec59007_951_1_1917 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_1266

@[reducible] noncomputable def ec59007_951_1_1918 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_1265

@[reducible] noncomputable def ec59007_951_1_1919 :
    Nat :=
  Nat.add ec59007_951_1_1261 ec59007_951_1_1325

@[reducible] noncomputable def ec59007_951_1_1920 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_1265

@[reducible] noncomputable def ec59007_951_1_1921 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1116

@[reducible] noncomputable def ec59007_951_1_1922 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_1204

@[reducible] noncomputable def ec59007_951_1_1923 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_1172

@[reducible] noncomputable def ec59007_951_1_1924 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1138

@[reducible] noncomputable def ec59007_951_1_1927 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_1229

@[reducible] noncomputable def ec59007_951_1_1928 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_1229

@[reducible] noncomputable def ec59007_951_1_1929 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1148

@[reducible] noncomputable def ec59007_951_1_1930 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1164

@[reducible] noncomputable def ec59007_951_1_1931 :
    Nat :=
  ec59007_951_1_1341 ec59007_951_1_1293

@[reducible] noncomputable def ec59007_951_1_1932 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_1213

@[reducible] noncomputable def ec59007_951_1_1933 :
    Nat :=
  ec59007_951_1_1343 ec59007_951_1_1309

@[reducible] noncomputable def ec59007_951_1_1934 :
    Nat :=
  ec59007_951_1_1340 ec59007_951_1_1293

@[reducible] noncomputable def ec59007_951_1_1935 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_951_1_1922

@[reducible] noncomputable def ec59007_951_1_1936 :
    Nat :=
  ec59007_951_1_1345 ec59007_951_1_1309

@[reducible] noncomputable def ec59007_951_1_1937 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_1213

@[reducible] noncomputable def ec59007_951_1_1938 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1148

@[reducible] noncomputable def ec59007_951_1_1942 :
    Nat :=
  ec59007_951_1_49 ec59007_951_1_1919

@[reducible] noncomputable def ec59007_951_1_1943 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1211

@[reducible] noncomputable def ec59007_951_1_1944 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1165

@[reducible] noncomputable def ec59007_951_1_1945 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_951_1_1927

@[reducible] noncomputable def ec59007_951_1_1946 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_1262

@[reducible] noncomputable def ec59007_951_1_1947 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_1234

@[reducible] noncomputable def ec59007_951_1_1948 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_1211

@[reducible] noncomputable def ec59007_951_1_1949 :
    Nat :=
  Nat.mul (nat_lit 20) ec59007_951_1_1933

@[reducible] noncomputable def ec59007_951_1_1950 :
    Nat :=
  Nat.add ec59007_951_1_1226 ec59007_951_1_1413

@[reducible] noncomputable def ec59007_951_1_1951 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1165

@[reducible] noncomputable def ec59007_951_1_1952 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_1234

@[reducible] noncomputable def ec59007_951_1_1953 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_1262

@[reducible] noncomputable def ec59007_951_1_1954 :
    Nat :=
  Nat.mul (nat_lit 200) ec59007_951_1_1934

@[reducible] noncomputable def ec59007_951_1_1955 :
    Nat :=
  Nat.mul (nat_lit 20) ec59007_951_1_1934

@[reducible] noncomputable def ec59007_951_1_1962 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_1241

@[reducible] noncomputable def ec59007_951_1_1963 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_1294

@[reducible] noncomputable def ec59007_951_1_1964 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1203

@[reducible] noncomputable def ec59007_951_1_1967 :
    Nat :=
  Nat.add ec59007_951_1_1064 ec59007_951_1_1652

@[reducible] noncomputable def ec59007_951_1_1968 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_1294

@[reducible] noncomputable def ec59007_951_1_1970 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1241

@[reducible] noncomputable def ec59007_951_1_1971 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1203

@[reducible] noncomputable def ec59007_951_1_1973 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_1263

@[reducible] noncomputable def ec59007_951_1_1974 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_951_1_1946

@[reducible] noncomputable def ec59007_951_1_1977 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_1263

@[reducible] noncomputable def ec59007_951_1_1978 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_1267

@[reducible] noncomputable def ec59007_951_1_1979 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1236

@[reducible] noncomputable def ec59007_951_1_1980 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_1312

@[reducible] noncomputable def ec59007_951_1_1982 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_951_1_1962

@[reducible] noncomputable def ec59007_951_1_1983 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_1321

@[reducible] noncomputable def ec59007_951_1_1984 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1267

@[reducible] noncomputable def ec59007_951_1_1986 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_1312

@[reducible] noncomputable def ec59007_951_1_1987 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_1321

@[reducible] noncomputable def ec59007_951_1_1988 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1236

@[reducible] noncomputable def ec59007_951_1_1989 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_951_1_1963

@[reducible] noncomputable def ec59007_951_1_1991 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1260

@[reducible] noncomputable def ec59007_951_1_1992 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_951_1_1979

@[reducible] noncomputable def ec59007_951_1_1993 :
    Nat :=
  ec59007_951_1_1398 ec59007_951_1_1365

@[reducible] noncomputable def ec59007_951_1_1994 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_951_1_1987

@[reducible] noncomputable def ec59007_951_1_1995 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_951_1_1978

@[reducible] noncomputable def ec59007_951_1_1996 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_951_1_1980

@[reducible] noncomputable def ec59007_951_1_1998 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_1303

@[reducible] noncomputable def ec59007_951_1_1999 :
    Nat :=
  ec59007_951_1_1394 ec59007_951_1_1365

@[reducible] noncomputable def ec59007_951_1_2000 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1303

@[reducible] noncomputable def ec59007_951_1_2001 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_1323

@[reducible] noncomputable def ec59007_951_1_2002 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_1323

@[reducible] noncomputable def ec59007_951_1_2003 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1260

@[reducible] noncomputable def ec59007_951_1_2004 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1328

@[reducible] noncomputable def ec59007_951_1_2005 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_951_1_1991

@[reducible] noncomputable def ec59007_951_1_2006 :
    Nat :=
  Nat.add ec59007_951_1_1355 ec59007_951_1_1419

@[reducible] noncomputable def ec59007_951_1_2007 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_951_1_1998

@[reducible] noncomputable def ec59007_951_1_2010 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_1354

@[reducible] noncomputable def ec59007_951_1_2011 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_1354

@[reducible] noncomputable def ec59007_951_1_2012 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1295

@[reducible] noncomputable def ec59007_951_1_2013 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1295

@[reducible] noncomputable def ec59007_951_1_2015 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_1328

@[reducible] noncomputable def ec59007_951_1_2017 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_1360

@[reducible] noncomputable def ec59007_951_1_2018 :
    Nat :=
  ec59007_951_1_1428 ec59007_951_1_1383

@[reducible] noncomputable def ec59007_951_1_2019 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1326

@[reducible] noncomputable def ec59007_951_1_2020 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_951_1_2015

@[reducible] noncomputable def ec59007_951_1_2021 :
    Nat :=
  ec59007_951_1_1427 ec59007_951_1_1383

@[reducible] noncomputable def ec59007_951_1_2022 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1360

@[reducible] noncomputable def ec59007_951_1_2023 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1326

@[reducible] noncomputable def ec59007_951_1_2024 :
    Nat :=
  Nat.add ec59007_951_1_1350 ec59007_951_1_1433

@[reducible] noncomputable def ec59007_951_1_2025 :
    Nat :=
  Nat.add ec59007_951_1_1225 ec59007_951_1_1579

@[reducible] noncomputable def ec59007_951_1_2026 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_951_1_2004

@[reducible] noncomputable def ec59007_951_1_2027 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_951_1_2010

@[reducible] noncomputable def ec59007_951_1_2028 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_951_1_2012

@[reducible] noncomputable def ec59007_951_1_2030 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_951_1_2023

@[reducible] noncomputable def ec59007_951_1_2031 :
    Nat :=
  Nat.add ec59007_951_1_1385 ec59007_951_1_1455

@[reducible] noncomputable def ec59007_951_1_2032 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_1391

@[reducible] noncomputable def ec59007_951_1_2033 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_951_1_2019

@[reducible] noncomputable def ec59007_951_1_2034 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1356

@[reducible] noncomputable def ec59007_951_1_2035 :
    Nat :=
  Nat.add ec59007_951_1_1492 ec59007_951_1_1351

@[reducible] noncomputable def ec59007_951_1_2036 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1356

@[reducible] noncomputable def ec59007_951_1_2037 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1391

@[reducible] noncomputable def ec59007_951_1_2042 :
    Nat :=
  ec59007_951_1_5 ec59007_951_1_2024

@[reducible] noncomputable def ec59007_951_1_2046 :
    Nat :=
  ec59007_951_1_1462 ec59007_951_1_1421

@[reducible] noncomputable def ec59007_951_1_2048 :
    Nat :=
  ec59007_951_1_1466 ec59007_951_1_1421

@[reducible] noncomputable def ec59007_951_1_2052 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1374

@[reducible] noncomputable def ec59007_951_1_2053 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1374

@[reducible] noncomputable def ec59007_951_1_2054 :
    Nat :=
  ec59007_951_1_5 ec59007_951_1_2035

@[reducible] noncomputable def ec59007_951_1_2055 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1225523114)) ec59007_951_1_2031

@[reducible] noncomputable def ec59007_951_1_2056 :
    Nat :=
  Nat.mul (nat_lit 200) ec59007_951_1_2048

@[reducible] noncomputable def ec59007_951_1_2057 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1404

@[reducible] noncomputable def ec59007_951_1_2058 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1404

@[reducible] noncomputable def ec59007_951_1_2059 :
    Nat :=
  Nat.add ec59007_951_1_1384 ec59007_951_1_1521

@[reducible] noncomputable def ec59007_951_1_2062 :
    Nat :=
  Nat.add ec59007_951_1_1410 ec59007_951_1_1474

@[reducible] noncomputable def ec59007_951_1_2063 :
    Nat :=
  Nat.mul (nat_lit 20) ec59007_951_1_2048

@[reducible] noncomputable def ec59007_951_1_2064 :
    Nat :=
  Nat.add ec59007_951_1_1361 ec59007_951_1_1553

@[reducible] noncomputable def ec59007_951_1_2065 :
    Nat :=
  Nat.add ec59007_951_1_1480 ec59007_951_1_1437

@[reducible] noncomputable def ec59007_951_1_2066 :
    Nat :=
  Nat.add ec59007_951_1_1416 ec59007_951_1_1531

@[reducible] noncomputable def ec59007_951_1_2067 :
    Nat :=
  ec59007_951_1_1500 ec59007_951_1_1444

@[reducible] noncomputable def ec59007_951_1_2068 :
    Nat :=
  Nat.add ec59007_951_1_1297 ec59007_951_1_1660

@[reducible] noncomputable def ec59007_951_1_2069 :
    Nat :=
  ec59007_951_1_1507 ec59007_951_1_1444

@[reducible] noncomputable def ec59007_951_1_2071 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 41861)) ec59007_951_1_2062

@[reducible] noncomputable def ec59007_951_1_2079 :
    Nat :=
  Nat.add ec59007_951_1_1590 ec59007_951_1_1390

@[reducible] noncomputable def ec59007_951_1_2080 :
    Nat :=
  Nat.add ec59007_951_1_1529 ec59007_951_1_1435

@[reducible] noncomputable def ec59007_951_1_2084 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 36909872639)) ec59007_951_1_2066

@[reducible] noncomputable def ec59007_951_1_2085 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec59007_951_1_2068

@[reducible] noncomputable def ec59007_951_1_2086 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 786431)) ec59007_951_1_2065

@[reducible] noncomputable def ec59007_951_1_2092 :
    Nat :=
  ec59007_951_1_39 ec59007_951_1_2079

@[reducible] noncomputable def ec59007_951_1_2093 :
    Nat :=
  Nat.add ec59007_951_1_1606 ec59007_951_1_1452

@[reducible] noncomputable def ec59007_951_1_2094 :
    Nat :=
  Nat.add ec59007_951_1_1530 ec59007_951_1_1532

@[reducible] noncomputable def ec59007_951_1_2097 :
    Nat :=
  Nat.add ec59007_951_1_1568 ec59007_951_1_1481

@[reducible] noncomputable def ec59007_951_1_2098 :
    Nat :=
  Nat.add ec59007_951_1_1450 ec59007_951_1_1627

@[reducible] noncomputable def ec59007_951_1_2100 :
    Nat :=
  Nat.add ec59007_951_1_1509 ec59007_951_1_1557

@[reducible] noncomputable def ec59007_951_1_2101 :
    Nat :=
  ec59007_951_1_14 ec59007_951_1_2093

@[reducible] noncomputable def ec59007_951_1_2102 :
    Nat :=
  ec59007_951_1_77 ec59007_951_1_2097

@[reducible] noncomputable def ec59007_951_1_2103 :
    Nat :=
  ec59007_951_1_17 ec59007_951_1_2094

@[reducible] noncomputable def ec59007_951_1_2109 :
    Nat :=
  Nat.add ec59007_951_1_1637 ec59007_951_1_1468

@[reducible] noncomputable def ec59007_951_1_2110 :
    Nat :=
  Nat.add ec59007_951_1_1640 ec59007_951_1_1497

@[reducible] noncomputable def ec59007_951_1_2111 :
    Nat :=
  Nat.add ec59007_951_1_1434 ec59007_951_1_1649

@[reducible] noncomputable def ec59007_951_1_2112 :
    Nat :=
  Nat.add ec59007_951_1_1671 ec59007_951_1_1405

@[reducible] noncomputable def ec59007_951_1_2114 :
    Nat :=
  Nat.add ec59007_951_1_1381 ec59007_951_1_1691

@[reducible] noncomputable def ec59007_951_1_2115 :
    Nat :=
  Nat.add ec59007_951_1_1631 ec59007_951_1_1489

@[reducible] noncomputable def ec59007_951_1_2117 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279999)) ec59007_951_1_2098

@[reducible] noncomputable def ec59007_951_1_2118 :
    Nat :=
  Nat.add ec59007_951_1_1574 ec59007_951_1_1599

@[reducible] noncomputable def ec59007_951_1_2120 :
    Nat :=
  Nat.add ec59007_951_1_1680 ec59007_951_1_1458

@[reducible] noncomputable def ec59007_951_1_2122 :
    Nat :=
  Nat.add ec59007_951_1_1524 ec59007_951_1_1626

@[reducible] noncomputable def ec59007_951_1_2123 :
    Nat :=
  Nat.add ec59007_951_1_1581 ec59007_951_1_1572

@[reducible] noncomputable def ec59007_951_1_2124 :
    Nat :=
  Nat.add ec59007_951_1_1477 ec59007_951_1_1651

@[reducible] noncomputable def ec59007_951_1_2127 :
    Nat :=
  ec59007_951_1_77 ec59007_951_1_2109

@[reducible] noncomputable def ec59007_951_1_2131 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2115

@[reducible] noncomputable def ec59007_951_1_2134 :
    Nat :=
  Nat.add ec59007_951_1_1562 ec59007_951_1_1623

@[reducible] noncomputable def ec59007_951_1_2138 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1179647)) ec59007_951_1_2123

@[reducible] noncomputable def ec59007_951_1_2139 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2124

@[reducible] noncomputable def ec59007_951_1_2140 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16383)) ec59007_951_1_2122

@[reducible] noncomputable def ec59007_951_1_2141 :
    Nat :=
  ec59007_951_1_36 ec59007_951_1_2120

@[reducible] noncomputable def ec59007_951_1_2143 :
    Nat :=
  Nat.add ec59007_951_1_1635 ec59007_951_1_1582

@[reducible] noncomputable def ec59007_951_1_2144 :
    Nat :=
  Nat.add ec59007_951_1_1380 ec59007_951_1_1774

@[reducible] noncomputable def ec59007_951_1_2145 :
    Nat :=
  Nat.add ec59007_951_1_1436 ec59007_951_1_1732

@[reducible] noncomputable def ec59007_951_1_2146 :
    Nat :=
  Nat.add ec59007_951_1_1558 ec59007_951_1_1655

@[reducible] noncomputable def ec59007_951_1_2147 :
    Nat :=
  Nat.add ec59007_951_1_1451 ec59007_951_1_1733

@[reducible] noncomputable def ec59007_951_1_2148 :
    Nat :=
  Nat.add ec59007_951_1_1650 ec59007_951_1_1575

@[reducible] noncomputable def ec59007_951_1_2149 :
    Nat :=
  Nat.add ec59007_951_1_1644 ec59007_951_1_1597

@[reducible] noncomputable def ec59007_951_1_2150 :
    Nat :=
  Nat.add ec59007_951_1_1732 ec59007_951_1_1435

@[reducible] noncomputable def ec59007_951_1_2153 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2134

@[reducible] noncomputable def ec59007_951_1_2154 :
    Nat :=
  Nat.add ec59007_951_1_1555 ec59007_951_1_1672

@[reducible] noncomputable def ec59007_951_1_2155 :
    Nat :=
  Nat.add ec59007_951_1_1560 ec59007_951_1_1674

@[reducible] noncomputable def ec59007_951_1_2156 :
    Nat :=
  Nat.add ec59007_951_1_1595 ec59007_951_1_1664

@[reducible] noncomputable def ec59007_951_1_2157 :
    Nat :=
  Nat.add ec59007_951_1_1494 ec59007_951_1_1731

@[reducible] noncomputable def ec59007_951_1_2158 :
    Nat :=
  ec59007_951_1_5 ec59007_951_1_2148

@[reducible] noncomputable def ec59007_951_1_2159 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2149

@[reducible] noncomputable def ec59007_951_1_2160 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3865470173183999998)) ec59007_951_1_2145

@[reducible] noncomputable def ec59007_951_1_2161 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1769471)) ec59007_951_1_2143

@[reducible] noncomputable def ec59007_951_1_2162 :
    Nat :=
  ec59007_951_1_5 ec59007_951_1_2147

@[reducible] noncomputable def ec59007_951_1_2163 :
    Nat :=
  ec59007_951_1_17 ec59007_951_1_2146

@[reducible] noncomputable def ec59007_951_1_2164 :
    Nat :=
  Nat.add ec59007_951_1_1692 ec59007_951_1_1566

@[reducible] noncomputable def ec59007_951_1_2165 :
    Nat :=
  Nat.add ec59007_951_1_1685 ec59007_951_1_1589

@[reducible] noncomputable def ec59007_951_1_2166 :
    Nat :=
  Nat.add ec59007_951_1_1362 ec59007_951_1_1855

@[reducible] noncomputable def ec59007_951_1_2167 :
    Nat :=
  Nat.add ec59007_951_1_1702 ec59007_951_1_1563

@[reducible] noncomputable def ec59007_951_1_2168 :
    Nat :=
  Nat.add ec59007_951_1_1772 ec59007_951_1_1435

@[reducible] noncomputable def ec59007_951_1_2169 :
    Nat :=
  Nat.add ec59007_951_1_1541 ec59007_951_1_1724

@[reducible] noncomputable def ec59007_951_1_2170 :
    Nat :=
  ec59007_951_1_73 ec59007_951_1_2154

@[reducible] noncomputable def ec59007_951_1_2171 :
    Nat :=
  ec59007_951_1_84 ec59007_951_1_2155

@[reducible] noncomputable def ec59007_951_1_2174 :
    Nat :=
  ec59007_951_1_36 ec59007_951_1_2156

@[reducible] noncomputable def ec59007_951_1_2180 :
    Nat :=
  Nat.add ec59007_951_1_1275 ec59007_951_1_1911

@[reducible] noncomputable def ec59007_951_1_2183 :
    Nat :=
  Nat.add ec59007_951_1_1762 ec59007_951_1_1534

@[reducible] noncomputable def ec59007_951_1_2191 :
    Nat :=
  ec59007_951_1_14 ec59007_951_1_2165

@[reducible] noncomputable def ec59007_951_1_2192 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2169

@[reducible] noncomputable def ec59007_951_1_2196 :
    Nat :=
  ec59007_951_1_73 ec59007_951_1_2167

@[reducible] noncomputable def ec59007_951_1_2202 :
    Nat :=
  Nat.add ec59007_951_1_1695 ec59007_951_1_1621

@[reducible] noncomputable def ec59007_951_1_2205 :
    Nat :=
  Nat.add ec59007_951_1_1659 ec59007_951_1_1684

@[reducible] noncomputable def ec59007_951_1_2210 :
    Nat :=
  Nat.add ec59007_951_1_1533 ec59007_951_1_1770

@[reducible] noncomputable def ec59007_951_1_2213 :
    Nat :=
  Nat.add ec59007_951_1_1769 ec59007_951_1_1573

@[reducible] noncomputable def ec59007_951_1_2214 :
    Nat :=
  Nat.add ec59007_951_1_1657 ec59007_951_1_1704

@[reducible] noncomputable def ec59007_951_1_2215 :
    Nat :=
  Nat.add ec59007_951_1_1645 ec59007_951_1_1728

@[reducible] noncomputable def ec59007_951_1_2216 :
    Nat :=
  Nat.add ec59007_951_1_1438 ec59007_951_1_1843

@[reducible] noncomputable def ec59007_951_1_2218 :
    Nat :=
  Nat.add ec59007_951_1_1559 ec59007_951_1_1769

@[reducible] noncomputable def ec59007_951_1_2219 :
    Nat :=
  ec59007_951_1_72 ec59007_951_1_2210

@[reducible] noncomputable def ec59007_951_1_2220 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2202

@[reducible] noncomputable def ec59007_951_1_2221 :
    Nat :=
  Nat.add ec59007_951_1_1833 ec59007_951_1_1539

@[reducible] noncomputable def ec59007_951_1_2222 :
    Nat :=
  Nat.add ec59007_951_1_1678 ec59007_951_1_1689

@[reducible] noncomputable def ec59007_951_1_2223 :
    Nat :=
  Nat.add ec59007_951_1_1376 ec59007_951_1_1909

@[reducible] noncomputable def ec59007_951_1_2224 :
    Nat :=
  Nat.add ec59007_951_1_1569 ec59007_951_1_1812

@[reducible] noncomputable def ec59007_951_1_2226 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3852585664394034978)) ec59007_951_1_2218

@[reducible] noncomputable def ec59007_951_1_2227 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 144179189)) ec59007_951_1_2216

@[reducible] noncomputable def ec59007_951_1_2229 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2214

@[reducible] noncomputable def ec59007_951_1_2230 :
    Nat :=
  Nat.add ec59007_951_1_1778 ec59007_951_1_1643

@[reducible] noncomputable def ec59007_951_1_2236 :
    Nat :=
  Nat.add ec59007_951_1_1862 ec59007_951_1_1479

@[reducible] noncomputable def ec59007_951_1_2238 :
    Nat :=
  ec59007_951_1_51 ec59007_951_1_2223

@[reducible] noncomputable def ec59007_951_1_2240 :
    Nat :=
  Nat.add ec59007_951_1_1603 ec59007_951_1_1835

@[reducible] noncomputable def ec59007_951_1_2241 :
    Nat :=
  Nat.add ec59007_951_1_1747 ec59007_951_1_1673

@[reducible] noncomputable def ec59007_951_1_2242 :
    Nat :=
  Nat.add ec59007_951_1_1845 ec59007_951_1_1573

@[reducible] noncomputable def ec59007_951_1_2243 :
    Nat :=
  Nat.add ec59007_951_1_1931 ec59007_951_1_1382

@[reducible] noncomputable def ec59007_951_1_2244 :
    Nat :=
  Nat.add ec59007_951_1_1735 ec59007_951_1_1700

@[reducible] noncomputable def ec59007_1512_1_175 :
    Nat :=
  ec59007_1512_1_142 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_177 :
    Nat :=
  ec59007_1512_1_132 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_180

@[reducible] noncomputable def ec59007_1512_1_192 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_156

@[reducible] noncomputable def ec59007_1512_1_194 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_180

@[reducible] noncomputable def ec59007_1512_1_195 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_156

@[reducible] noncomputable def ec59007_1512_1_196 :
    Nat → Real :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_137 c)

@[reducible] noncomputable def ec59007_1512_1_197 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_174

@[reducible] noncomputable def ec59007_1512_1_199 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_174

@[reducible] noncomputable def ec59007_1512_1_200 :
    Nat → Real :=
  fun (r : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_139 r)

@[reducible] noncomputable def ec59007_1512_1_201 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_146

@[reducible] noncomputable def ec59007_1512_1_202 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_146

@[reducible] noncomputable def ec59007_1512_1_204 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_153

@[reducible] noncomputable def ec59007_1512_1_205 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_144 d)

@[reducible] noncomputable def ec59007_1512_1_206 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_153

@[reducible] noncomputable def ec59007_1512_1_208 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_164

@[reducible] noncomputable def ec59007_1512_1_210 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_184

@[reducible] noncomputable def ec59007_1512_1_211 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_164

@[reducible] noncomputable def ec59007_1512_1_212 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_184

@[reducible] noncomputable def ec59007_1512_1_216 :
    Nat :=
  ec59007_1512_1_142 ec59007_1512_1_15

@[reducible] noncomputable def ec59007_1512_1_218 :
    Nat :=
  ec59007_1512_1_204 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_221 :
    Nat :=
  ec59007_1512_1_187 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_222 :
    Nat :=
  ec59007_1512_1_192 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_225 :
    Nat :=
  ec59007_1512_1_201 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_227 :
    Nat :=
  ec59007_1512_1_206 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_228 :
    Nat :=
  ec59007_1512_1_135 ec59007_1512_1_48

@[reducible] noncomputable def ec59007_1512_1_229 :
    Nat :=
  ec59007_1512_1_208 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_230 :
    Nat :=
  ec59007_1512_1_121 ec59007_1512_1_34

@[reducible] noncomputable def ec59007_1512_1_232 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_1512_1_150

@[reducible] noncomputable def ec59007_1512_1_235 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_175

@[reducible] noncomputable def ec59007_1512_1_237 :
    Nat :=
  ec59007_1512_1_117 ec59007_1512_1_45

@[reducible] noncomputable def ec59007_1512_1_238 :
    Nat :=
  ec59007_1512_1_211 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_239 :
    Nat :=
  ec59007_1512_1_202 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_241 :
    Nat :=
  ec59007_1512_1_212 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_242 :
    Nat :=
  ec59007_1512_1_134 ec59007_1512_1_45

@[reducible] noncomputable def ec59007_1512_1_244 :
    Nat :=
  ec59007_1512_1_194 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_248 :
    Nat :=
  ec59007_1512_1_195 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_249 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_168

@[reducible] noncomputable def ec59007_1512_1_251 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec59007_1512_1_158

@[reducible] noncomputable def ec59007_1512_1_256 :
    Nat :=
  ec59007_1512_1_199 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_258 :
    Nat :=
  ec59007_1512_1_197 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_259 :
    Nat :=
  ec59007_1512_1_129 ec59007_1512_1_18

@[reducible] noncomputable def ec59007_1512_1_260 :
    Nat :=
  ec59007_1512_1_210 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_261 :
    Nat :=
  ec59007_1512_1_136 ec59007_1512_1_0

@[reducible] noncomputable def ec59007_1512_1_264 :
    Nat :=
  ec59007_1512_1_123 ec59007_1512_1_0

@[reducible] noncomputable def ec59007_1512_1_265 :
    Nat :=
  ec59007_1512_1_128 ec59007_1512_1_18

@[reducible] noncomputable def ec59007_1512_1_266 :
    Nat :=
  ec59007_1512_1_132 ec59007_1512_1_48

@[reducible] noncomputable def ec59007_1512_1_267 :
    Nat :=
  ec59007_1512_1_141 ec59007_1512_1_34

@[reducible] noncomputable def ec59007_1512_1_271 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_250

@[reducible] noncomputable def ec59007_1512_1_275 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_250

@[reducible] noncomputable def ec59007_1512_1_277 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_218

@[reducible] noncomputable def ec59007_1512_1_278 :
    Nat :=
  ec59007_1512_1_274 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_279 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1512_1_266

@[reducible] noncomputable def ec59007_1512_1_280 :
    Nat :=
  ec59007_1512_1_269 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_282 :
    Nat :=
  ec59007_1512_1_187 ec59007_1512_1_20

@[reducible] noncomputable def ec59007_1512_1_285 :
    Nat :=
  Nat.mul (nat_lit 2) ec59007_1512_1_260

@[reducible] noncomputable def ec59007_1512_1_287 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_267

@[reducible] noncomputable def ec59007_1512_1_288 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_1512_1_222

@[reducible] noncomputable def ec59007_1512_1_289 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1512_1_265

@[reducible] noncomputable def ec59007_1512_1_290 :
    Nat :=
  ec59007_1512_1_208 ec59007_1512_1_19

@[reducible] noncomputable def ec59007_1512_1_291 :
    Nat :=
  ec59007_1512_1_206 ec59007_1512_1_9

@[reducible] noncomputable def ec59007_1512_1_292 :
    Nat :=
  ec59007_1512_1_271 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_295 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_1512_1_239

@[reducible] noncomputable def ec59007_1512_1_296 :
    Nat :=
  ec59007_1512_1_199 ec59007_1512_1_25

@[reducible] noncomputable def ec59007_1512_1_297 :
    Nat :=
  Nat.mul (nat_lit 20493) ec59007_1512_1_258

@[reducible] noncomputable def ec59007_1512_1_298 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_242

@[reducible] noncomputable def ec59007_1512_1_302 :
    Nat :=
  ec59007_1512_1_195 ec59007_1512_1_5

@[reducible] noncomputable def ec59007_1512_1_304 :
    Nat :=
  ec59007_1512_1_275 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_305 :
    Nat :=
  ec59007_1512_1_210 ec59007_1512_1_34

@[reducible] noncomputable def ec59007_1512_1_307 :
    Nat :=
  ec59007_1512_1_194 ec59007_1512_1_20

@[reducible] noncomputable def ec59007_1512_1_309 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_1512_1_248

@[reducible] noncomputable def ec59007_1512_1_310 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_259

@[reducible] noncomputable def ec59007_1512_1_313 :
    Nat :=
  ec59007_1512_1_202 ec59007_1512_1_37

@[reducible] noncomputable def ec59007_1512_1_314 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_1512_1_238

@[reducible] noncomputable def ec59007_1512_1_316 :
    Nat :=
  ec59007_1512_1_212 ec59007_1512_1_34

@[reducible] noncomputable def ec59007_1512_1_317 :
    Nat :=
  ec59007_1512_1_197 ec59007_1512_1_25

@[reducible] noncomputable def ec59007_1512_1_321 :
    Nat :=
  ec59007_1512_1_201 ec59007_1512_1_37

@[reducible] noncomputable def ec59007_1512_1_322 :
    Nat :=
  ec59007_1512_1_204 ec59007_1512_1_9

@[reducible] noncomputable def ec59007_1512_1_326 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_1512_1_244

@[reducible] noncomputable def ec59007_1512_1_328 :
    Nat :=
  ec59007_1512_1_211 ec59007_1512_1_19

@[reducible] noncomputable def ec59007_1512_1_329 :
    Nat :=
  Nat.mul (nat_lit 5) ec59007_1512_1_230

@[reducible] noncomputable def ec59007_1512_1_330 :
    Nat :=
  Nat.mul (nat_lit 4) ec59007_1512_1_261

@[reducible] noncomputable def ec59007_1512_1_333 :
    Nat :=
  ec59007_1512_1_192 ec59007_1512_1_5

@[reducible] noncomputable def ec59007_1512_1_334 :
    Nat :=
  Nat.mul (nat_lit 1000) ec59007_1512_1_237

@[reducible] noncomputable def ec59007_1512_1_336 :
    Nat → Nat :=
  Nat.add ec59007_1512_1_277

@[reducible] noncomputable def ec59007_1512_1_337 :
    Nat → Nat :=
  Nat.add ec59007_1512_1_309

@[reducible] noncomputable def ec59007_1512_1_338 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec59007_1512_1_235

@[reducible] noncomputable def ec59007_1512_1_340 :
    Nat → Nat :=
  Nat.add ec59007_1512_1_291

@[reducible] noncomputable def ec59007_1512_1_348 :
    Nat :=
  ec59007_1512_1_206 ec59007_1512_1_93

@[reducible] noncomputable def ec59007_1512_1_349 :
    Nat :=
  ec59007_1512_1_197 ec59007_1512_1_108

@[reducible] noncomputable def ec59007_1512_1_350 :
    Nat :=
  ec59007_1512_1_204 ec59007_1512_1_93

@[reducible] noncomputable def ec59007_1512_1_352 :
    Nat :=
  ec59007_1512_1_335 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_353 :
    Nat :=
  ec59007_1512_1_199 ec59007_1512_1_108

@[reducible] noncomputable def ec59007_1512_1_354 :
    Nat :=
  Nat.mul (nat_lit 439875) ec59007_1512_1_304

@[reducible] noncomputable def ec59007_1512_1_355 :
    Nat → Real :=
  fun (r : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1512_1_133 (ec59007_1512_1_139 r)

@[reducible] noncomputable def ec59007_1512_1_356 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1512_1_321

@[reducible] noncomputable def ec59007_1512_1_357 :
    Nat :=
  ec59007_1512_1_273 ec59007_1512_1_29

@[reducible] noncomputable def ec59007_1512_1_358 :
    Nat :=
  ec59007_1512_1_210 ec59007_1512_1_106

@[reducible] noncomputable def ec59007_1512_1_360 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_292

@[reducible] noncomputable def ec59007_1512_1_361 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_1512_1_299

@[reducible] noncomputable def ec59007_1512_1_362 :
    Nat :=
  ec59007_1512_1_201 ec59007_1512_1_88

@[reducible] noncomputable def ec59007_1512_1_363 :
    Nat :=
  ec59007_1512_1_211 ec59007_1512_1_80

@[reducible] noncomputable def ec59007_1512_1_364 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_1512_1_333

@[reducible] noncomputable def ec59007_1512_1_365 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_322

@[reducible] noncomputable def ec59007_1512_1_366 :
    Nat :=
  Nat.mul (nat_lit 7) ec59007_1512_1_292

@[reducible] noncomputable def ec59007_1512_1_367 :
    Nat :=
  ec59007_1512_1_271 ec59007_1512_1_47

@[reducible] noncomputable def ec59007_1512_1_368 :
    Nat :=
  ec59007_1512_1_202 ec59007_1512_1_88

@[reducible] noncomputable def ec59007_1512_1_369 :
    Nat :=
  ec59007_1512_1_187 ec59007_1512_1_86

@[reducible] noncomputable def ec59007_1512_1_372 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1512_1_282

@[reducible] noncomputable def ec59007_1512_1_373 :
    Nat :=
  ec59007_1512_1_194 ec59007_1512_1_86

@[reducible] noncomputable def ec59007_1512_1_374 :
    Nat :=
  ec59007_1512_1_270 ec59007_1512_1_42

@[reducible] noncomputable def ec59007_1512_1_375 :
    Nat :=
  ec59007_1512_1_275 ec59007_1512_1_47

@[reducible] noncomputable def ec59007_1512_1_376 :
    Nat :=
  ec59007_1512_1_192 ec59007_1512_1_70

@[reducible] noncomputable def ec59007_1512_1_377 :
    Nat :=
  ec59007_1512_1_339 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_379 :
    Nat :=
  ec59007_1512_1_212 ec59007_1512_1_106

@[reducible] noncomputable def ec59007_1512_1_381 :
    Nat :=
  Nat.mul (nat_lit 594) ec59007_1512_1_313

@[reducible] noncomputable def ec59007_1512_1_383 :
    Nat :=
  ec59007_1512_1_208 ec59007_1512_1_80

@[reducible] noncomputable def ec59007_1512_1_384 :
    Nat :=
  ec59007_1512_1_195 ec59007_1512_1_70

@[reducible] noncomputable def ec59007_1512_1_392 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec59007_1512_1_298

@[reducible] noncomputable def ec59007_1512_1_394 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec59007_1512_1_310

@[reducible] noncomputable def ec59007_1512_1_395 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec59007_1512_1_287

@[reducible] noncomputable def ec59007_1512_1_396 :
    Nat → Nat :=
  Nat.add ec59007_1512_1_365

@[reducible] noncomputable def ec59007_1512_1_398 :
    Nat :=
  ec59007_1512_1_335 ec59007_1512_1_6

@[reducible] noncomputable def ec59007_1512_1_399 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_1512_1_383

@[reducible] noncomputable def ec59007_1512_1_400 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_350

@[reducible] noncomputable def ec59007_1512_1_401 :
    Nat :=
  ec59007_1512_1_271 ec59007_1512_1_71

@[reducible] noncomputable def ec59007_1512_1_402 :
    Nat :=
  ec59007_1512_1_269 ec59007_1512_1_97

@[reducible] noncomputable def ec59007_1512_1_403 :
    Nat :=
  ec59007_1512_1_275 ec59007_1512_1_71

@[reducible] noncomputable def ec59007_1512_1_404 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_1512_1_362

@[reducible] noncomputable def ec59007_1512_1_411 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1512_1_363

@[reducible] noncomputable def ec59007_1512_1_412 :
    Nat :=
  ec59007_1512_1_273 ec59007_1512_1_110

@[reducible] noncomputable def ec59007_1512_1_413 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_1512_1_349

@[reducible] noncomputable def ec59007_1512_1_415 :
    Nat :=
  Nat.add ec59007_1512_1_375 (nat_lit 0)

@[reducible] noncomputable def ec59007_1512_1_417 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_1512_1_376

@[reducible] noncomputable def ec59007_1512_1_418 :
    Nat :=
  Nat.mul (nat_lit 12800) ec59007_1512_1_353

@[reducible] noncomputable def ec59007_1512_1_422 :
    Nat → Nat :=
  Nat.add ec59007_1512_1_400

@[reducible] noncomputable def ec59007_1512_1_425 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4370077)) ec59007_1512_1_360

@[reducible] noncomputable def ec59007_1512_1_430 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1512_1_402

@[reducible] noncomputable def ec59007_1512_1_432 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_1512_1_403

@[reducible] noncomputable def ec59007_1512_1_436 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_1512_1_401

@[reducible] noncomputable def ec59007_1512_1_438 :
    Nat :=
  ec59007_1512_1_339 ec59007_1512_1_84

@[reducible] noncomputable def ec59007_1512_1_441 :
    Nat :=
  ec59007_1512_1_271 ec59007_1512_1_182

@[reducible] noncomputable def ec59007_1512_1_450 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec59007_1512_1_415

@[reducible] noncomputable def ec59007_1512_1_455 :
    Nat :=
  Nat.add ec59007_1512_1_148 ec59007_1512_1_330

@[reducible] noncomputable def ec59007_1512_1_456 :
    Nat :=
  ec59007_1512_1_335 ec59007_1512_1_151

@[reducible] noncomputable def ec59007_1512_1_458 :
    Nat :=
  Nat.add ec59007_1512_1_289 ec59007_1512_1_160

@[reducible] noncomputable def ec59007_1512_1_460 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_1512_1_441

@[reducible] noncomputable def ec59007_1512_1_466 :
    Nat :=
  Nat.add ec59007_1512_1_334 ec59007_1512_1_173

@[reducible] noncomputable def ec59007_1512_1_474 :
    Nat :=
  Nat.add ec59007_1512_1_251 ec59007_1512_1_216

@[reducible] noncomputable def ec59007_1512_1_476 :
    Nat :=
  Nat.add ec59007_1512_1_329 ec59007_1512_1_172

@[reducible] noncomputable def ec59007_1512_1_485 :
    Nat :=
  Nat.mul (nat_lit 4) ec59007_1512_1_456

@[reducible] noncomputable def ec59007_1512_1_491 :
    Nat :=
  Nat.add ec59007_1512_1_316 ec59007_1512_1_241

@[reducible] noncomputable def ec59007_1512_1_499 :
    Nat :=
  ec59007_1512_1_340 ec59007_1512_1_227

@[reducible] noncomputable def ec59007_1512_1_505 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec59007_1512_1_488

@[reducible] noncomputable def ec59007_1512_1_506 :
    Nat :=
  Nat.add ec59007_1512_1_227 ec59007_1512_1_348

@[reducible] noncomputable def ec59007_1512_1_508 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec59007_1512_1_488

@[reducible] noncomputable def ec59007_1512_1_517 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1512_1_488

@[reducible] noncomputable def ec59007_1512_1_519 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1512_1_488

@[reducible] noncomputable def ec59007_1512_1_536 :
    Nat :=
  Nat.add ec59007_1512_1_357 ec59007_1512_1_278

@[reducible] noncomputable def ec59007_1512_1_539 :
    Nat :=
  Nat.add ec59007_1512_1_326 ec59007_1512_1_372

@[reducible] noncomputable def ec59007_1512_1_541 :
    Nat :=
  Nat.add ec59007_1512_1_295 ec59007_1512_1_356

@[reducible] noncomputable def ec59007_1512_1_542 :
    Nat :=
  Nat.add ec59007_1512_1_307 ec59007_1512_1_369

@[reducible] noncomputable def ec59007_1512_1_546 :
    Nat :=
  Nat.add ec59007_1512_1_302 ec59007_1512_1_376

@[reducible] noncomputable def ec59007_1512_1_548 :
    Nat :=
  ec59007_1512_1_340 ec59007_1512_1_348

@[reducible] noncomputable def ec59007_1512_1_549 :
    Nat :=
  ec59007_1512_1_337 ec59007_1512_1_364

@[reducible] noncomputable def ec59007_1512_1_550 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ ec59007_1512_1_470 r (ec59007_1512_1_137 c)

@[reducible] noncomputable def ec59007_1512_1_551 :
    Nat :=
  Nat.add ec59007_1512_1_285 ec59007_1512_1_379

@[reducible] noncomputable def ec59007_1512_1_552 :
    Nat :=
  Nat.add ec59007_1512_1_384 ec59007_1512_1_333

@[reducible] noncomputable def ec59007_1512_1_563 :
    Nat :=
  Nat.add ec59007_1512_1_413 ec59007_1512_1_296

@[reducible] noncomputable def ec59007_1512_1_565 :
    Nat :=
  Nat.add ec59007_1512_1_314 ec59007_1512_1_399

@[reducible] noncomputable def ec59007_1512_1_566 :
    Nat :=
  ec59007_1512_1_337 ec59007_1512_1_417

@[reducible] noncomputable def ec59007_1512_1_567 :
    Nat :=
  Nat.add ec59007_1512_1_297 ec59007_1512_1_418

@[reducible] noncomputable def ec59007_1512_1_568 :
    Nat :=
  Nat.add ec59007_1512_1_411 ec59007_1512_1_290

@[reducible] noncomputable def ec59007_1512_1_576 :
    Nat :=
  ec59007_1512_1_38 ec59007_1512_1_546

@[reducible] noncomputable def ec59007_1512_1_577 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec59007_1512_1_541

@[reducible] noncomputable def ec59007_1512_1_579 :
    Nat :=
  ec59007_1512_1_38 ec59007_1512_1_552

@[reducible] noncomputable def ec59007_1512_1_580 :
    Nat :=
  ec59007_1512_1_3 ec59007_1512_1_542

@[reducible] noncomputable def ec59007_1512_1_584 :
    Nat :=
  Nat.add ec59007_1512_1_249 ec59007_1512_1_455

@[reducible] noncomputable def ec59007_1512_1_592 :
    Nat :=
  Nat.add ec59007_1512_1_398 ec59007_1512_1_377

@[reducible] noncomputable def ec59007_1512_1_594 :
    Nat :=
  Nat.add ec59007_1512_1_381 ec59007_1512_1_404

@[reducible] noncomputable def ec59007_1512_1_597 :
    Nat :=
  ec59007_1512_1_30 ec59007_1512_1_567

@[reducible] noncomputable def ec59007_1512_1_598 :
    Nat :=
  ec59007_1512_1_43 ec59007_1512_1_563

@[reducible] noncomputable def ec59007_1512_1_599 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec59007_1512_1_565

@[reducible] noncomputable def ec59007_1512_1_600 :
    Nat :=
  ec59007_1512_1_38 ec59007_1512_1_568

@[reducible] noncomputable def ec59007_1512_1_612 :
    Nat :=
  Nat.add ec59007_1512_1_361 ec59007_1512_1_430

@[reducible] noncomputable def ec59007_1512_1_614 :
    Nat :=
  Nat.add ec59007_1512_1_432 ec59007_1512_1_366

@[reducible] noncomputable def ec59007_1512_1_617 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_185 d) ec59007_1512_1_511

@[reducible] noncomputable def ec59007_1512_1_618 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1512_1_191 ec59007_1512_1_505

@[reducible] noncomputable def ec59007_1512_1_619 :
    Nat :=
  ec59007_1512_1_3 ec59007_1512_1_594

@[reducible] noncomputable def ec59007_1512_1_631 :
    Nat :=
  Nat.add ec59007_1512_1_354 ec59007_1512_1_460

@[reducible] noncomputable def ec59007_1512_1_634 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec59007_1512_1_614

@[reducible] noncomputable def ec59007_1512_1_635 :
    Nat :=
  ec59007_1512_1_43 ec59007_1512_1_612

@[reducible] noncomputable def ec59007_1512_1_637 :
    Nat :=
  Nat.add ec59007_1512_1_548 ec59007_1512_1_218

@[reducible] noncomputable def ec59007_1512_1_645 :
    Nat :=
  Nat.add ec59007_1512_1_358 ec59007_1512_1_491

@[reducible] noncomputable def ec59007_1512_1_646 :
    Nat :=
  Nat.add ec59007_1512_1_506 ec59007_1512_1_322

@[reducible] noncomputable def ec59007_1512_1_652 :
    Nat :=
  Nat.add ec59007_1512_1_499 ec59007_1512_1_350

@[reducible] noncomputable def ec59007_1512_1_655 :
    Nat :=
  ec59007_1512_1_30 ec59007_1512_1_631

@[reducible] noncomputable def ec59007_1512_1_671 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_609 r c (ec59007_1512_1_144 d)

@[reducible] noncomputable def ec59007_1512_1_676 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec59007_1512_1_645

@[reducible] noncomputable def ec59007_1512_1_694 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1512_1_679

@[reducible] noncomputable def ec59007_1512_1_737 :
    Nat → Real :=
  fun (r : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_479 r) ec59007_1512_1_511

@[reducible] noncomputable def ec59007_1512_1_757 :
    Nat :=
  ec59007_1512_1_336 ec59007_1512_1_652

@[reducible] noncomputable def ec59007_1512_1_780 :
    Nat :=
  ec59007_1512_1_422 ec59007_1512_1_646

@[reducible] noncomputable def ec59007_1512_1_781 :
    Nat :=
  ec59007_1512_1_422 ec59007_1512_1_637

@[reducible] noncomputable def ec59007_1512_1_792 :
    Nat :=
  Nat.add ec59007_1512_1_450 ec59007_1512_1_634

@[reducible] noncomputable def ec59007_1512_1_798 :
    Nat :=
  Nat.add ec59007_1512_1_655 ec59007_1512_1_425

@[reducible] noncomputable def ec59007_1512_1_909 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_79

@[reducible] noncomputable def ec59007_1512_1_924 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_1512_1_909

@[reducible] noncomputable def ec59007_1512_1_939 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_312

@[reducible] noncomputable def ec59007_1512_1_962 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_312

@[reducible] noncomputable def ec59007_1512_1_1731 :
    Nat :=
  ec59007_1512_1_31 ec59007_1512_1_1714

@[reducible] noncomputable def ec59007_1512_1_1732 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1711

@[reducible] noncomputable def ec59007_1512_1_1733 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1713

@[reducible] noncomputable def ec59007_1512_1_1734 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1715

@[reducible] noncomputable def ec59007_1512_1_1735 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1716

@[reducible] noncomputable def ec59007_1512_1_1736 :
    Nat :=
  Nat.add ec59007_1512_1_1087 ec59007_1512_1_1446

@[reducible] noncomputable def ec59007_1512_1_1737 :
    Nat :=
  Nat.add ec59007_1512_1_1381 ec59007_1512_1_1197

@[reducible] noncomputable def ec59007_1512_1_1738 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1728

@[reducible] noncomputable def ec59007_1512_1_1739 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1724

@[reducible] noncomputable def ec59007_1512_1_1740 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1729

@[reducible] noncomputable def ec59007_1512_1_1741 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1726

@[reducible] noncomputable def ec59007_1512_1_1742 :
    Nat :=
  ec59007_1512_1_28 ec59007_1512_1_1723

@[reducible] noncomputable def ec59007_1512_1_1743 :
    Nat :=
  Nat.add ec59007_1512_1_1263 ec59007_1512_1_1334

@[reducible] noncomputable def ec59007_1512_1_1744 :
    Nat :=
  Nat.add ec59007_1512_1_1253 ec59007_1512_1_1341

@[reducible] noncomputable def ec59007_1512_1_1745 :
    Nat :=
  Nat.add ec59007_1512_1_1328 ec59007_1512_1_1283

@[reducible] noncomputable def ec59007_1512_1_1746 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_380) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_380 (ec59007_1512_1_533 p) (ec59007_1512_1_1580 p r c)

@[reducible] noncomputable def ec59007_1512_1_1747 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1737

@[reducible] noncomputable def ec59007_1512_1_1748 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1736

@[reducible] noncomputable def ec59007_1512_1_1749 :
    Nat :=
  Nat.add ec59007_1512_1_1182 ec59007_1512_1_1405

@[reducible] noncomputable def ec59007_1512_1_1750 :
    Nat :=
  Nat.add ec59007_1512_1_1183 ec59007_1512_1_1412

@[reducible] noncomputable def ec59007_1512_1_1751 :
    Nat :=
  Nat.add ec59007_1512_1_1354 ec59007_1512_1_1248

@[reducible] noncomputable def ec59007_1512_1_1752 :
    Nat :=
  Nat.add ec59007_1512_1_1353 ec59007_1512_1_1249

@[reducible] noncomputable def ec59007_1512_1_1753 :
    Nat :=
  Nat.add ec59007_1512_1_1349 ec59007_1512_1_1254

@[reducible] noncomputable def ec59007_1512_1_1754 :
    Nat :=
  Nat.add ec59007_1512_1_1307 ec59007_1512_1_1317

@[reducible] noncomputable def ec59007_1512_1_1755 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1745

@[reducible] noncomputable def ec59007_1512_1_1756 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1744

@[reducible] noncomputable def ec59007_1512_1_1757 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1743

@[reducible] noncomputable def ec59007_1512_1_1758 :
    Nat :=
  Nat.add ec59007_1512_1_1293 ec59007_1512_1_1356

@[reducible] noncomputable def ec59007_1512_1_1759 :
    Nat :=
  Nat.add ec59007_1512_1_1344 ec59007_1512_1_1314

@[reducible] noncomputable def ec59007_1512_1_1761 :
    Nat :=
  Nat.add ec59007_1512_1_1342 ec59007_1512_1_1306

@[reducible] noncomputable def ec59007_1512_1_1762 :
    Nat :=
  Nat.add ec59007_1512_1_1188 ec59007_1512_1_1408

@[reducible] noncomputable def ec59007_1512_1_1763 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1750

@[reducible] noncomputable def ec59007_1512_1_1764 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1751

@[reducible] noncomputable def ec59007_1512_1_1765 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1752

@[reducible] noncomputable def ec59007_1512_1_1767 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1749

@[reducible] noncomputable def ec59007_1512_1_1768 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1753

@[reducible] noncomputable def ec59007_1512_1_1769 :
    Nat :=
  Nat.add ec59007_1512_1_1359 ec59007_1512_1_1287

@[reducible] noncomputable def ec59007_1512_1_1770 :
    Nat :=
  Nat.add ec59007_1512_1_1329 ec59007_1512_1_1338

@[reducible] noncomputable def ec59007_1512_1_1771 :
    Nat :=
  Nat.add ec59007_1512_1_1318 ec59007_1512_1_1332

@[reducible] noncomputable def ec59007_1512_1_1772 :
    Nat :=
  ec59007_1512_1_28 ec59007_1512_1_1761

@[reducible] noncomputable def ec59007_1512_1_1773 :
    Nat :=
  ec59007_1512_1_44 ec59007_1512_1_1759

@[reducible] noncomputable def ec59007_1512_1_1774 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1762

@[reducible] noncomputable def ec59007_1512_1_1775 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1758

@[reducible] noncomputable def ec59007_1512_1_1776 :
    Nat :=
  Nat.add ec59007_1512_1_1252 ec59007_1512_1_1388

@[reducible] noncomputable def ec59007_1512_1_1777 :
    Nat :=
  Nat.add ec59007_1512_1_1141 ec59007_1512_1_1455

@[reducible] noncomputable def ec59007_1512_1_1778 :
    Nat :=
  Nat.add ec59007_1512_1_1151 ec59007_1512_1_1457

@[reducible] noncomputable def ec59007_1512_1_1779 :
    Nat :=
  Nat.add ec59007_1512_1_1266 ec59007_1512_1_1390

@[reducible] noncomputable def ec59007_1512_1_1780 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1769

@[reducible] noncomputable def ec59007_1512_1_1781 :
    Nat :=
  Nat.add ec59007_1512_1_1018 ec59007_1512_1_1512

@[reducible] noncomputable def ec59007_1512_1_1782 :
    Nat :=
  Nat.add ec59007_1512_1_1335 ec59007_1512_1_1355

@[reducible] noncomputable def ec59007_1512_1_1783 :
    Nat :=
  Nat.add ec59007_1512_1_1012 ec59007_1512_1_1514

@[reducible] noncomputable def ec59007_1512_1_1784 :
    Nat :=
  Nat.add ec59007_1512_1_1315 ec59007_1512_1_1375

@[reducible] noncomputable def ec59007_1512_1_1785 :
    Nat :=
  Nat.add ec59007_1512_1_1167 ec59007_1512_1_1460

@[reducible] noncomputable def ec59007_1512_1_1786 :
    Nat :=
  Nat.add ec59007_1512_1_1313 ec59007_1512_1_1379

@[reducible] noncomputable def ec59007_1512_1_1787 :
    Nat :=
  Nat.add ec59007_1512_1_1399 ec59007_1512_1_1251

@[reducible] noncomputable def ec59007_1512_1_1788 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1779

@[reducible] noncomputable def ec59007_1512_1_1789 :
    Nat :=
  ec59007_1512_1_41 ec59007_1512_1_1778

@[reducible] noncomputable def ec59007_1512_1_1790 :
    Nat :=
  ec59007_1512_1_1 ec59007_1512_1_1777

@[reducible] noncomputable def ec59007_1512_1_1791 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1776

@[reducible] noncomputable def ec59007_1512_1_1792 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_378) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_378 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1570 p r)

@[reducible] noncomputable def ec59007_1512_1_1793 :
    Nat :=
  Nat.add ec59007_1512_1_1360 ec59007_1512_1_1343

@[reducible] noncomputable def ec59007_1512_1_1794 :
    Nat :=
  Nat.add ec59007_1512_1_1286 ec59007_1512_1_1398

@[reducible] noncomputable def ec59007_1512_1_1795 :
    Nat :=
  ec59007_1512_1_41 ec59007_1512_1_1785

@[reducible] noncomputable def ec59007_1512_1_1796 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1786

@[reducible] noncomputable def ec59007_1512_1_1797 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1784

@[reducible] noncomputable def ec59007_1512_1_1798 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1787

@[reducible] noncomputable def ec59007_1512_1_1800 :
    Nat :=
  Nat.add ec59007_1512_1_1100 ec59007_1512_1_1490

@[reducible] noncomputable def ec59007_1512_1_1801 :
    Nat :=
  Nat.add ec59007_1512_1_1326 ec59007_1512_1_1386

@[reducible] noncomputable def ec59007_1512_1_1802 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1794

@[reducible] noncomputable def ec59007_1512_1_1803 :
    Nat :=
  ec59007_1512_1_44 ec59007_1512_1_1793

@[reducible] noncomputable def ec59007_1512_1_1804 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_351) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_410 (ec59007_1512_1_822 p) (ec59007_1512_1_1538 p d)

@[reducible] noncomputable def ec59007_1512_1_1805 :
    Nat :=
  Nat.add ec59007_1512_1_1492 ec59007_1512_1_1102

@[reducible] noncomputable def ec59007_1512_1_1806 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1800

@[reducible] noncomputable def ec59007_1512_1_1807 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1801

@[reducible] noncomputable def ec59007_1512_1_1808 :
    Nat :=
  Nat.add ec59007_1512_1_1498 ec59007_1512_1_1127

@[reducible] noncomputable def ec59007_1512_1_1809 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1805

@[reducible] noncomputable def ec59007_1512_1_1810 :
    Nat :=
  Nat.add ec59007_1512_1_1135 ec59007_1512_1_1495

@[reducible] noncomputable def ec59007_1512_1_1811 :
    Nat :=
  Nat.add ec59007_1512_1_1383 ec59007_1512_1_1365

@[reducible] noncomputable def ec59007_1512_1_1812 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1808

@[reducible] noncomputable def ec59007_1512_1_1814 :
    Nat :=
  Nat.add ec59007_1512_1_1371 ec59007_1512_1_1387

@[reducible] noncomputable def ec59007_1512_1_1815 :
    Nat :=
  Nat.add ec59007_1512_1_1378 ec59007_1512_1_1384

@[reducible] noncomputable def ec59007_1512_1_1816 :
    Nat :=
  Nat.add ec59007_1512_1_1510 ec59007_1512_1_1139

@[reducible] noncomputable def ec59007_1512_1_1817 :
    Nat :=
  Nat.add ec59007_1512_1_1041 ec59007_1512_1_1532

@[reducible] noncomputable def ec59007_1512_1_1818 :
    Nat :=
  ec59007_1512_1_3 ec59007_1512_1_1810

@[reducible] noncomputable def ec59007_1512_1_1819 :
    Nat :=
  ec59007_1512_1_28 ec59007_1512_1_1811

@[reducible] noncomputable def ec59007_1512_1_1820 :
    Nat :=
  Nat.add ec59007_1512_1_939 ec59007_1512_1_1571

@[reducible] noncomputable def ec59007_1512_1_1821 :
    Nat :=
  Nat.add ec59007_1512_1_1415 ec59007_1512_1_1358

@[reducible] noncomputable def ec59007_1512_1_1822 :
    Nat :=
  Nat.add ec59007_1512_1_1150 ec59007_1512_1_1506

@[reducible] noncomputable def ec59007_1512_1_1823 :
    Nat :=
  Nat.add ec59007_1512_1_1416 ec59007_1512_1_1350

@[reducible] noncomputable def ec59007_1512_1_1824 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1816

@[reducible] noncomputable def ec59007_1512_1_1825 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199)) ec59007_1512_1_1817

@[reducible] noncomputable def ec59007_1512_1_1826 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_370) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_370 (ec59007_1512_1_620 r c) (ec59007_1512_1_1650 p r c)

@[reducible] noncomputable def ec59007_1512_1_1827 :
    Nat :=
  Nat.add ec59007_1512_1_1418 ec59007_1512_1_1368

@[reducible] noncomputable def ec59007_1512_1_1828 :
    Nat :=
  Nat.add ec59007_1512_1_1385 ec59007_1512_1_1400

@[reducible] noncomputable def ec59007_1512_1_1829 :
    Nat :=
  Nat.add ec59007_1512_1_1297 ec59007_1512_1_1471

@[reducible] noncomputable def ec59007_1512_1_1830 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_347) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_347 (ec59007_1512_1_452 p c) (ec59007_1512_1_1707 p)

@[reducible] noncomputable def ec59007_1512_1_1831 :
    Nat :=
  ec59007_1512_1_3 ec59007_1512_1_1822

@[reducible] noncomputable def ec59007_1512_1_1832 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1823

@[reducible] noncomputable def ec59007_1512_1_1833 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1820

@[reducible] noncomputable def ec59007_1512_1_1834 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1821

@[reducible] noncomputable def ec59007_1512_1_1835 :
    Nat :=
  Nat.add ec59007_1512_1_1095 ec59007_1512_1_1540

@[reducible] noncomputable def ec59007_1512_1_1836 :
    Nat :=
  Nat.add ec59007_1512_1_1401 ec59007_1512_1_1389

@[reducible] noncomputable def ec59007_1512_1_1837 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1827

@[reducible] noncomputable def ec59007_1512_1_1839 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1835

@[reducible] noncomputable def ec59007_1512_1_1840 :
    Nat :=
  ec59007_1512_1_4 ec59007_1512_1_1836

@[reducible] noncomputable def ec59007_1512_1_1841 :
    Nat :=
  Nat.add ec59007_1512_1_1109 ec59007_1512_1_1547

@[reducible] noncomputable def ec59007_1512_1_1842 :
    Nat :=
  Nat.add ec59007_1512_1_1321 ec59007_1512_1_1478

@[reducible] noncomputable def ec59007_1512_1_1843 :
    Nat :=
  Nat.add ec59007_1512_1_1120 ec59007_1512_1_1552

@[reducible] noncomputable def ec59007_1512_1_1844 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1841

@[reducible] noncomputable def ec59007_1512_1_1845 :
    Nat :=
  Nat.add ec59007_1512_1_1330 ec59007_1512_1_1485

@[reducible] noncomputable def ec59007_1512_1_1847 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1843

@[reducible] noncomputable def ec59007_1512_1_1849 :
    Nat :=
  ec59007_1512_1_33 ec59007_1512_1_1845

@[reducible] noncomputable def ec59007_1512_1_1850 :
    Nat :=
  Nat.add ec59007_1512_1_1351 ec59007_1512_1_1487

@[reducible] noncomputable def ec59007_1512_1_1851 :
    Nat :=
  Nat.add ec59007_1512_1_1440 ec59007_1512_1_1424

@[reducible] noncomputable def ec59007_1512_1_1852 :
    Nat :=
  Nat.add ec59007_1512_1_1443 ec59007_1512_1_1426

@[reducible] noncomputable def ec59007_1512_1_1853 :
    Nat :=
  Nat.add ec59007_1512_1_1450 ec59007_1512_1_1425

@[reducible] noncomputable def ec59007_1512_1_1854 :
    Nat :=
  ec59007_1512_1_33 ec59007_1512_1_1850

@[reducible] noncomputable def ec59007_1512_1_1855 :
    Nat :=
  ec59007_1512_1_28 ec59007_1512_1_1851

@[reducible] noncomputable def ec59007_1512_1_1856 :
    Nat :=
  ec59007_1512_1_28 ec59007_1512_1_1852

@[reducible] noncomputable def ec59007_1512_1_1857 :
    Nat :=
  ec59007_1512_1_28 ec59007_1512_1_1853

@[reducible] noncomputable def ec59007_1512_1_1858 :
    Nat :=
  Nat.add ec59007_1512_1_1374 ec59007_1512_1_1494

@[reducible] noncomputable def ec59007_1512_1_1859 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_439 (ec59007_1512_1_822 p) (ec59007_1512_1_1648 p d)

@[reducible] noncomputable def ec59007_1512_1_1860 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_414) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_414 (ec59007_1512_1_196 c) (ec59007_1512_1_1830 p c)

@[reducible] noncomputable def ec59007_1512_1_1861 :
    Nat :=
  Nat.add ec59007_1512_1_1468 ec59007_1512_1_1441

@[reducible] noncomputable def ec59007_1512_1_1862 :
    Nat :=
  Nat.add ec59007_1512_1_1470 ec59007_1512_1_1452

@[reducible] noncomputable def ec59007_1512_1_1863 :
    Nat :=
  Nat.add ec59007_1512_1_1473 ec59007_1512_1_1451

@[reducible] noncomputable def ec59007_1512_1_1864 :
    Nat :=
  Nat.add ec59007_1512_1_1032 ec59007_1512_1_1640

@[reducible] noncomputable def ec59007_1512_1_1865 :
    Nat :=
  Nat.add ec59007_1512_1_1603 ec59007_1512_1_1133

@[reducible] noncomputable def ec59007_1512_1_1866 :
    Nat :=
  Nat.add ec59007_1512_1_1601 ec59007_1512_1_1136

@[reducible] noncomputable def ec59007_1512_1_1867 :
    Nat :=
  ec59007_1512_1_4 ec59007_1512_1_1862

@[reducible] noncomputable def ec59007_1512_1_1868 :
    Nat :=
  ec59007_1512_1_24 ec59007_1512_1_1861

@[reducible] noncomputable def ec59007_1512_1_1869 :
    Nat :=
  ec59007_1512_1_24 ec59007_1512_1_1863

@[reducible] noncomputable def ec59007_1512_1_1870 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1864

@[reducible] noncomputable def ec59007_1512_1_1871 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1865

@[reducible] noncomputable def ec59007_1512_1_1872 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1866

@[reducible] noncomputable def ec59007_1512_1_1873 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_439 (ec59007_1512_1_547 p) (ec59007_1512_1_1804 p d)

@[reducible] noncomputable def ec59007_1512_1_1874 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_405) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_405 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1746 p r c)

@[reducible] noncomputable def ec59007_1512_1_1876 :
    Nat :=
  Nat.add ec59007_1512_1_1394 ec59007_1512_1_1519

@[reducible] noncomputable def ec59007_1512_1_1877 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_406) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_406 (ec59007_1512_1_620 r c) (ec59007_1512_1_1792 p r c)

@[reducible] noncomputable def ec59007_1512_1_1878 :
    Nat :=
  ec59007_1512_1_22 ec59007_1512_1_1876

@[reducible] noncomputable def ec59007_1512_1_1879 :
    Nat :=
  Nat.add ec59007_1512_1_1411 ec59007_1512_1_1521

@[reducible] noncomputable def ec59007_1512_1_1881 :
    Nat :=
  Nat.add ec59007_1512_1_1402 ec59007_1512_1_1527

@[reducible] noncomputable def ec59007_1512_1_1882 :
    Nat :=
  Nat.add ec59007_1512_1_1053 ec59007_1512_1_1688

@[reducible] noncomputable def ec59007_1512_1_1883 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1879

@[reducible] noncomputable def ec59007_1512_1_1884 :
    Nat :=
  Nat.add ec59007_1512_1_1406 ec59007_1512_1_1531

@[reducible] noncomputable def ec59007_1512_1_1885 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1881

@[reducible] noncomputable def ec59007_1512_1_1886 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 149)) ec59007_1512_1_1882

@[reducible] noncomputable def ec59007_1512_1_1887 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1884

@[reducible] noncomputable def ec59007_1512_1_1888 :
    Nat :=
  Nat.add ec59007_1512_1_1070 ec59007_1512_1_1700

@[reducible] noncomputable def ec59007_1512_1_1889 :
    Nat :=
  Nat.add ec59007_1512_1_1730 ec59007_1512_1_1014

@[reducible] noncomputable def ec59007_1512_1_1890 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1888

@[reducible] noncomputable def ec59007_1512_1_1891 :
    Nat :=
  Nat.add ec59007_1512_1_1092 ec59007_1512_1_1712

@[reducible] noncomputable def ec59007_1512_1_1892 :
    Nat :=
  Nat.add ec59007_1512_1_1663 ec59007_1512_1_1189

@[reducible] noncomputable def ec59007_1512_1_1893 :
    Nat :=
  Nat.add ec59007_1512_1_1667 ec59007_1512_1_1192

@[reducible] noncomputable def ec59007_1512_1_1894 :
    Nat :=
  Nat.add ec59007_1512_1_1428 ec59007_1512_1_1550

@[reducible] noncomputable def ec59007_1512_1_1895 :
    Nat :=
  Nat.add ec59007_1512_1_1436 ec59007_1512_1_1548

@[reducible] noncomputable def ec59007_1512_1_1896 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1891

@[reducible] noncomputable def ec59007_1512_1_1897 :
    Nat :=
  Nat.add ec59007_1512_1_1432 ec59007_1512_1_1559

@[reducible] noncomputable def ec59007_1512_1_1898 :
    Nat :=
  Nat.add ec59007_1512_1_1103 ec59007_1512_1_1727

@[reducible] noncomputable def ec59007_1512_1_1899 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1893

@[reducible] noncomputable def ec59007_1512_1_1900 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1892

@[reducible] noncomputable def ec59007_1512_1_1901 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1898

@[reducible] noncomputable def ec59007_1512_1_1902 :
    Nat :=
  Nat.add ec59007_1512_1_1681 ec59007_1512_1_1219

@[reducible] noncomputable def ec59007_1512_1_1906 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1902

@[reducible] noncomputable def ec59007_1512_1_1907 :
    Nat :=
  Nat.add ec59007_1512_1_1459 ec59007_1512_1_1568

@[reducible] noncomputable def ec59007_1512_1_1909 :
    Nat :=
  Nat.add ec59007_1512_1_1463 ec59007_1512_1_1567

@[reducible] noncomputable def ec59007_1512_1_1910 :
    Nat :=
  Nat.add ec59007_1512_1_1464 ec59007_1512_1_1573

@[reducible] noncomputable def ec59007_1512_1_1911 :
    Nat :=
  ec59007_1512_1_22 ec59007_1512_1_1909

@[reducible] noncomputable def ec59007_1512_1_1912 :
    Nat :=
  ec59007_1512_1_13 ec59007_1512_1_1907

@[reducible] noncomputable def ec59007_1512_1_1913 :
    Nat :=
  ec59007_1512_1_13 ec59007_1512_1_1910

@[reducible] noncomputable def ec59007_1512_1_1914 :
    Nat :=
  Nat.add ec59007_1512_1_1453 ec59007_1512_1_1585

@[reducible] noncomputable def ec59007_1512_1_1916 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_448) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_448 (ec59007_1512_1_547 p) (ec59007_1512_1_1860 p c)

@[reducible] noncomputable def ec59007_1512_1_1917 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_434) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_463 (ec59007_1512_1_547 p) (ec59007_1512_1_1859 p d)

@[reducible] noncomputable def ec59007_1512_1_1918 :
    Nat :=
  Nat.add ec59007_1512_1_1237 ec59007_1512_1_1717

@[reducible] noncomputable def ec59007_1512_1_1919 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_434) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_463 (ec59007_1512_1_502 p) (ec59007_1512_1_1873 p d)

@[reducible] noncomputable def ec59007_1512_1_1920 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_408) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_408 (ec59007_1512_1_822 p) (ec59007_1512_1_1826 p r c)

@[reducible] noncomputable def ec59007_1512_1_1921 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1918

@[reducible] noncomputable def ec59007_1512_1_1922 :
    Nat :=
  Nat.add ec59007_1512_1_1517 ec59007_1512_1_1545

@[reducible] noncomputable def ec59007_1512_1_1923 :
    Nat :=
  Nat.add ec59007_1512_1_1516 ec59007_1512_1_1555

@[reducible] noncomputable def ec59007_1512_1_1925 :
    Nat :=
  Nat.add ec59007_1512_1_1475 ec59007_1512_1_1604

@[reducible] noncomputable def ec59007_1512_1_1926 :
    Nat :=
  Nat.add ec59007_1512_1_1605 ec59007_1512_1_1484

@[reducible] noncomputable def ec59007_1512_1_1927 :
    Nat :=
  Nat.add ec59007_1512_1_1754 ec59007_1512_1_1284

@[reducible] noncomputable def ec59007_1512_1_1928 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_446) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_446 (ec59007_1512_1_620 r c) (ec59007_1512_1_1874 p r c)

@[reducible] noncomputable def ec59007_1512_1_1929 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1927

@[reducible] noncomputable def ec59007_1512_1_1930 :
    Nat :=
  Nat.add ec59007_1512_1_1770 ec59007_1512_1_1305

@[reducible] noncomputable def ec59007_1512_1_1931 :
    Nat :=
  Nat.add ec59007_1512_1_1771 ec59007_1512_1_1310

@[reducible] noncomputable def ec59007_1512_1_1932 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1931

@[reducible] noncomputable def ec59007_1512_1_1933 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1930

@[reducible] noncomputable def ec59007_1512_1_1934 :
    Nat :=
  Nat.add ec59007_1512_1_1782 ec59007_1512_1_1325

@[reducible] noncomputable def ec59007_1512_1_1935 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1934

@[reducible] noncomputable def ec59007_1512_1_1936 :
    Nat :=
  Nat.add ec59007_1512_1_1488 ec59007_1512_1_1652

@[reducible] noncomputable def ec59007_1512_1_1937 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_465) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_492 (ec59007_1512_1_99 p i) (ec59007_1512_1_1919 p d)

@[reducible] noncomputable def ec59007_1512_1_1938 :
    Nat :=
  Nat.add ec59007_1512_1_1554 ec59007_1512_1_1582

@[reducible] noncomputable def ec59007_1512_1_1939 :
    Nat :=
  Nat.add ec59007_1512_1_1515 ec59007_1512_1_1644

@[reducible] noncomputable def ec59007_1512_1_1940 :
    Nat :=
  Nat.add ec59007_1512_1_1529 ec59007_1512_1_1627

@[reducible] noncomputable def ec59007_1512_1_1941 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_433) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_433 (ec59007_1512_1_822 p) (ec59007_1512_1_1877 p r c)

@[reducible] noncomputable def ec59007_1512_1_1942 :
    Nat :=
  Nat.add ec59007_1512_1_1619 ec59007_1512_1_1558

@[reducible] noncomputable def ec59007_1512_1_1943 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_471) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_471 (ec59007_1512_1_502 p) (ec59007_1512_1_1916 p c)

@[reducible] noncomputable def ec59007_1512_1_1944 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_447) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_447 (ec59007_1512_1_479 r) (ec59007_1512_1_1920 p r c)

@[reducible] noncomputable def ec59007_1512_1_1945 :
    Nat :=
  Nat.add ec59007_1512_1_1814 ec59007_1512_1_1363

@[reducible] noncomputable def ec59007_1512_1_1946 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_465) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_492 (ec59007_1512_1_502 p) (ec59007_1512_1_1917 p d)

@[reducible] noncomputable def ec59007_1512_1_1947 :
    Nat :=
  Nat.add ec59007_1512_1_1815 ec59007_1512_1_1367

@[reducible] noncomputable def ec59007_1512_1_1948 :
    Nat :=
  Nat.add ec59007_1512_1_1528 ec59007_1512_1_1653

@[reducible] noncomputable def ec59007_1512_1_1949 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1945

@[reducible] noncomputable def ec59007_1512_1_1950 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1947

@[reducible] noncomputable def ec59007_1512_1_1951 :
    Nat :=
  Nat.add ec59007_1512_1_1637 ec59007_1512_1_1562

@[reducible] noncomputable def ec59007_1512_1_1952 :
    Nat :=
  Nat.add ec59007_1512_1_1828 ec59007_1512_1_1376

@[reducible] noncomputable def ec59007_1512_1_1953 :
    Nat :=
  Nat.add ec59007_1512_1_1513 ec59007_1512_1_1708

@[reducible] noncomputable def ec59007_1512_1_1954 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1952

@[reducible] noncomputable def ec59007_1512_1_1955 :
    Nat :=
  Nat.add ec59007_1512_1_1578 ec59007_1512_1_1622

@[reducible] noncomputable def ec59007_1512_1_1957 :
    Nat :=
  Nat.add ec59007_1512_1_1525 ec59007_1512_1_1733

@[reducible] noncomputable def ec59007_1512_1_1958 :
    Nat :=
  Nat.add ec59007_1512_1_1597 ec59007_1512_1_1626

@[reducible] noncomputable def ec59007_1512_1_1960 :
    Nat :=
  Nat.add ec59007_1512_1_1670 ec59007_1512_1_1591

@[reducible] noncomputable def ec59007_1512_1_1961 :
    Nat :=
  Nat.add ec59007_1512_1_1671 ec59007_1512_1_1596

@[reducible] noncomputable def ec59007_1512_1_1962 :
    Nat :=
  Nat.add ec59007_1512_1_1584 ec59007_1512_1_1691

@[reducible] noncomputable def ec59007_1512_1_1963 :
    Nat :=
  Nat.add ec59007_1512_1_1610 ec59007_1512_1_1657

@[reducible] noncomputable def ec59007_1512_1_1964 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_483) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_483 (ec59007_1512_1_99 p i) (ec59007_1512_1_1943 p c)

@[reducible] noncomputable def ec59007_1512_1_1965 :
    Nat :=
  Nat.add ec59007_1512_1_1618 ec59007_1512_1_1651

@[reducible] noncomputable def ec59007_1512_1_1966 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_464) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_464 (ec59007_1512_1_200 r) (ec59007_1512_1_1944 p r c)

@[reducible] noncomputable def ec59007_1512_1_1967 :
    Nat :=
  Nat.add ec59007_1512_1_1685 ec59007_1512_1_1598

@[reducible] noncomputable def ec59007_1512_1_1968 :
    Nat :=
  Nat.add ec59007_1512_1_1763 ec59007_1512_1_1561

@[reducible] noncomputable def ec59007_1512_1_1969 :
    Nat :=
  Nat.add ec59007_1512_1_1767 ec59007_1512_1_1563

@[reducible] noncomputable def ec59007_1512_1_1970 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_489) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_766 p (ec59007_1512_1_1937 p d i)

@[reducible] noncomputable def ec59007_1512_1_1971 :
    Nat :=
  Nat.add ec59007_1512_1_1802 ec59007_1512_1_1530

@[reducible] noncomputable def ec59007_1512_1_1972 :
    Nat :=
  Nat.add ec59007_1512_1_1791 ec59007_1512_1_1546

@[reducible] noncomputable def ec59007_1512_1_1973 :
    Nat :=
  Nat.add ec59007_1512_1_1623 ec59007_1512_1_1675

@[reducible] noncomputable def ec59007_1512_1_1974 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_461) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_461 (ec59007_1512_1_479 r) (ec59007_1512_1_1941 p r c)

@[reducible] noncomputable def ec59007_1512_1_1975 :
    Nat :=
  Nat.add ec59007_1512_1_1625 ec59007_1512_1_1710

@[reducible] noncomputable def ec59007_1512_1_1976 :
    Nat :=
  Nat.add ec59007_1512_1_1645 ec59007_1512_1_1698

@[reducible] noncomputable def ec59007_1512_1_1977 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_489) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_766 p (ec59007_1512_1_1946 p d)

@[reducible] noncomputable def ec59007_1512_1_1978 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_467) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_467 (ec59007_1512_1_822 p) (ec59007_1512_1_1928 p r c)

@[reducible] noncomputable def ec59007_1512_1_1979 :
    Nat :=
  Nat.add ec59007_1512_1_1659 ec59007_1512_1_1699

@[reducible] noncomputable def ec59007_1512_1_1980 :
    Nat :=
  Nat.add ec59007_1512_1_1676 ec59007_1512_1_1709

@[reducible] noncomputable def ec59007_1512_1_1981 :
    Nat :=
  Nat.add ec59007_1512_1_1796 ec59007_1512_1_1611

@[reducible] noncomputable def ec59007_1512_1_1982 :
    Nat :=
  Nat.add ec59007_1512_1_1748 ec59007_1512_1_1674

@[reducible] noncomputable def ec59007_1512_1_1983 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_498) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_498 (ec59007_1512_1_139 r) (ec59007_1512_1_1974 p r c)

@[reducible] noncomputable def ec59007_1512_1_1984 :
    Nat :=
  Nat.add ec59007_1512_1_1697 ec59007_1512_1_1739

@[reducible] noncomputable def ec59007_1512_1_1986 :
    Nat :=
  Nat.add ec59007_1512_1_1658 ec59007_1512_1_1790

@[reducible] noncomputable def ec59007_1512_1_1987 :
    Nat :=
  Nat.add ec59007_1512_1_1789 ec59007_1512_1_1678

@[reducible] noncomputable def ec59007_1512_1_1988 :
    Nat :=
  Nat.add ec59007_1512_1_1764 ec59007_1512_1_1701

@[reducible] noncomputable def ec59007_1512_1_1989 :
    Nat :=
  Nat.add ec59007_1512_1_1719 ec59007_1512_1_1755

@[reducible] noncomputable def ec59007_1512_1_1990 :
    Nat :=
  Nat.add ec59007_1512_1_1679 ec59007_1512_1_1795

@[reducible] noncomputable def ec59007_1512_1_1991 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_487) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_487 (ec59007_1512_1_547 p) (ec59007_1512_1_1966 p r c)

@[reducible] noncomputable def ec59007_1512_1_1992 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_504) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_537 (ec59007_1512_1_99 p i) (ec59007_1512_1_1977 p d)

@[reducible] noncomputable def ec59007_1512_1_1994 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_520) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_520 (ec59007_1512_1_543 p) (ec59007_1512_1_1964 p c i)

@[reducible] noncomputable def ec59007_1512_1_1995 :
    Nat :=
  Nat.add ec59007_1512_1_1900 ec59007_1512_1_1480

@[reducible] noncomputable def ec59007_1512_1_1996 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_504) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_537 (ec59007_1512_1_501 p) (ec59007_1512_1_1970 p d i)

@[reducible] noncomputable def ec59007_1512_1_1997 :
    Nat :=
  Nat.add ec59007_1512_1_1741 ec59007_1512_1_1768

@[reducible] noncomputable def ec59007_1512_1_1998 :
    Nat :=
  Nat.add ec59007_1512_1_1706 ec59007_1512_1_1797

@[reducible] noncomputable def ec59007_1512_1_1999 :
    Nat :=
  Nat.add ec59007_1512_1_1742 ec59007_1512_1_1773

@[reducible] noncomputable def ec59007_1512_1_2000 :
    Nat :=
  Nat.add ec59007_1512_1_1731 ec59007_1512_1_1807

@[reducible] noncomputable def ec59007_1512_1_2001 :
    Nat :=
  Nat.add ec59007_1512_1_1599 ec59007_1512_1_1858

@[reducible] noncomputable def ec59007_1512_1_2004 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_496 (ec59007_1512_1_547 p) (ec59007_1512_1_1978 p r c)

@[reducible] noncomputable def ec59007_1512_1_2005 :
    Nat :=
  Nat.add ec59007_1512_1_1772 ec59007_1512_1_1803

@[reducible] noncomputable def ec59007_1512_1_2006 :
    Nat :=
  Nat.add ec59007_1512_1_1825 ec59007_1512_1_1740

@[reducible] noncomputable def ec59007_1512_1_2007 :
    Nat :=
  Nat.add ec59007_1512_1_1833 ec59007_1512_1_1738

@[reducible] noncomputable def ec59007_1512_1_2008 :
    Nat :=
  Nat.add ec59007_1512_1_1812 ec59007_1512_1_1775

@[reducible] noncomputable def ec59007_1512_1_2009 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_535) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_573 (ec59007_1512_1_59 p) (ec59007_1512_1_1996 p d i)

@[reducible] noncomputable def ec59007_1512_1_2010 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_522) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_522 (ec59007_1512_1_547 p) (ec59007_1512_1_1983 p r c)

@[reducible] noncomputable def ec59007_1512_1_2011 :
    Nat :=
  Nat.add ec59007_1512_1_1583 ec59007_1512_1_1899

@[reducible] noncomputable def ec59007_1512_1_2012 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_512) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_512 (ec59007_1512_1_502 p) (ec59007_1512_1_1991 p r c)

@[reducible] noncomputable def ec59007_1512_1_2013 :
    Nat :=
  Nat.add ec59007_1512_1_1818 ec59007_1512_1_1824

@[reducible] noncomputable def ec59007_1512_1_2014 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_554) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_554 (ec59007_1512_1_501 p) (ec59007_1512_1_1994 p c i)

@[reducible] noncomputable def ec59007_1512_1_2015 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_535) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_573 (ec59007_1512_1_501 p) (ec59007_1512_1_1992 p d i)

@[reducible] noncomputable def ec59007_1512_1_2016 :
    Nat :=
  Nat.add ec59007_1512_1_1867 ec59007_1512_1_1720

@[reducible] noncomputable def ec59007_1512_1_2017 :
    Nat :=
  Nat.add ec59007_1512_1_1868 ec59007_1512_1_1722

@[reducible] noncomputable def ec59007_1512_1_2018 :
    Nat :=
  Nat.add ec59007_1512_1_1869 ec59007_1512_1_1721

@[reducible] noncomputable def ec59007_1512_1_2019 :
    Nat :=
  Nat.add ec59007_1512_1_1765 ec59007_1512_1_1855

@[reducible] noncomputable def ec59007_1512_1_2020 :
    Nat :=
  Nat.add ec59007_1512_1_1819 ec59007_1512_1_1840

@[reducible] noncomputable def ec59007_1512_1_2021 :
    Nat :=
  Nat.add ec59007_1512_1_1780 ec59007_1512_1_1856

@[reducible] noncomputable def ec59007_1512_1_2022 :
    Nat :=
  Nat.add ec59007_1512_1_1690 ec59007_1512_1_1886

@[reducible] noncomputable def ec59007_1512_1_2023 :
    Nat :=
  Nat.add ec59007_1512_1_1878 ec59007_1512_1_1734

@[reducible] noncomputable def ec59007_1512_1_2024 :
    Nat :=
  Nat.add ec59007_1512_1_1798 ec59007_1512_1_1857

@[reducible] noncomputable def ec59007_1512_1_2025 :
    Nat :=
  Nat.add ec59007_1512_1_1680 ec59007_1512_1_1895

@[reducible] noncomputable def ec59007_1512_1_2026 :
    Nat :=
  Nat.add ec59007_1512_1_1829 ec59007_1512_1_1849

@[reducible] noncomputable def ec59007_1512_1_2027 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_518) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_518 (ec59007_1512_1_502 p) (ec59007_1512_1_2004 p r c)

@[reducible] noncomputable def ec59007_1512_1_2028 :
    Nat :=
  Nat.add ec59007_1512_1_1839 ec59007_1512_1_1847

@[reducible] noncomputable def ec59007_1512_1_2029 :
    Nat :=
  Nat.add ec59007_1512_1_1692 ec59007_1512_1_1897

@[reducible] noncomputable def ec59007_1512_1_2030 :
    Nat :=
  Nat.add ec59007_1512_1_1672 ec59007_1512_1_1906

@[reducible] noncomputable def ec59007_1512_1_2031 :
    Nat :=
  Nat.add ec59007_1512_1_1870 ec59007_1512_1_1806

@[reducible] noncomputable def ec59007_1512_1_2032 :
    Nat :=
  Nat.add ec59007_1512_1_1624 ec59007_1512_1_1922

@[reducible] noncomputable def ec59007_1512_1_2033 :
    Nat :=
  Nat.add ec59007_1512_1_1621 ec59007_1512_1_1923

@[reducible] noncomputable def ec59007_1512_1_2034 :
    Nat :=
  Nat.add ec59007_1512_1_1842 ec59007_1512_1_1854

@[reducible] noncomputable def ec59007_1512_1_2035 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_544) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_544 (ec59007_1512_1_99 p i) (ec59007_1512_1_2012 p r c)

@[reducible] noncomputable def ec59007_1512_1_2036 :
    Nat :=
  Nat.add ec59007_1512_1_1896 ec59007_1512_1_1747

@[reducible] noncomputable def ec59007_1512_1_2037 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_571) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_590 (ec59007_1512_1_59 p) (ec59007_1512_1_2015 p d i)

@[reducible] noncomputable def ec59007_1512_1_2038 :
    Nat :=
  Nat.add ec59007_1512_1_1921 ec59007_1512_1_1677

@[reducible] noncomputable def ec59007_1512_1_2039 :
    Nat :=
  Nat.add ec59007_1512_1_1556 ec59007_1512_1_1942

@[reducible] noncomputable def ec59007_1512_1_2040 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_571) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_590 (ec59007_1512_1_493 p) (ec59007_1512_1_2009 p d i)

@[reducible] noncomputable def ec59007_1512_1_2041 :
    Nat :=
  Nat.add ec59007_1512_1_1643 ec59007_1512_1_1929

@[reducible] noncomputable def ec59007_1512_1_2042 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_538) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_538 (ec59007_1512_1_502 p) (ec59007_1512_1_2010 p r c)

@[reducible] noncomputable def ec59007_1512_1_2043 :
    Nat :=
  Nat.add ec59007_1512_1_1557 ec59007_1512_1_1951

@[reducible] noncomputable def ec59007_1512_1_2044 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_553) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_553 (ec59007_1512_1_99 p i) (ec59007_1512_1_2027 p r c)

@[reducible] noncomputable def ec59007_1512_1_2045 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_572) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_572 (ec59007_1512_1_495 p) (ec59007_1512_1_2014 p c i)

@[reducible] noncomputable def ec59007_1512_1_2046 :
    Nat :=
  Nat.add ec59007_1512_1_1832 ec59007_1512_1_1890

@[reducible] noncomputable def ec59007_1512_1_2047 :
    Nat :=
  Nat.add ec59007_1512_1_1885 ec59007_1512_1_1844

@[reducible] noncomputable def ec59007_1512_1_2049 :
    Nat :=
  Nat.add ec59007_1512_1_1834 ec59007_1512_1_1901

@[reducible] noncomputable def ec59007_1512_1_2050 :
    Nat :=
  Nat.add ec59007_1512_1_1911 ec59007_1512_1_1809

@[reducible] noncomputable def ec59007_1512_1_2051 :
    Nat :=
  Nat.add ec59007_1512_1_1913 ec59007_1512_1_1831

@[reducible] noncomputable def ec59007_1512_1_2052 :
    Nat :=
  Nat.add ec59007_1512_1_1757 ec59007_1512_1_1932

@[reducible] noncomputable def ec59007_1512_1_2053 :
    Nat :=
  Nat.add ec59007_1512_1_1756 ec59007_1512_1_1933

@[reducible] noncomputable def ec59007_1512_1_2055 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_569) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_569 (ec59007_1512_1_99 p i) (ec59007_1512_1_2042 p r c)

@[reducible] noncomputable def ec59007_1512_1_2056 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_570) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_570 (ec59007_1512_1_543 p) (ec59007_1512_1_2035 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2057 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_589 (ec59007_1512_1_59 p) (ec59007_1512_1_2045 p c i)

@[reducible] noncomputable def ec59007_1512_1_2058 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_595) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_605 (ec59007_1512_1_493 p) (ec59007_1512_1_2037 p d i)

@[reducible] noncomputable def ec59007_1512_1_2059 :
    Nat :=
  Nat.add ec59007_1512_1_1735 ec59007_1512_1_1950

@[reducible] noncomputable def ec59007_1512_1_2060 :
    Nat :=
  Nat.add ec59007_1512_1_1732 ec59007_1512_1_1949

@[reducible] noncomputable def ec59007_1512_1_2061 :
    Nat :=
  Nat.add ec59007_1512_1_1935 ec59007_1512_1_1837

@[reducible] noncomputable def ec59007_1512_1_2062 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_564) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_564 (ec59007_1512_1_543 p) (ec59007_1512_1_2044 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2063 :
    Nat :=
  Nat.add ec59007_1512_1_1954 ec59007_1512_1_1774

@[reducible] noncomputable def ec59007_1512_1_2064 :
    Nat :=
  Nat.add ec59007_1512_1_1788 ec59007_1512_1_1957

@[reducible] noncomputable def ec59007_1512_1_2065 :
    Nat :=
  Nat.add ec59007_1512_1_1894 ec59007_1512_1_1912

@[reducible] noncomputable def ec59007_1512_1_2066 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_588) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_588 (ec59007_1512_1_543 p) (ec59007_1512_1_2055 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2067 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_586) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_586 (ec59007_1512_1_501 p) (ec59007_1512_1_2056 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2068 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_603) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_603 (ec59007_1512_1_493 p) (ec59007_1512_1_2057 p c i)

@[reducible] noncomputable def ec59007_1512_1_2069 :
    Nat :=
  Nat.add ec59007_1512_1_1607 ec59007_1512_1_1999

@[reducible] noncomputable def ec59007_1512_1_2070 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_595) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_605 (ec59007_1512_1_1076 p) (ec59007_1512_1_2040 p d i)

@[reducible] noncomputable def ec59007_1512_1_2071 :
    Nat :=
  Nat.add ec59007_1512_1_1606 ec59007_1512_1_2005

@[reducible] noncomputable def ec59007_1512_1_2072 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_583) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_583 (ec59007_1512_1_501 p) (ec59007_1512_1_2062 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2074 :
    Nat :=
  Nat.add ec59007_1512_1_1889 ec59007_1512_1_1953

@[reducible] noncomputable def ec59007_1512_1_2075 :
    Nat :=
  Nat.add ec59007_1512_1_1871 ec59007_1512_1_1960

@[reducible] noncomputable def ec59007_1512_1_2076 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_625) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_625 (ec59007_1512_1_51 p) (ec59007_1512_1_2068 p c i)

@[reducible] noncomputable def ec59007_1512_1_2077 :
    Nat :=
  Nat.add ec59007_1512_1_1781 ec59007_1512_1_1998

@[reducible] noncomputable def ec59007_1512_1_2078 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_613) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_613 (ec59007_1512_1_501 p) (ec59007_1512_1_2066 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2079 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_604 (ec59007_1512_1_495 p) (ec59007_1512_1_2067 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2080 :
    Nat :=
  Nat.add ec59007_1512_1_1783 ec59007_1512_1_2000

@[reducible] noncomputable def ec59007_1512_1_2081 :
    Nat :=
  Nat.add ec59007_1512_1_1955 ec59007_1512_1_1914

@[reducible] noncomputable def ec59007_1512_1_2082 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_615) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_632 (ec59007_1512_1_1076 p) (ec59007_1512_1_2058 p d i)

@[reducible] noncomputable def ec59007_1512_1_2083 :
    Nat :=
  Nat.add ec59007_1512_1_1958 ec59007_1512_1_1925

@[reducible] noncomputable def ec59007_1512_1_2085 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_606) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_606 (ec59007_1512_1_495 p) (ec59007_1512_1_2072 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2086 :
    Nat :=
  Nat.add ec59007_1512_1_1566 ec59007_1512_1_2047

@[reducible] noncomputable def ec59007_1512_1_2087 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_629) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_629 (ec59007_1512_1_59 p) (ec59007_1512_1_2079 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2088 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_630) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_630 (ec59007_1512_1_495 p) (ec59007_1512_1_2078 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2089 :
    Nat :=
  Nat.add ec59007_1512_1_1936 ec59007_1512_1_1962

@[reducible] noncomputable def ec59007_1512_1_2090 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_615) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_632 (ec59007_1512_1_946 p) (ec59007_1512_1_2070 p d i)

@[reducible] noncomputable def ec59007_1512_1_2091 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_626) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_626 (ec59007_1512_1_59 p) (ec59007_1512_1_2085 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2092 :
    Nat :=
  Nat.add ec59007_1512_1_1975 ec59007_1512_1_1938

@[reducible] noncomputable def ec59007_1512_1_2093 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_638) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_638 (ec59007_1512_1_59 p) (ec59007_1512_1_2088 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2094 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_642) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_642 (ec59007_1512_1_493 p) (ec59007_1512_1_2087 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2095 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_624) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_653 (ec59007_1512_1_176 p) (ec59007_1512_1_2090 p d i)

@[reducible] noncomputable def ec59007_1512_1_2096 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_643) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_643 (ec59007_1512_1_1076 p) (ec59007_1512_1_2076 p c i)

@[reducible] noncomputable def ec59007_1512_1_2097 :
    Nat :=
  Nat.add ec59007_1512_1_1887 ec59007_1512_1_2022

@[reducible] noncomputable def ec59007_1512_1_2098 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_624) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_653 (ec59007_1512_1_946 p) (ec59007_1512_1_2082 p d i)

@[reducible] noncomputable def ec59007_1512_1_2099 :
    Nat :=
  Nat.add ec59007_1512_1_1883 ec59007_1512_1_2028

@[reducible] noncomputable def ec59007_1512_1_2100 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_641) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_641 (ec59007_1512_1_493 p) (ec59007_1512_1_2091 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2101 :
    Nat :=
  Nat.add ec59007_1512_1_1872 ec59007_1512_1_2038

@[reducible] noncomputable def ec59007_1512_1_2102 :
    Nat :=
  Nat.add ec59007_1512_1_1965 ec59007_1512_1_1980

@[reducible] noncomputable def ec59007_1512_1_2103 :
    Nat :=
  Nat.add ec59007_1512_1_2011 ec59007_1512_1_1926

@[reducible] noncomputable def ec59007_1512_1_2104 :
    Nat :=
  Nat.add ec59007_1512_1_1963 ec59007_1512_1_1984

@[reducible] noncomputable def ec59007_1512_1_2105 :
    Nat :=
  Nat.add ec59007_1512_1_1972 ec59007_1512_1_1982

@[reducible] noncomputable def ec59007_1512_1_2106 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_674) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_674 (ec59007_1512_1_51 p) (ec59007_1512_1_2094 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2107 :
    Nat :=
  Nat.add ec59007_1512_1_1981 ec59007_1512_1_1979

@[reducible] noncomputable def ec59007_1512_1_2108 :
    Nat :=
  Nat.add ec59007_1512_1_1973 ec59007_1512_1_1989

@[reducible] noncomputable def ec59007_1512_1_2109 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_666) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_666 (ec59007_1512_1_493 p) (ec59007_1512_1_2093 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2110 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_650) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_673 (ec59007_1512_1_176 p) (ec59007_1512_1_2098 p d i)

@[reducible] noncomputable def ec59007_1512_1_2111 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_650) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_673 (ec59007_1512_1_484 p) (ec59007_1512_1_2095 p d i)

@[reducible] noncomputable def ec59007_1512_1_2112 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_670) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_670 (ec59007_1512_1_51 p) (ec59007_1512_1_2100 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2113 :
    Nat :=
  Nat.add ec59007_1512_1_1971 ec59007_1512_1_2006

@[reducible] noncomputable def ec59007_1512_1_2114 :
    Nat :=
  Nat.add ec59007_1512_1_1939 ec59007_1512_1_2031

@[reducible] noncomputable def ec59007_1512_1_2115 :
    Nat :=
  Nat.add ec59007_1512_1_1940 ec59007_1512_1_2032

@[reducible] noncomputable def ec59007_1512_1_2116 :
    Nat :=
  Nat.add ec59007_1512_1_1948 ec59007_1512_1_2033

@[reducible] noncomputable def ec59007_1512_1_2117 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_682) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_682 (ec59007_1512_1_51 p) (ec59007_1512_1_2109 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2118 :
    Nat :=
  Nat.add ec59007_1512_1_2026 ec59007_1512_1_1961

@[reducible] noncomputable def ec59007_1512_1_2119 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_668) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_668 (ec59007_1512_1_946 p) (ec59007_1512_1_2096 p c i)

@[reducible] noncomputable def ec59007_1512_1_2120 :
    Nat :=
  Nat.add ec59007_1512_1_2020 ec59007_1512_1_1976

@[reducible] noncomputable def ec59007_1512_1_2121 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_669) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_688 (ec59007_1512_1_484 p) (ec59007_1512_1_2110 p d i)

@[reducible] noncomputable def ec59007_1512_1_2123 :
    Nat :=
  Nat.add ec59007_1512_1_2034 ec59007_1512_1_1967

@[reducible] noncomputable def ec59007_1512_1_2124 :
    Nat :=
  Nat.add ec59007_1512_1_1995 ec59007_1512_1_2007

@[reducible] noncomputable def ec59007_1512_1_2125 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_669) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_688 (ec59007_1512_1_627 p) (ec59007_1512_1_2111 p d i)

@[reducible] noncomputable def ec59007_1512_1_2127 :
    Nat :=
  Nat.add ec59007_1512_1_1986 ec59007_1512_1_2025

@[reducible] noncomputable def ec59007_1512_1_2128 :
    Nat :=
  Nat.add ec59007_1512_1_1997 ec59007_1512_1_2024

@[reducible] noncomputable def ec59007_1512_1_2129 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_685) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_685 (ec59007_1512_1_176 p) (ec59007_1512_1_2119 p c i)

@[reducible] noncomputable def ec59007_1512_1_2130 :
    Nat :=
  Nat.add ec59007_1512_1_1990 ec59007_1512_1_2029

@[reducible] noncomputable def ec59007_1512_1_2131 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_684) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_684 (ec59007_1512_1_1076 p) (ec59007_1512_1_2106 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2132 :
    Nat :=
  Nat.add ec59007_1512_1_2001 ec59007_1512_1_2023

@[reducible] noncomputable def ec59007_1512_1_2133 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_686) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_707 (ec59007_1512_1_161 p) (ec59007_1512_1_2125 p d i)

@[reducible] noncomputable def ec59007_1512_1_2134 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_683 (ec59007_1512_1_1076 p) (ec59007_1512_1_2112 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2135 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_686) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_707 (ec59007_1512_1_627 p) (ec59007_1512_1_2121 p d i)

@[reducible] noncomputable def ec59007_1512_1_2136 :
    Nat :=
  Nat.add ec59007_1512_1_2019 ec59007_1512_1_2018

@[reducible] noncomputable def ec59007_1512_1_2137 :
    Nat :=
  Nat.add ec59007_1512_1_2021 ec59007_1512_1_2017

@[reducible] noncomputable def ec59007_1512_1_2138 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_706) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_706 (ec59007_1512_1_1076 p) (ec59007_1512_1_2117 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2139 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_710) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_710 (ec59007_1512_1_484 p) (ec59007_1512_1_2129 p c i)

@[reducible] noncomputable def ec59007_1512_1_2140 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_703) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_731 (ec59007_1512_1_161 p) (ec59007_1512_1_2135 p d i)

@[reducible] noncomputable def ec59007_1512_1_2141 :
    Nat :=
  Nat.add ec59007_1512_1_2051 ec59007_1512_1_2008

@[reducible] noncomputable def ec59007_1512_1_2142 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_703) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_731 (ec59007_1512_1_490 p) (ec59007_1512_1_2133 p d i)

@[reducible] noncomputable def ec59007_1512_1_2143 :
    Nat :=
  Nat.add ec59007_1512_1_2030 ec59007_1512_1_2041

@[reducible] noncomputable def ec59007_1512_1_2144 :
    Nat :=
  Nat.add ec59007_1512_1_1987 ec59007_1512_1_2065

@[reducible] noncomputable def ec59007_1512_1_2145 :
    Nat :=
  Nat.add ec59007_1512_1_2013 ec59007_1512_1_2052

@[reducible] noncomputable def ec59007_1512_1_2146 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_704) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_704 (ec59007_1512_1_946 p) (ec59007_1512_1_2131 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2147 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_708) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_708 (ec59007_1512_1_946 p) (ec59007_1512_1_2134 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2148 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_730) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_730 (ec59007_1512_1_627 p) (ec59007_1512_1_2139 p c i)

@[reducible] noncomputable def ec59007_1512_1_2149 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_750 (ec59007_1512_1_490 p) (ec59007_1512_1_2140 p d i)

@[reducible] noncomputable def ec59007_1512_1_2150 :
    Nat :=
  Nat.add ec59007_1512_1_2016 ec59007_1512_1_2064

@[reducible] noncomputable def ec59007_1512_1_2151 :
    Nat :=
  Nat.add ec59007_1512_1_2050 ec59007_1512_1_2053

@[reducible] noncomputable def ec59007_1512_1_2152 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_734) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_734 (ec59007_1512_1_176 p) (ec59007_1512_1_2146 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2153 :
    Nat :=
  Nat.add ec59007_1512_1_2061 ec59007_1512_1_2036

@[reducible] noncomputable def ec59007_1512_1_2154 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_729) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_729 (ec59007_1512_1_946 p) (ec59007_1512_1_2138 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2156 :
    Nat :=
  Nat.add ec59007_1512_1_2046 ec59007_1512_1_2060

@[reducible] noncomputable def ec59007_1512_1_2157 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_750 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2142 p d i)

@[reducible] noncomputable def ec59007_1512_1_2158 :
    Nat :=
  Nat.add ec59007_1512_1_2049 ec59007_1512_1_2059

@[reducible] noncomputable def ec59007_1512_1_2159 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_732) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_732 (ec59007_1512_1_176 p) (ec59007_1512_1_2147 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2160 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_747) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_747 (ec59007_1512_1_161 p) (ec59007_1512_1_2148 p c i)

@[reducible] noncomputable def ec59007_1512_1_2161 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_753) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_785 p (ec59007_1512_1_2149 p d i)

@[reducible] noncomputable def ec59007_1512_1_2162 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_749) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_749 (ec59007_1512_1_176 p) (ec59007_1512_1_2154 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2163 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_744) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_744 (ec59007_1512_1_484 p) (ec59007_1512_1_2152 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2164 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_753) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_785 p (ec59007_1512_1_2157 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2165 :
    Nat :=
  Nat.add ec59007_1512_1_1968 ec59007_1512_1_2097

@[reducible] noncomputable def ec59007_1512_1_2166 :
    Nat :=
  Nat.add ec59007_1512_1_1988 ec59007_1512_1_2092

@[reducible] noncomputable def ec59007_1512_1_2167 :
    Nat :=
  Nat.add ec59007_1512_1_1969 ec59007_1512_1_2099

@[reducible] noncomputable def ec59007_1512_1_2168 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_752) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_752 (ec59007_1512_1_484 p) (ec59007_1512_1_2159 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2170 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_759) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_759 (ec59007_1512_1_490 p) (ec59007_1512_1_2160 p c i)

@[reducible] noncomputable def ec59007_1512_1_2171 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_761) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_770 (ec59007_1512_1_529 p) (ec59007_1512_1_2161 p d i)

@[reducible] noncomputable def ec59007_1512_1_2172 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_758) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_758 (ec59007_1512_1_484 p) (ec59007_1512_1_2162 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2173 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_762) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_762 (ec59007_1512_1_627 p) (ec59007_1512_1_2163 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2174 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_761) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_770 (ec59007_1512_1_738 r c d) (ec59007_1512_1_2164 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2175 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_767) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_777 (ec59007_1512_1_155 p) (ec59007_1512_1_2171 p d i)

@[reducible] noncomputable def ec59007_1512_1_2176 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_760) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_760 (ec59007_1512_1_627 p) (ec59007_1512_1_2168 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2177 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_768) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_768 (ec59007_1512_1_497 p) (ec59007_1512_1_2170 p c i)

@[reducible] noncomputable def ec59007_1512_1_2178 :
    Nat :=
  Nat.add ec59007_1512_1_2063 ec59007_1512_1_2086

@[reducible] noncomputable def ec59007_1512_1_2179 :
    Nat :=
  Nat.add ec59007_1512_1_2069 ec59007_1512_1_2081

@[reducible] noncomputable def ec59007_1512_1_2180 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_771) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_771 (ec59007_1512_1_161 p) (ec59007_1512_1_2173 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2181 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_773 (ec59007_1512_1_627 p) (ec59007_1512_1_2172 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2182 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_769) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_769 (ec59007_1512_1_161 p) (ec59007_1512_1_2176 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2183 :
    Nat :=
  Nat.add ec59007_1512_1_2071 ec59007_1512_1_2083

@[reducible] noncomputable def ec59007_1512_1_2184 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_782) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_782 (ec59007_1512_1_83 p) (ec59007_1512_1_2177 p c i)

@[reducible] noncomputable def ec59007_1512_1_2185 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_767) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_777 (ec59007_1512_1_529 p) (ec59007_1512_1_2174 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2186 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_776) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_796 (ec59007_1512_1_531 p) (ec59007_1512_1_2175 p d i)

@[reducible] noncomputable def ec59007_1512_1_2188 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_783) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_783 (ec59007_1512_1_161 p) (ec59007_1512_1_2181 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2189 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_779) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_779 (ec59007_1512_1_490 p) (ec59007_1512_1_2180 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2190 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_776) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_796 (ec59007_1512_1_155 p) (ec59007_1512_1_2185 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2191 :
    Nat :=
  Nat.add ec59007_1512_1_2039 ec59007_1512_1_2118

@[reducible] noncomputable def ec59007_1512_1_2192 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_784) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_784 (ec59007_1512_1_490 p) (ec59007_1512_1_2182 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2193 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_797) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_816 (ec59007_1512_1_163 p) (ec59007_1512_1_2186 p d i)

@[reducible] noncomputable def ec59007_1512_1_2194 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_795) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_795 (ec59007_1512_1_529 p) (ec59007_1512_1_2184 p c i)

@[reducible] noncomputable def ec59007_1512_1_2195 :
    Nat :=
  Nat.add ec59007_1512_1_2043 ec59007_1512_1_2123

@[reducible] noncomputable def ec59007_1512_1_2197 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_794) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_794 (ec59007_1512_1_490 p) (ec59007_1512_1_2188 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2198 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_793) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_793 (ec59007_1512_1_497 p) (ec59007_1512_1_2189 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2201 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)

@[reducible] noncomputable def ec59007_1512_1_2214 :
    Nat :=
  Nat.add ec59007_1512_1_2074 ec59007_1512_1_2107

@[reducible] noncomputable def ec59007_1512_1_2215 :
    Nat :=
  Nat.add ec59007_1512_1_2077 ec59007_1512_1_2104

@[reducible] noncomputable def ec59007_1512_1_2216 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_807) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_807 (ec59007_1512_1_155 p) (ec59007_1512_1_2194 p c i)

@[reducible] noncomputable def ec59007_1512_1_2217 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_797) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_816 (ec59007_1512_1_531 p) (ec59007_1512_1_2190 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2218 :
    Nat :=
  Nat.add ec59007_1512_1_2080 ec59007_1512_1_2108

@[reducible] noncomputable def ec59007_1512_1_2219 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_799) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_799 (ec59007_1512_1_725 r c d) (ec59007_1512_1_2192 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2222 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_163 p) (ec59007_1512_1_2217 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2223 :
    Nat :=
  Nat.add ec59007_1512_1_2075 ec59007_1512_1_2124

@[reducible] noncomputable def ec59007_1512_1_2224 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_841) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_841 (ec59007_1512_1_531 p) (ec59007_1512_1_2216 p c i)

@[reducible] noncomputable def ec59007_1512_1_2225 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_815) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_815 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2197 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2226 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_810) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_810 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2198 p r c i)

@[reducible] noncomputable def ec59007_1512_1_2229 :
    Nat :=
  Nat.add ec59007_1512_1_2101 ec59007_1512_1_2103

@[reducible] noncomputable def ec59007_1512_1_2233 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2245 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_813) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_813 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2219 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2246 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_866) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_866 (ec59007_1512_1_163 p) (ec59007_1512_1_2224 p c i)

@[reducible] noncomputable def ec59007_1512_1_2247 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_843) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_843 (ec59007_1512_1_83 p) (ec59007_1512_1_2225 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2249 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_847) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_847 (ec59007_1512_1_83 p) (ec59007_1512_1_2226 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2252 :
    Nat :=
  Nat.add ec59007_1512_1_2089 ec59007_1512_1_2132

@[reducible] noncomputable def ec59007_1512_1_2253 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_852) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_852 (ec59007_1512_1_83 p) (ec59007_1512_1_2245 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2254 :
    Nat :=
  Nat.add ec59007_1512_1_2102 ec59007_1512_1_2120

@[reducible] noncomputable def ec59007_1512_1_2258 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)

@[reducible] noncomputable def ec59007_1512_1_2270 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_872) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_872 (ec59007_1512_1_529 p) (ec59007_1512_1_2247 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2271 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_876) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_876 (ec59007_1512_1_529 p) (ec59007_1512_1_2249 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2273 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_874) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_874 (ec59007_1512_1_529 p) (ec59007_1512_1_2253 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2275 :
    Nat :=
  Nat.add ec59007_1512_1_2136 ec59007_1512_1_2105

@[reducible] noncomputable def ec59007_1512_1_2276 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_890) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_890 (ec59007_1512_1_155 p) (ec59007_1512_1_2270 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2279 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_882) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_882 (ec59007_1512_1_155 p) (ec59007_1512_1_2271 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2282 :
    Nat :=
  Nat.add ec59007_1512_1_2137 ec59007_1512_1_2113

@[reducible] noncomputable def ec59007_1512_1_2283 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_887) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_887 (ec59007_1512_1_155 p) (ec59007_1512_1_2273 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2285 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_904) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_904 (ec59007_1512_1_531 p) (ec59007_1512_1_2276 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2286 :
    Nat :=
  Nat.add ec59007_1512_1_2143 ec59007_1512_1_2114

@[reducible] noncomputable def ec59007_1512_1_2287 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_911) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_911 (ec59007_1512_1_531 p) (ec59007_1512_1_2279 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2288 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_895) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_895 (ec59007_1512_1_531 p) (ec59007_1512_1_2283 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2289 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_923) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_923 (ec59007_1512_1_163 p) (ec59007_1512_1_2285 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2290 :
    Nat :=
  Nat.add ec59007_1512_1_2130 ec59007_1512_1_2141

@[reducible] noncomputable def ec59007_1512_1_2291 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_929) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_929 (ec59007_1512_1_163 p) (ec59007_1512_1_2287 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2292 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_922) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_922 (ec59007_1512_1_163 p) (ec59007_1512_1_2288 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2293 :
    Nat :=
  Nat.add ec59007_1512_1_2128 ec59007_1512_1_2150

@[reducible] noncomputable def ec59007_1512_1_2294 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2309 :
    Nat :=
  Nat.add ec59007_1512_1_2127 ec59007_1512_1_2151

@[reducible] noncomputable def ec59007_1512_1_2311 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2327 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_2340 :
    Nat :=
  Nat.add ec59007_1512_1_2144 ec59007_1512_1_2145

@[reducible] noncomputable def ec59007_1512_1_2347 :
    Nat :=
  Nat.add ec59007_1512_1_2115 ec59007_1512_1_2179

@[reducible] noncomputable def ec59007_1512_1_2351 :
    Nat :=
  Nat.add ec59007_1512_1_2116 ec59007_1512_1_2183

@[reducible] noncomputable def ec59007_1512_1_2353 :
    Nat :=
  Nat.add ec59007_1512_1_2156 ec59007_1512_1_2167

@[reducible] noncomputable def ec59007_1512_1_2354 :
    Nat :=
  Nat.add ec59007_1512_1_2158 ec59007_1512_1_2165

@[reducible] noncomputable def ec59007_1512_1_2356 :
    Nat :=
  Nat.add ec59007_1512_1_2153 ec59007_1512_1_2178

@[reducible] noncomputable def ec59007_1512_1_2358 :
    Nat :=
  Nat.add ec59007_1512_1_2166 ec59007_1512_1_2254

@[reducible] noncomputable def ec59007_1512_1_2359 :
    Nat :=
  Nat.add ec59007_1512_1_2191 ec59007_1512_1_2223

@[reducible] noncomputable def ec59007_1512_1_2360 :
    Nat :=
  Nat.add ec59007_1512_1_2195 ec59007_1512_1_2229

@[reducible] noncomputable def ec59007_1512_1_2361 :
    Nat :=
  Nat.add ec59007_1512_1_2215 ec59007_1512_1_2275

@[reducible] noncomputable def ec59007_1512_1_2362 :
    Nat :=
  Nat.add ec59007_1512_1_2218 ec59007_1512_1_2282

@[reducible] noncomputable def ec59007_1512_1_2363 :
    Nat :=
  Nat.add ec59007_1512_1_2214 ec59007_1512_1_2293

@[reducible] noncomputable def ec59007_1512_1_2364 :
    Nat :=
  Nat.add ec59007_1512_1_2252 ec59007_1512_1_2286

@[reducible] noncomputable def ec59007_1512_1_2371 :
    Nat :=
  Nat.add ec59007_1512_1_2309 ec59007_1512_1_2353

@[reducible] noncomputable def ec59007_1512_1_2374 :
    Nat :=
  Nat.add ec59007_1512_1_2290 ec59007_1512_1_2356

@[reducible] noncomputable def ec59007_1512_1_2375 :
    Nat :=
  Nat.add ec59007_1512_1_2340 ec59007_1512_1_2354

@[reducible] noncomputable def ec59007_1512_1_4079 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_454 p d

@[reducible] noncomputable def ec59007_1512_1_4080 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_198 p i

@[reducible] noncomputable def ec59007_1512_1_4082 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ ec59007_1512_1_601 p r

@[reducible] noncomputable def ec59007_1512_1_4083 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) ↦ ec59007_1512_1_449 p c

@[reducible] noncomputable def ec59007_1512_1_4085 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) ↦ ec59007_1512_1_423 p c

@[reducible] noncomputable def ec59007_1512_1_4087 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → Real → Prop :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_67 p i

@[reducible] noncomputable def ec59007_1512_1_4088 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_424 p d

@[reducible] noncomputable def ec59007_1512_1_4090 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ ec59007_1512_1_581 p r

@[reducible] noncomputable def ec59007_1512_1_4093 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_16 p i

@[reducible] noncomputable def ec59007_1512_1_4101 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_662 p c i

@[reducible] noncomputable def ec59007_1512_1_4102 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r c d : Nat) ↦ ec59007_1512_1_1272 r c d

@[reducible] noncomputable def ec59007_1512_1_4109 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_700 p r c

@[reducible] noncomputable def ec59007_1512_1_4114 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_661 p d i

@[reducible] noncomputable def ec59007_1512_1_4117 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_715 p r c

@[reducible] noncomputable def ec59007_1512_1_4119 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_671 r c d

@[reducible] noncomputable def ec59007_1512_1_4124 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_743 p r c

@[reducible] noncomputable def ec59007_1512_1_4127 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_1107 p r c d

@[reducible] noncomputable def ec59007_1512_1_4128 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_842 p r c d

@[reducible] noncomputable def ec59007_1512_1_4129 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_835 p r c d

@[reducible] noncomputable def ec59007_1512_1_4130 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_790 p r c d

@[reducible] noncomputable def ec59007_1512_1_4131 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_804 p r c d

@[reducible] noncomputable def ec59007_1512_1_4132 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_833 p r c d

@[reducible] noncomputable def ec59007_1512_1_4134 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec59007_1512_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1346 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4138 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1511 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4142 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1502 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4147 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec59007_1512_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_916 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4150 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_927 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4161 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_84) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1347 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4164 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1635 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4176 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4080 p i

@[reducible] noncomputable def ec59007_1512_1_4177 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4093 p i

@[reducible] noncomputable def ec59007_1512_1_4178 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) ↦ ec59007_1512_1_4085 p c

@[reducible] noncomputable def ec59007_1512_1_4184 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4101 p c i

@[reducible] noncomputable def ec59007_1512_1_4187 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_4088 p d

@[reducible] noncomputable def ec59007_1512_1_4188 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) ↦ ec59007_1512_1_4085 p c

@[reducible] noncomputable def ec59007_1512_1_4190 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_4079 p d

@[reducible] noncomputable def ec59007_1512_1_4191 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ ec59007_1512_1_4090 p r

@[reducible] noncomputable def ec59007_1512_1_4193 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4093 p i

@[reducible] noncomputable def ec59007_1512_1_4194 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4080 p i

@[reducible] noncomputable def ec59007_1512_1_4197 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ ec59007_1512_1_4082 p r

@[reducible] noncomputable def ec59007_1512_1_4207 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4114 p d i

@[reducible] noncomputable def ec59007_1512_1_4209 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_4117 p r c

@[reducible] noncomputable def ec59007_1512_1_4214 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4102 r c d

@[reducible] noncomputable def ec59007_1512_1_4215 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4119 r c d

@[reducible] noncomputable def ec59007_1512_1_4216 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_4124 p r c

@[reducible] noncomputable def ec59007_1512_1_4219 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_4109 p r c

@[reducible] noncomputable def ec59007_1512_1_4225 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4132 p r c d

@[reducible] noncomputable def ec59007_1512_1_4226 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4130 p r c d

@[reducible] noncomputable def ec59007_1512_1_4227 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4131 p r c d

@[reducible] noncomputable def ec59007_1512_1_4228 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4129 p r c d

@[reducible] noncomputable def ec59007_1512_1_4229 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4127 p r c d

@[reducible] noncomputable def ec59007_1512_1_4230 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4128 p r c d

@[reducible] noncomputable def ec59007_1512_1_4241 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec59007_1512_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4147 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4242 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4142 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4246 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4150 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4251 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4164 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4257 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_84) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4161 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4259 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec59007_1512_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4134 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4262 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4138 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4274 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4194 p i

@[reducible] noncomputable def ec59007_1512_1_4275 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4193 p i

@[reducible] noncomputable def ec59007_1512_1_4276 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_4187 p d

@[reducible] noncomputable def ec59007_1512_1_4280 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4207 p d i

@[reducible] noncomputable def ec59007_1512_1_4285 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ ec59007_1512_1_4191 p r

@[reducible] noncomputable def ec59007_1512_1_4287 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_4187 p d

@[reducible] noncomputable def ec59007_1512_1_4290 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) ↦ ec59007_1512_1_4188 p c

@[reducible] noncomputable def ec59007_1512_1_4291 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ ec59007_1512_1_4197 p r

@[reducible] noncomputable def ec59007_1512_1_4294 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4193 p i

@[reducible] noncomputable def ec59007_1512_1_4297 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4214 r c d

@[reducible] noncomputable def ec59007_1512_1_4300 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_4209 p r c

@[reducible] noncomputable def ec59007_1512_1_4308 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_4219 p r c

@[reducible] noncomputable def ec59007_1512_1_4309 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_4216 p r c

@[reducible] noncomputable def ec59007_1512_1_4312 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4215 r c d

@[reducible] noncomputable def ec59007_1512_1_4313 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4226 p r c d

@[reducible] noncomputable def ec59007_1512_1_4314 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4228 p r c d

@[reducible] noncomputable def ec59007_1512_1_4315 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4229 p r c d

@[reducible] noncomputable def ec59007_1512_1_4317 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4225 p r c d

@[reducible] noncomputable def ec59007_1512_1_4318 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4227 p r c d

@[reducible] noncomputable def ec59007_1512_1_4319 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4230 p r c d

@[reducible] noncomputable def ec59007_1512_1_4321 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec59007_1512_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4241 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4322 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec59007_1512_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4259 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4325 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_84) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4257 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4330 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4262 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4333 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4246 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4347 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4251 p r c d i

@[reducible] noncomputable def ec59007_1512_1_4349 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4242 p r c d i

open OAI.NumberTheory.Transcendence.Tensor

@[reducible] noncomputable def ec59007_1931_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_23 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec59007_1931_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_31 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.mstar (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec59007_1931_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_44 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec59007_1931_1_45 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec59007_1931_1_47 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Finset.card Nat (OAI.NumberTheory.ABC.Effective.Params.primes p)

@[reducible] noncomputable def ec59007_1931_1_58 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_23 p)

@[reducible] noncomputable def ec59007_1931_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_27

@[reducible] noncomputable def ec59007_1931_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_1931_1_29

@[reducible] noncomputable def ec59007_1931_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_1931_1_19

@[reducible] noncomputable def ec59007_1931_1_66 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_17 (OAI.NumberTheory.ABC.Effective.Params.T p)

@[reducible] noncomputable def ec59007_1931_1_67 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec59007_1931_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec59007_1931_1_35

@[reducible] noncomputable def ec59007_1931_1_68 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_17 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec59007_1931_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_11

@[reducible] noncomputable def ec59007_1931_1_71 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_17 (OAI.NumberTheory.ABC.Effective.Params.q p)

@[reducible] noncomputable def ec59007_1931_1_73 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_17 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec59007_1931_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec59007_1931_1_34

@[reducible] noncomputable def ec59007_1931_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec59007_1931_1_9

@[reducible] noncomputable def ec59007_1931_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_1931_1_36

@[reducible] noncomputable def ec59007_1931_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_1931_1_33

@[reducible] noncomputable def ec59007_1931_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_35

@[reducible] noncomputable def ec59007_1931_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec59007_1931_1_38

@[reducible] noncomputable def ec59007_1931_1_83 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1931_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1931_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec59007_1931_1_8

@[reducible] noncomputable def ec59007_1931_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1931_1_8

@[reducible] noncomputable def ec59007_1931_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_1931_1_21

@[reducible] noncomputable def ec59007_1931_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_1931_1_18

@[reducible] noncomputable def ec59007_1931_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec59007_1931_1_7

@[reducible] noncomputable def ec59007_1931_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_20

@[reducible] noncomputable def ec59007_1931_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_90

@[reducible] noncomputable def ec59007_1931_1_94 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_1931_1_44 p)

@[reducible] noncomputable def ec59007_1931_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_90

@[reducible] noncomputable def ec59007_1931_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_82

@[reducible] noncomputable def ec59007_1931_1_101 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_17 (ec59007_1931_1_31 p)

@[reducible] noncomputable def ec59007_1931_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_61

@[reducible] noncomputable def ec59007_1931_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_61

@[reducible] noncomputable def ec59007_1931_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_74

@[reducible] noncomputable def ec59007_1931_1_110 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec59007_1931_1_45 p)

@[reducible] noncomputable def ec59007_1931_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_82

@[reducible] noncomputable def ec59007_1931_1_113 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 90) (ec59007_1931_1_45 p)

@[reducible] noncomputable def ec59007_1931_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_74

@[reducible] noncomputable def ec59007_1931_1_116 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_66 p)

@[reducible] noncomputable def ec59007_1931_1_118 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec59007_1931_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_81) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec59007_1931_1_81

@[reducible] noncomputable def ec59007_1931_1_119 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_73 p)

@[reducible] noncomputable def ec59007_1931_1_120 :
    Nat :=
  ec59007_1931_1_107 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_121 :
    Nat :=
  ec59007_1931_1_93 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_1931_1_87

@[reducible] noncomputable def ec59007_1931_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_81

@[reducible] noncomputable def ec59007_1931_1_124 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_71 p)

@[reducible] noncomputable def ec59007_1931_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_70

@[reducible] noncomputable def ec59007_1931_1_126 :
    Nat :=
  ec59007_1931_1_105 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec59007_1931_1_76

@[reducible] noncomputable def ec59007_1931_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_59

@[reducible] noncomputable def ec59007_1931_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_1931_1_80

@[reducible] noncomputable def ec59007_1931_1_130 :
    Nat :=
  ec59007_1931_1_95 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_131 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_17 (ec59007_1931_1_47 p)

@[reducible] noncomputable def ec59007_1931_1_132 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_68 p)

@[reducible] noncomputable def ec59007_1931_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_1931_1_88

@[reducible] noncomputable def ec59007_1931_1_136 :
    Nat :=
  ec59007_1931_1_111 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_1931_1_79

@[reducible] noncomputable def ec59007_1931_1_140 :
    Nat :=
  ec59007_1931_1_97 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_1931_1_60

@[reducible] noncomputable def ec59007_1931_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1931_1_85

@[reducible] noncomputable def ec59007_1931_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_91

@[reducible] noncomputable def ec59007_1931_1_144 :
    Nat :=
  ec59007_1931_1_104 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_142

@[reducible] noncomputable def ec59007_1931_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_134

@[reducible] noncomputable def ec59007_1931_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_142

@[reducible] noncomputable def ec59007_1931_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_123

@[reducible] noncomputable def ec59007_1931_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_129

@[reducible] noncomputable def ec59007_1931_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_123

@[reducible] noncomputable def ec59007_1931_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_134

@[reducible] noncomputable def ec59007_1931_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_129

@[reducible] noncomputable def ec59007_1931_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_122

@[reducible] noncomputable def ec59007_1931_1_162 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_101 p)

@[reducible] noncomputable def ec59007_1931_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_122

@[reducible] noncomputable def ec59007_1931_1_168 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec59007_1931_1_132 p)

@[reducible] noncomputable def ec59007_1931_1_169 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_1931_1_119 p)

@[reducible] noncomputable def ec59007_1931_1_170 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_131 p)

@[reducible] noncomputable def ec59007_1931_1_171 :
    Nat :=
  ec59007_1931_1_148 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1931_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1931_1_142

@[reducible] noncomputable def ec59007_1931_1_176 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1931_1_119 p)

@[reducible] noncomputable def ec59007_1931_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_1931_1_139

@[reducible] noncomputable def ec59007_1931_1_179 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec59007_1931_1_121

@[reducible] noncomputable def ec59007_1931_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_1931_1_141

@[reducible] noncomputable def ec59007_1931_1_181 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_1931_1_140

@[reducible] noncomputable def ec59007_1931_1_183 :
    Nat :=
  ec59007_1931_1_157 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_184 :
    Nat :=
  ec59007_1931_1_95 ec59007_1931_1_7

@[reducible] noncomputable def ec59007_1931_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_143

@[reducible] noncomputable def ec59007_1931_1_187 :
    Nat :=
  ec59007_1931_1_152 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_189 :
    Nat :=
  ec59007_1931_1_166 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_128

@[reducible] noncomputable def ec59007_1931_1_191 :
    Nat :=
  ec59007_1931_1_153 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_192 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_1931_1_132 p)

@[reducible] noncomputable def ec59007_1931_1_193 :
    Nat :=
  ec59007_1931_1_154 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec59007_1931_1_127

@[reducible] noncomputable def ec59007_1931_1_195 :
    Nat :=
  ec59007_1931_1_111 ec59007_1931_1_38

@[reducible] noncomputable def ec59007_1931_1_196 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_1931_1_120

@[reducible] noncomputable def ec59007_1931_1_197 :
    Nat :=
  ec59007_1931_1_107 ec59007_1931_1_34

@[reducible] noncomputable def ec59007_1931_1_198 :
    Nat :=
  ec59007_1931_1_149 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_125

@[reducible] noncomputable def ec59007_1931_1_200 :
    Nat :=
  ec59007_1931_1_155 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_201 :
    Nat :=
  ec59007_1931_1_97 ec59007_1931_1_38

@[reducible] noncomputable def ec59007_1931_1_202 :
    Nat :=
  ec59007_1931_1_161 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_203 :
    Nat :=
  ec59007_1931_1_104 ec59007_1931_1_19

@[reducible] noncomputable def ec59007_1931_1_207 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1931_1_119 p)

@[reducible] noncomputable def ec59007_1931_1_208 :
    Nat :=
  ec59007_1931_1_105 ec59007_1931_1_19

@[reducible] noncomputable def ec59007_1931_1_209 :
    Nat :=
  ec59007_1931_1_158 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_210 :
    Nat :=
  ec59007_1931_1_114 ec59007_1931_1_34

@[reducible] noncomputable def ec59007_1931_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec59007_1931_1_123 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123

@[reducible] noncomputable def ec59007_1931_1_213 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1931_1_130

@[reducible] noncomputable def ec59007_1931_1_214 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_178

@[reducible] noncomputable def ec59007_1931_1_215 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_178

@[reducible] noncomputable def ec59007_1931_1_216 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_180

@[reducible] noncomputable def ec59007_1931_1_217 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_194

@[reducible] noncomputable def ec59007_1931_1_218 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_180

@[reducible] noncomputable def ec59007_1931_1_219 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_194

@[reducible] noncomputable def ec59007_1931_1_220 :
    Nat :=
  Nat.mul (nat_lit 2) ec59007_1931_1_203

@[reducible] noncomputable def ec59007_1931_1_221 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_1931_1_187

@[reducible] noncomputable def ec59007_1931_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 269375752548469733642188806817242869432))

@[reducible] noncomputable def ec59007_1931_1_224 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_1931_1_191

@[reducible] noncomputable def ec59007_1931_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec59007_1931_1_226 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1931_1_195

@[reducible] noncomputable def ec59007_1931_1_227 :
    Nat :=
  ec59007_1931_1_215 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_228 :
    Nat :=
  ec59007_1931_1_157 ec59007_1931_1_18

@[reducible] noncomputable def ec59007_1931_1_229 :
    Nat :=
  ec59007_1931_1_155 ec59007_1931_1_35

@[reducible] noncomputable def ec59007_1931_1_230 :
    Nat :=
  ec59007_1931_1_218 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_231 :
    Nat :=
  ec59007_1931_1_153 ec59007_1931_1_35

@[reducible] noncomputable def ec59007_1931_1_232 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_1931_1_189

@[reducible] noncomputable def ec59007_1931_1_233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 269375752548469733642188806817242868240))

@[reducible] noncomputable def ec59007_1931_1_234 :
    Nat :=
  Nat.mul (nat_lit 20493) ec59007_1931_1_193

@[reducible] noncomputable def ec59007_1931_1_235 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_1931_1_171

@[reducible] noncomputable def ec59007_1931_1_236 :
    Nat :=
  ec59007_1931_1_158 ec59007_1931_1_33

@[reducible] noncomputable def ec59007_1931_1_237 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1476))

@[reducible] noncomputable def ec59007_1931_1_238 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1931_1_200

@[reducible] noncomputable def ec59007_1931_1_240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

@[reducible] noncomputable def ec59007_1931_1_241 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_1931_1_200

@[reducible] noncomputable def ec59007_1931_1_242 :
    Nat :=
  ec59007_1931_1_214 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_190

@[reducible] noncomputable def ec59007_1931_1_244 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1931_1_197

@[reducible] noncomputable def ec59007_1931_1_245 :
    Nat :=
  ec59007_1931_1_148 ec59007_1931_1_8

@[reducible] noncomputable def ec59007_1931_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec59007_1931_1_247 :
    Nat :=
  ec59007_1931_1_216 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_248 :
    Nat :=
  ec59007_1931_1_152 ec59007_1931_1_8

@[reducible] noncomputable def ec59007_1931_1_249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13468629171098458153212866553412075632640))

@[reducible] noncomputable def ec59007_1931_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec59007_1931_1_251 :
    Nat :=
  ec59007_1931_1_149 ec59007_1931_1_18

@[reducible] noncomputable def ec59007_1931_1_252 :
    Nat :=
  ec59007_1931_1_219 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_254 :
    Nat :=
  ec59007_1931_1_217 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_255 :
    Nat :=
  ec59007_1931_1_166 ec59007_1931_1_21

@[reducible] noncomputable def ec59007_1931_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_186

@[reducible] noncomputable def ec59007_1931_1_257 :
    Nat :=
  ec59007_1931_1_161 ec59007_1931_1_21

@[reducible] noncomputable def ec59007_1931_1_258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec59007_1931_1_259 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960))

@[reducible] noncomputable def ec59007_1931_1_260 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1931_1_208

@[reducible] noncomputable def ec59007_1931_1_261 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_1931_1_183

@[reducible] noncomputable def ec59007_1931_1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec59007_1931_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_199

@[reducible] noncomputable def ec59007_1931_1_264 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec59007_1931_1_265 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec59007_1931_1_266 :
    Nat :=
  ec59007_1931_1_154 ec59007_1931_1_33

@[reducible] noncomputable def ec59007_1931_1_267 :
    Nat → Nat :=
  Nat.add ec59007_1931_1_221

@[reducible] noncomputable def ec59007_1931_1_269 :
    Nat → Nat :=
  Nat.add ec59007_1931_1_224

@[reducible] noncomputable def ec59007_1931_1_271 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_116 p) (ec59007_1931_1_45 p)

@[reducible] noncomputable def ec59007_1931_1_275 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec59007_1931_1_213

@[reducible] noncomputable def ec59007_1931_1_277 :
    Nat → Nat :=
  Nat.add ec59007_1931_1_231

@[reducible] noncomputable def ec59007_1931_1_281 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_1931_1_247

@[reducible] noncomputable def ec59007_1931_1_282 :
    Nat :=
  ec59007_1931_1_155 ec59007_1931_1_81

@[reducible] noncomputable def ec59007_1931_1_283 :
    Nat :=
  ec59007_1931_1_277 (nat_lit 0)

@[reducible] noncomputable def ec59007_1931_1_284 :
    Nat :=
  ec59007_1931_1_218 ec59007_1931_1_29

@[reducible] noncomputable def ec59007_1931_1_285 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1931_1_251

@[reducible] noncomputable def ec59007_1931_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_263

@[reducible] noncomputable def ec59007_1931_1_287 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1931_1_229

@[reducible] noncomputable def ec59007_1931_1_288 :
    Nat :=
  ec59007_1931_1_214 ec59007_1931_1_36

@[reducible] noncomputable def ec59007_1931_1_289 :
    Nat :=
  ec59007_1931_1_154 ec59007_1931_1_80

@[reducible] noncomputable def ec59007_1931_1_290 :
    Nat :=
  ec59007_1931_1_153 ec59007_1931_1_81

@[reducible] noncomputable def ec59007_1931_1_291 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1931_1_227

@[reducible] noncomputable def ec59007_1931_1_292 :
    Nat :=
  ec59007_1931_1_157 ec59007_1931_1_88

@[reducible] noncomputable def ec59007_1931_1_293 :
    Nat :=
  ec59007_1931_1_215 ec59007_1931_1_36

@[reducible] noncomputable def ec59007_1931_1_294 :
    Nat :=
  ec59007_1931_1_158 ec59007_1931_1_80

@[reducible] noncomputable def ec59007_1931_1_295 :
    Nat :=
  ec59007_1931_1_161 ec59007_1931_1_87

@[reducible] noncomputable def ec59007_1931_1_296 :
    Nat :=
  ec59007_1931_1_216 ec59007_1931_1_29

@[reducible] noncomputable def ec59007_1931_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_256

@[reducible] noncomputable def ec59007_1931_1_298 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1931_1_231

@[reducible] noncomputable def ec59007_1931_1_299 :
    Nat :=
  ec59007_1931_1_219 ec59007_1931_1_9

@[reducible] noncomputable def ec59007_1931_1_300 :
    Nat :=
  Nat.mul (nat_lit 439875) ec59007_1931_1_242

@[reducible] noncomputable def ec59007_1931_1_301 :
    Nat :=
  Nat.mul (nat_lit 20493) ec59007_1931_1_247

@[reducible] noncomputable def ec59007_1931_1_302 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_162 p) ec59007_1931_1_48

@[reducible] noncomputable def ec59007_1931_1_303 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_1931_1_252

@[reducible] noncomputable def ec59007_1931_1_305 :
    Nat :=
  ec59007_1931_1_152 ec59007_1931_1_85

@[reducible] noncomputable def ec59007_1931_1_306 :
    Nat :=
  ec59007_1931_1_166 ec59007_1931_1_87

@[reducible] noncomputable def ec59007_1931_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_243

@[reducible] noncomputable def ec59007_1931_1_308 :
    Nat :=
  ec59007_1931_1_149 ec59007_1931_1_88

@[reducible] noncomputable def ec59007_1931_1_309 :
    Nat :=
  Nat.mul (nat_lit 594) ec59007_1931_1_228

@[reducible] noncomputable def ec59007_1931_1_310 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_1931_1_245

@[reducible] noncomputable def ec59007_1931_1_311 :
    Nat :=
  Nat.mul (nat_lit 7) ec59007_1931_1_227

@[reducible] noncomputable def ec59007_1931_1_312 :
    Nat :=
  ec59007_1931_1_217 ec59007_1931_1_9

@[reducible] noncomputable def ec59007_1931_1_313 :
    Nat :=
  ec59007_1931_1_148 ec59007_1931_1_85

@[reducible] noncomputable def ec59007_1931_1_317 :
    Nat :=
  ec59007_1931_1_24 ec59007_1931_1_260

@[reducible] noncomputable def ec59007_1931_1_318 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_138 (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec59007_1931_1_319 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec59007_1931_1_238

@[reducible] noncomputable def ec59007_1931_1_320 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_274 (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec59007_1931_1_321 :
    Nat :=
  ec59007_1931_1_219 ec59007_1931_1_76

@[reducible] noncomputable def ec59007_1931_1_322 :
    Nat :=
  ec59007_1931_1_214 ec59007_1931_1_79

@[reducible] noncomputable def ec59007_1931_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_297

@[reducible] noncomputable def ec59007_1931_1_324 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1931_1_306

@[reducible] noncomputable def ec59007_1931_1_325 :
    Nat :=
  ec59007_1931_1_217 ec59007_1931_1_76

@[reducible] noncomputable def ec59007_1931_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_307

@[reducible] noncomputable def ec59007_1931_1_327 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1931_1_290

@[reducible] noncomputable def ec59007_1931_1_328 :
    Nat :=
  ec59007_1931_1_216 ec59007_1931_1_60

@[reducible] noncomputable def ec59007_1931_1_330 :
    Nat :=
  ec59007_1931_1_218 ec59007_1931_1_60

@[reducible] noncomputable def ec59007_1931_1_331 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_1931_1_295

@[reducible] noncomputable def ec59007_1931_1_332 :
    Nat :=
  Nat.add ec59007_1931_1_288 (nat_lit 0)

@[reducible] noncomputable def ec59007_1931_1_333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_286

@[reducible] noncomputable def ec59007_1931_1_334 :
    Nat :=
  ec59007_1931_1_215 ec59007_1931_1_79

@[reducible] noncomputable def ec59007_1931_1_335 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_1931_1_289

@[reducible] noncomputable def ec59007_1931_1_336 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1931_1_282

@[reducible] noncomputable def ec59007_1931_1_337 :
    Nat :=
  Nat.mul (nat_lit 12800) ec59007_1931_1_294

@[reducible] noncomputable def ec59007_1931_1_338 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_1931_1_313

@[reducible] noncomputable def ec59007_1931_1_339 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_1931_1_308

@[reducible] noncomputable def ec59007_1931_1_343 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_318 p)

@[reducible] noncomputable def ec59007_1931_1_344 :
    Nat :=
  ec59007_1931_1_4 ec59007_1931_1_283

@[reducible] noncomputable def ec59007_1931_1_345 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4370077)) ec59007_1931_1_291

@[reducible] noncomputable def ec59007_1931_1_350 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_1931_1_334

@[reducible] noncomputable def ec59007_1931_1_351 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_274 (ec59007_1931_1_68 p)

@[reducible] noncomputable def ec59007_1931_1_352 :
    Nat :=
  ec59007_1931_1_216 ec59007_1931_1_141

@[reducible] noncomputable def ec59007_1931_1_353 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_1931_1_322

@[reducible] noncomputable def ec59007_1931_1_354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_323

@[reducible] noncomputable def ec59007_1931_1_355 :
    Nat :=
  ec59007_1931_1_218 ec59007_1931_1_141

@[reducible] noncomputable def ec59007_1931_1_356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_326

@[reducible] noncomputable def ec59007_1931_1_357 :
    Nat :=
  ec59007_1931_1_219 ec59007_1931_1_127

@[reducible] noncomputable def ec59007_1931_1_358 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_274 (ec59007_1931_1_73 p)

@[reducible] noncomputable def ec59007_1931_1_359 :
    Nat :=
  ec59007_1931_1_215 ec59007_1931_1_139

@[reducible] noncomputable def ec59007_1931_1_360 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1931_1_325

@[reducible] noncomputable def ec59007_1931_1_361 :
    Nat :=
  ec59007_1931_1_217 ec59007_1931_1_127

@[reducible] noncomputable def ec59007_1931_1_362 :
    Nat :=
  Nat.mul (nat_lit 1280) ec59007_1931_1_330

@[reducible] noncomputable def ec59007_1931_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_333

@[reducible] noncomputable def ec59007_1931_1_364 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec59007_1931_1_332

@[reducible] noncomputable def ec59007_1931_1_365 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_135 (OAI.NumberTheory.Transcendence.Tensor.Flat.width (OAI.NumberTheory.ABC.Cost.Scene.sites (OAI.NumberTheory.ABC.Scale.scene (OAI.NumberTheory.ABC.Effective.Params.σ p)))) ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_356

@[reducible] noncomputable def ec59007_1931_1_367 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_320 p ec59007_1931_1_89

@[reducible] noncomputable def ec59007_1931_1_368 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_1931_1_359

@[reducible] noncomputable def ec59007_1931_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_354

@[reducible] noncomputable def ec59007_1931_1_370 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1931_1_361

@[reducible] noncomputable def ec59007_1931_1_372 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1931_1_355

@[reducible] noncomputable def ec59007_1931_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_363

@[reducible] noncomputable def ec59007_1931_1_375 :
    Nat :=
  Nat.add ec59007_1931_1_210 ec59007_1931_1_196

@[reducible] noncomputable def ec59007_1931_1_376 :
    Nat :=
  Nat.add ec59007_1931_1_179 ec59007_1931_1_184

@[reducible] noncomputable def ec59007_1931_1_377 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_1931_1_352

@[reducible] noncomputable def ec59007_1931_1_378 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_320 p ec59007_1931_1_63

@[reducible] noncomputable def ec59007_1931_1_380 :
    Nat :=
  Nat.add ec59007_1931_1_220 ec59007_1931_1_126

@[reducible] noncomputable def ec59007_1931_1_381 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_274 (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1931_1_62

@[reducible] noncomputable def ec59007_1931_1_382 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_1931_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec59007_1931_1_33 ec59007_1931_1_50 ec59007_1931_1_250

@[reducible] noncomputable def ec59007_1931_1_383 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_365 p)

@[reducible] noncomputable def ec59007_1931_1_384 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_20 ec59007_1931_1_46 ec59007_1931_1_223

@[reducible] noncomputable def ec59007_1931_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_27 ec59007_1931_1_46 ec59007_1931_1_233

@[reducible] noncomputable def ec59007_1931_1_386 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_274 (ec59007_1931_1_23 p) ec59007_1931_1_64

@[reducible] noncomputable def ec59007_1931_1_387 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1931_1_8) :=
  ec59007_1931_1_83 ec59007_1931_1_49 ec59007_1931_1_265

@[reducible] noncomputable def ec59007_1931_1_388 :
    Nat :=
  ec59007_1931_1_4 ec59007_1931_1_360

@[reducible] noncomputable def ec59007_1931_1_389 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_11 ec59007_1931_1_46 ec59007_1931_1_249

@[reducible] noncomputable def ec59007_1931_1_390 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_1931_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_1931_1_29 ec59007_1931_1_49 ec59007_1931_1_262

@[reducible] noncomputable def ec59007_1931_1_392 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_343 p) ec59007_1931_1_46

@[reducible] noncomputable def ec59007_1931_1_393 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_378 p)

@[reducible] noncomputable def ec59007_1931_1_394 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_381 p)

@[reducible] noncomputable def ec59007_1931_1_395 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_367 p)

@[reducible] noncomputable def ec59007_1931_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_369

@[reducible] noncomputable def ec59007_1931_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_366

@[reducible] noncomputable def ec59007_1931_1_398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_374

@[reducible] noncomputable def ec59007_1931_1_399 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_386 p)

@[reducible] noncomputable def ec59007_1931_1_400 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_351 p ec59007_1931_1_75

@[reducible] noncomputable def ec59007_1931_1_401 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_358 p ec59007_1931_1_78

@[reducible] noncomputable def ec59007_1931_1_402 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_358 p ec59007_1931_1_72

@[reducible] noncomputable def ec59007_1931_1_403 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_351 p ec59007_1931_1_65

@[reducible] noncomputable def ec59007_1931_1_405 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec59007_1931_1_401 p)

@[reducible] noncomputable def ec59007_1931_1_408 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1931_1_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_83 (ec59007_1931_1_119 p) ec59007_1931_1_265

@[reducible] noncomputable def ec59007_1931_1_410 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_398

@[reducible] noncomputable def ec59007_1931_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_396

@[reducible] noncomputable def ec59007_1931_1_414 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec59007_1931_1_403 p)

@[reducible] noncomputable def ec59007_1931_1_415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_397

@[reducible] noncomputable def ec59007_1931_1_422 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_401 p)

@[reducible] noncomputable def ec59007_1931_1_423 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_402 p)

@[reducible] noncomputable def ec59007_1931_1_424 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_1931_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_1931_1_36 ec59007_1931_1_159 ec59007_1931_1_259

@[reducible] noncomputable def ec59007_1931_1_426 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_400 p)

@[reducible] noncomputable def ec59007_1931_1_427 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_403 p)

@[reducible] noncomputable def ec59007_1931_1_428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_35) :=
  ec59007_1931_1_67 ec59007_1931_1_159 ec59007_1931_1_258

@[reducible] noncomputable def ec59007_1931_1_430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_415

@[reducible] noncomputable def ec59007_1931_1_431 :
    Nat :=
  Nat.add ec59007_1931_1_305 ec59007_1931_1_245

@[reducible] noncomputable def ec59007_1931_1_432 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_405 p)

@[reducible] noncomputable def ec59007_1931_1_433 :
    Nat :=
  Nat.add ec59007_1931_1_298 ec59007_1931_1_224

@[reducible] noncomputable def ec59007_1931_1_434 :
    Nat :=
  Nat.add ec59007_1931_1_248 ec59007_1931_1_313

@[reducible] noncomputable def ec59007_1931_1_435 :
    Nat :=
  ec59007_1931_1_277 ec59007_1931_1_282

@[reducible] noncomputable def ec59007_1931_1_436 :
    Nat :=
  Nat.add ec59007_1931_1_282 ec59007_1931_1_229

@[reducible] noncomputable def ec59007_1931_1_437 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_16 (ec59007_1931_1_402 p)

@[reducible] noncomputable def ec59007_1931_1_438 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_412

@[reducible] noncomputable def ec59007_1931_1_439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_410

@[reducible] noncomputable def ec59007_1931_1_440 :
    Nat :=
  Nat.add ec59007_1931_1_261 ec59007_1931_1_285

@[reducible] noncomputable def ec59007_1931_1_441 :
    Nat :=
  Nat.add ec59007_1931_1_290 ec59007_1931_1_229

@[reducible] noncomputable def ec59007_1931_1_442 :
    Nat :=
  ec59007_1931_1_267 ec59007_1931_1_310

@[reducible] noncomputable def ec59007_1931_1_443 :
    Nat :=
  ec59007_1931_1_269 ec59007_1931_1_287

@[reducible] noncomputable def ec59007_1931_1_444 :
    Nat :=
  ec59007_1931_1_277 ec59007_1931_1_290

@[reducible] noncomputable def ec59007_1931_1_445 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_414 p)

@[reducible] noncomputable def ec59007_1931_1_446 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_423 p)

@[reducible] noncomputable def ec59007_1931_1_448 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1931_1_427 p)

@[reducible] noncomputable def ec59007_1931_1_449 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec59007_1931_1_422 p)

@[reducible] noncomputable def ec59007_1931_1_450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_439

@[reducible] noncomputable def ec59007_1931_1_451 :
    Nat :=
  Nat.add ec59007_1931_1_234 ec59007_1931_1_337

@[reducible] noncomputable def ec59007_1931_1_452 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_437 p)

@[reducible] noncomputable def ec59007_1931_1_453 :
    Nat :=
  ec59007_1931_1_267 ec59007_1931_1_338

@[reducible] noncomputable def ec59007_1931_1_454 :
    Nat :=
  Nat.add ec59007_1931_1_232 ec59007_1931_1_331

@[reducible] noncomputable def ec59007_1931_1_455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_430

@[reducible] noncomputable def ec59007_1931_1_456 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_438

@[reducible] noncomputable def ec59007_1931_1_457 :
    Nat :=
  Nat.add ec59007_1931_1_324 ec59007_1931_1_257

@[reducible] noncomputable def ec59007_1931_1_459 :
    Nat :=
  Nat.add ec59007_1931_1_335 ec59007_1931_1_236

@[reducible] noncomputable def ec59007_1931_1_460 :
    Nat :=
  Nat.add ec59007_1931_1_327 ec59007_1931_1_224

@[reducible] noncomputable def ec59007_1931_1_461 :
    Nat :=
  ec59007_1931_1_269 ec59007_1931_1_336

@[reducible] noncomputable def ec59007_1931_1_462 :
    Nat :=
  ec59007_1931_1_4 ec59007_1931_1_441

@[reducible] noncomputable def ec59007_1931_1_463 :
    Nat :=
  ec59007_1931_1_0 ec59007_1931_1_431

@[reducible] noncomputable def ec59007_1931_1_464 :
    Nat :=
  ec59007_1931_1_4 ec59007_1931_1_435

@[reducible] noncomputable def ec59007_1931_1_465 :
    Nat :=
  ec59007_1931_1_4 ec59007_1931_1_444

@[reducible] noncomputable def ec59007_1931_1_466 :
    Nat :=
  ec59007_1931_1_4 ec59007_1931_1_436

@[reducible] noncomputable def ec59007_1931_1_467 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec59007_1931_1_440

@[reducible] noncomputable def ec59007_1931_1_468 :
    Nat → Nat :=
  Nat.add ec59007_1931_1_461

@[reducible] noncomputable def ec59007_1931_1_469 :
    Nat :=
  ec59007_1931_1_0 ec59007_1931_1_434

@[reducible] noncomputable def ec59007_1931_1_470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_450

@[reducible] noncomputable def ec59007_1931_1_471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_456

@[reducible] noncomputable def ec59007_1931_1_473 :
    Nat :=
  Nat.add ec59007_1931_1_309 ec59007_1931_1_339

@[reducible] noncomputable def ec59007_1931_1_474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_455

@[reducible] noncomputable def ec59007_1931_1_475 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_138 (ec59007_1931_1_400 p)

@[reducible] noncomputable def ec59007_1931_1_476 :
    Nat :=
  ec59007_1931_1_10 ec59007_1931_1_451

@[reducible] noncomputable def ec59007_1931_1_477 :
    Nat :=
  ec59007_1931_1_0 ec59007_1931_1_457

@[reducible] noncomputable def ec59007_1931_1_478 :
    Nat :=
  ec59007_1931_1_32 ec59007_1931_1_459

@[reducible] noncomputable def ec59007_1931_1_479 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec59007_1931_1_454

@[reducible] noncomputable def ec59007_1931_1_480 :
    Nat :=
  Nat.add ec59007_1931_1_353 ec59007_1931_1_311

@[reducible] noncomputable def ec59007_1931_1_481 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_1931_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_1931_1_60 ec59007_1931_1_50 ec59007_1931_1_390

@[reducible] noncomputable def ec59007_1931_1_482 :
    Nat :=
  Nat.add ec59007_1931_1_301 ec59007_1931_1_362

@[reducible] noncomputable def ec59007_1931_1_483 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_403 p) ec59007_1931_1_150

@[reducible] noncomputable def ec59007_1931_1_484 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_1931_1_80) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec59007_1931_1_80 ec59007_1931_1_52 ec59007_1931_1_382

@[reducible] noncomputable def ec59007_1931_1_485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_474

@[reducible] noncomputable def ec59007_1931_1_487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_470

@[reducible] noncomputable def ec59007_1931_1_488 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_471

@[reducible] noncomputable def ec59007_1931_1_489 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_138 ec59007_1931_1_373 (ec59007_1931_1_101 p)

@[reducible] noncomputable def ec59007_1931_1_491 :
    Nat :=
  ec59007_1931_1_4 ec59007_1931_1_473

@[reducible] noncomputable def ec59007_1931_1_492 :
    Nat :=
  Nat.add ec59007_1931_1_321 ec59007_1931_1_357

@[reducible] noncomputable def ec59007_1931_1_493 :
    Nat :=
  Nat.add ec59007_1931_1_300 ec59007_1931_1_368

@[reducible] noncomputable def ec59007_1931_1_494 :
    Nat :=
  Nat.add ec59007_1931_1_303 ec59007_1931_1_370

@[reducible] noncomputable def ec59007_1931_1_495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_488

@[reducible] noncomputable def ec59007_1931_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_485

@[reducible] noncomputable def ec59007_1931_1_497 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_487

@[reducible] noncomputable def ec59007_1931_1_498 :
    Nat :=
  Nat.add ec59007_1931_1_281 ec59007_1931_1_372

@[reducible] noncomputable def ec59007_1931_1_499 :
    Nat :=
  ec59007_1931_1_4 ec59007_1931_1_482

@[reducible] noncomputable def ec59007_1931_1_501 :
    Nat :=
  Nat.add ec59007_1931_1_317 ec59007_1931_1_380

@[reducible] noncomputable def ec59007_1931_1_502 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec59007_1931_1_480

@[reducible] noncomputable def ec59007_1931_1_503 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_489 p)

@[reducible] noncomputable def ec59007_1931_1_506 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_503 p)

@[reducible] noncomputable def ec59007_1931_1_507 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_497

@[reducible] noncomputable def ec59007_1931_1_508 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_16 (ec59007_1931_1_489 p)

@[reducible] noncomputable def ec59007_1931_1_509 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_475 p ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_496

@[reducible] noncomputable def ec59007_1931_1_511 :
    Nat :=
  Nat.add ec59007_1931_1_377 ec59007_1931_1_328

@[reducible] noncomputable def ec59007_1931_1_512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_495

@[reducible] noncomputable def ec59007_1931_1_513 :
    Nat :=
  ec59007_1931_1_32 ec59007_1931_1_498

@[reducible] noncomputable def ec59007_1931_1_515 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec59007_1931_1_503 p)

@[reducible] noncomputable def ec59007_1931_1_516 :
    Nat :=
  ec59007_1931_1_10 ec59007_1931_1_493

@[reducible] noncomputable def ec59007_1931_1_517 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_510

@[reducible] noncomputable def ec59007_1931_1_518 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_1931_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec59007_1931_1_18 ec59007_1931_1_391 ec59007_1931_1_264

@[reducible] noncomputable def ec59007_1931_1_519 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_512

@[reducible] noncomputable def ec59007_1931_1_520 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec59007_1931_1_489 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec59007_1931_1_521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec59007_1931_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec59007_1931_1_38 ec59007_1931_1_391 ec59007_1931_1_225

@[reducible] noncomputable def ec59007_1931_1_522 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_507

@[reducible] noncomputable def ec59007_1931_1_523 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_35) :=
  ec59007_1931_1_67 ec59007_1931_1_391 ec59007_1931_1_258

@[reducible] noncomputable def ec59007_1931_1_524 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_508 p)

@[reducible] noncomputable def ec59007_1931_1_525 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_304 (ec59007_1931_1_437 p)

@[reducible] noncomputable def ec59007_1931_1_529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_519

@[reducible] noncomputable def ec59007_1931_1_530 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec59007_1931_1_524 p)

@[reducible] noncomputable def ec59007_1931_1_532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_522

@[reducible] noncomputable def ec59007_1931_1_533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_517

@[reducible] noncomputable def ec59007_1931_1_535 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_1931_1_21) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec59007_1931_1_21 (ec59007_1931_1_422 p) ec59007_1931_1_240

@[reducible] noncomputable def ec59007_1931_1_536 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_138 ec59007_1931_1_379 (ec59007_1931_1_318 p)

@[reducible] noncomputable def ec59007_1931_1_537 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484

@[reducible] noncomputable def ec59007_1931_1_542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_533

@[reducible] noncomputable def ec59007_1931_1_543 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_529

@[reducible] noncomputable def ec59007_1931_1_547 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_532

@[reducible] noncomputable def ec59007_1931_1_548 :
    Nat :=
  ec59007_1931_1_468 ec59007_1931_1_319

@[reducible] noncomputable def ec59007_1931_1_549 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_536 p)

@[reducible] noncomputable def ec59007_1931_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_543

@[reducible] noncomputable def ec59007_1931_1_552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_542

@[reducible] noncomputable def ec59007_1931_1_553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_547

@[reducible] noncomputable def ec59007_1931_1_554 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_138 (ec59007_1931_1_365 p) ec59007_1931_1_371

@[reducible] noncomputable def ec59007_1931_1_557 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_1931_1_141) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_1931_1_141 ec59007_1931_1_48 ec59007_1931_1_481

@[reducible] noncomputable def ec59007_1931_1_559 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_1931_1_82 ec59007_1931_1_521

@[reducible] noncomputable def ec59007_1931_1_561 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1931_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1931_1_85) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec59007_1931_1_85 ec59007_1931_1_526

@[reducible] noncomputable def ec59007_1931_1_563 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_551

@[reducible] noncomputable def ec59007_1931_1_565 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_552

@[reducible] noncomputable def ec59007_1931_1_566 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_553

@[reducible] noncomputable def ec59007_1931_1_567 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_554 p)

@[reducible] noncomputable def ec59007_1931_1_568 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_565

@[reducible] noncomputable def ec59007_1931_1_569 :
    Nat :=
  Nat.add ec59007_1931_1_492 ec59007_1931_1_312

@[reducible] noncomputable def ec59007_1931_1_570 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_566

@[reducible] noncomputable def ec59007_1931_1_571 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_329 (ec59007_1931_1_489 p)

@[reducible] noncomputable def ec59007_1931_1_572 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_563

@[reducible] noncomputable def ec59007_1931_1_573 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_304 (ec59007_1931_1_508 p)

@[reducible] noncomputable def ec59007_1931_1_574 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_1931_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec59007_1931_1_19 (ec59007_1931_1_101 p) (ec59007_1931_1_520 p)

@[reducible] noncomputable def ec59007_1931_1_575 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_1931_1_88) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec59007_1931_1_88 ec59007_1931_1_52 ec59007_1931_1_518

@[reducible] noncomputable def ec59007_1931_1_576 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_81) :=
  ec59007_1931_1_118 ec59007_1931_1_48 ec59007_1931_1_523

@[reducible] noncomputable def ec59007_1931_1_577 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_572

@[reducible] noncomputable def ec59007_1931_1_579 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_568

@[reducible] noncomputable def ec59007_1931_1_580 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_570

@[reducible] noncomputable def ec59007_1931_1_582 :
    Nat :=
  Nat.add ec59007_1931_1_511 ec59007_1931_1_284

@[reducible] noncomputable def ec59007_1931_1_585 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_573 p)

@[reducible] noncomputable def ec59007_1931_1_586 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec59007_1931_1_9) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) ec59007_1931_1_9 (ec59007_1931_1_503 p) ec59007_1931_1_237

@[reducible] noncomputable def ec59007_1931_1_587 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_16 (ec59007_1931_1_571 p)

@[reducible] noncomputable def ec59007_1931_1_588 :
    Nat :=
  ec59007_1931_1_4 ec59007_1931_1_569

@[reducible] noncomputable def ec59007_1931_1_589 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_577

@[reducible] noncomputable def ec59007_1931_1_590 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_579

@[reducible] noncomputable def ec59007_1931_1_592 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_585 p)

@[reducible] noncomputable def ec59007_1931_1_593 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_138 (ec59007_1931_1_554 p)

@[reducible] noncomputable def ec59007_1931_1_594 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_138 (ec59007_1931_1_525 p) ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_580

@[reducible] noncomputable def ec59007_1931_1_596 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec59007_1931_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec59007_1931_1_7 ec59007_1931_1_514 ec59007_1931_1_246

@[reducible] noncomputable def ec59007_1931_1_597 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_1931_1_79) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_1931_1_79 ec59007_1931_1_391 ec59007_1931_1_424

@[reducible] noncomputable def ec59007_1931_1_598 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_426 p) (ec59007_1931_1_452 p)

@[reducible] noncomputable def ec59007_1931_1_599 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_587 p)

@[reducible] noncomputable def ec59007_1931_1_600 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec59007_1931_1_585 p)

@[reducible] noncomputable def ec59007_1931_1_601 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec59007_1931_1_582

@[reducible] noncomputable def ec59007_1931_1_602 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_589

@[reducible] noncomputable def ec59007_1931_1_603 :
    Nat :=
  Nat.add ec59007_1931_1_516 ec59007_1931_1_345

@[reducible] noncomputable def ec59007_1931_1_604 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_595

@[reducible] noncomputable def ec59007_1931_1_605 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_67 (ec59007_1931_1_524 p) ec59007_1931_1_258

@[reducible] noncomputable def ec59007_1931_1_606 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_590

@[reducible] noncomputable def ec59007_1931_1_607 :
    Nat :=
  Nat.add ec59007_1931_1_364 ec59007_1931_1_502

@[reducible] noncomputable def ec59007_1931_1_608 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_70 (ec59007_1931_1_452 p) ec59007_1931_1_389

@[reducible] noncomputable def ec59007_1931_1_609 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_59 (ec59007_1931_1_452 p) ec59007_1931_1_385

@[reducible] noncomputable def ec59007_1931_1_610 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_91 (ec59007_1931_1_452 p) ec59007_1931_1_384

@[reducible] noncomputable def ec59007_1931_1_612 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_475 p (ec59007_1931_1_437 p)

@[reducible] noncomputable def ec59007_1931_1_613 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec59007_1931_1_599 p)

@[reducible] noncomputable def ec59007_1931_1_614 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_1931_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec59007_1931_1_87 (ec59007_1931_1_119 p) (ec59007_1931_1_535 p)

@[reducible] noncomputable def ec59007_1931_1_615 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557

@[reducible] noncomputable def ec59007_1931_1_616 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_606

@[reducible] noncomputable def ec59007_1931_1_619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_604

@[reducible] noncomputable def ec59007_1931_1_623 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_602

@[reducible] noncomputable def ec59007_1931_1_626 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p)

@[reducible] noncomputable def ec59007_1931_1_634 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_612 p)

@[reducible] noncomputable def ec59007_1931_1_637 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_616

@[reducible] noncomputable def ec59007_1931_1_638 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_619

@[reducible] noncomputable def ec59007_1931_1_640 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec59007_1931_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_118 (ec59007_1931_1_585 p)

@[reducible] noncomputable def ec59007_1931_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_623

@[reducible] noncomputable def ec59007_1931_1_644 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec59007_1931_1_212 ec59007_1931_1_576

@[reducible] noncomputable def ec59007_1931_1_645 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_593 p ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_646 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_138 (ec59007_1931_1_587 p)

@[reducible] noncomputable def ec59007_1931_1_648 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575

@[reducible] noncomputable def ec59007_1931_1_657 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_643

@[reducible] noncomputable def ec59007_1931_1_658 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_637

@[reducible] noncomputable def ec59007_1931_1_661 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_638

@[reducible] noncomputable def ec59007_1931_1_663 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1931_1_90 ec59007_1931_1_596

@[reducible] noncomputable def ec59007_1931_1_665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_657

@[reducible] noncomputable def ec59007_1931_1_666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_658

@[reducible] noncomputable def ec59007_1931_1_667 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_661

@[reducible] noncomputable def ec59007_1931_1_669 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p)

@[reducible] noncomputable def ec59007_1931_1_670 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_665

@[reducible] noncomputable def ec59007_1931_1_672 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_666

@[reducible] noncomputable def ec59007_1931_1_676 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_646 p ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_677 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_667

@[reducible] noncomputable def ec59007_1931_1_681 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_672

@[reducible] noncomputable def ec59007_1931_1_682 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_670

@[reducible] noncomputable def ec59007_1931_1_683 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec59007_1931_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) ec59007_1931_1_76 (ec59007_1931_1_162 p) (ec59007_1931_1_586 p)

@[reducible] noncomputable def ec59007_1931_1_684 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1931_1_85) :=
  ec59007_1931_1_561 ec59007_1931_1_387

@[reducible] noncomputable def ec59007_1931_1_685 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_677

@[reducible] noncomputable def ec59007_1931_1_686 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_138 (ec59007_1931_1_329 (ec59007_1931_1_402 p)) (ec59007_1931_1_400 p)

@[reducible] noncomputable def ec59007_1931_1_687 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_685

@[reducible] noncomputable def ec59007_1931_1_689 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_682

@[reducible] noncomputable def ec59007_1931_1_690 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_681

@[reducible] noncomputable def ec59007_1931_1_691 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_67 (ec59007_1931_1_599 p) ec59007_1931_1_258

@[reducible] noncomputable def ec59007_1931_1_692 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_686 p)

@[reducible] noncomputable def ec59007_1931_1_693 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1931_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_561 (ec59007_1931_1_408 p)

@[reducible] noncomputable def ec59007_1931_1_694 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_689

@[reducible] noncomputable def ec59007_1931_1_695 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_687

@[reducible] noncomputable def ec59007_1931_1_696 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_690

@[reducible] noncomputable def ec59007_1931_1_698 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_695

@[reducible] noncomputable def ec59007_1931_1_699 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_696

@[reducible] noncomputable def ec59007_1931_1_700 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_694

@[reducible] noncomputable def ec59007_1931_1_701 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699

@[reducible] noncomputable def ec59007_1931_1_702 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699

@[reducible] noncomputable def ec59007_1931_1_703 :
    Nat :=
  ec59007_1931_1_702 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_704 :
    Nat :=
  ec59007_1931_1_701 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_705 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_698

@[reducible] noncomputable def ec59007_1931_1_707 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_700

@[reducible] noncomputable def ec59007_1931_1_708 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707

@[reducible] noncomputable def ec59007_1931_1_709 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707

@[reducible] noncomputable def ec59007_1931_1_713 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec59007_1931_1_175 ec59007_1931_1_684

@[reducible] noncomputable def ec59007_1931_1_716 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_705

@[reducible] noncomputable def ec59007_1931_1_718 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_27

@[reducible] noncomputable def ec59007_1931_1_719 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_27

@[reducible] noncomputable def ec59007_1931_1_720 :
    Nat :=
  ec59007_1931_1_708 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_722 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_1931_1_704

@[reducible] noncomputable def ec59007_1931_1_723 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_1931_1_703

@[reducible] noncomputable def ec59007_1931_1_724 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_646 p (ec59007_1931_1_365 p)

@[reducible] noncomputable def ec59007_1931_1_725 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1931_1_703

@[reducible] noncomputable def ec59007_1931_1_726 :
    Nat :=
  ec59007_1931_1_709 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_727 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_1931_1_704

@[reducible] noncomputable def ec59007_1931_1_728 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_692 p) (ec59007_1931_1_124 p)

@[reducible] noncomputable def ec59007_1931_1_729 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_1931_1_720

@[reducible] noncomputable def ec59007_1931_1_730 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_1931_1_726

@[reducible] noncomputable def ec59007_1931_1_732 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_59

@[reducible] noncomputable def ec59007_1931_1_733 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_20

@[reducible] noncomputable def ec59007_1931_1_734 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1931_1_720

@[reducible] noncomputable def ec59007_1931_1_737 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_175 (ec59007_1931_1_693 p)

@[reducible] noncomputable def ec59007_1931_1_738 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_1931_1_726

@[reducible] noncomputable def ec59007_1931_1_740 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1931_1_724 p)

@[reducible] noncomputable def ec59007_1931_1_741 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_716

@[reducible] noncomputable def ec59007_1931_1_742 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_59

@[reducible] noncomputable def ec59007_1931_1_743 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_20

@[reducible] noncomputable def ec59007_1931_1_744 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 67343938137117433399588828855032508541)) ec59007_1931_1_725

@[reducible] noncomputable def ec59007_1931_1_745 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec59007_1931_1_127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) ec59007_1931_1_127 ec59007_1931_1_48 (ec59007_1931_1_683 p)

@[reducible] noncomputable def ec59007_1931_1_747 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_138 (ec59007_1931_1_686 p) (ec59007_1931_1_71 p)

@[reducible] noncomputable def ec59007_1931_1_749 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_91

@[reducible] noncomputable def ec59007_1931_1_750 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_741

@[reducible] noncomputable def ec59007_1931_1_751 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_128

@[reducible] noncomputable def ec59007_1931_1_752 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_91

@[reducible] noncomputable def ec59007_1931_1_753 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_128

@[reducible] noncomputable def ec59007_1931_1_754 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_747 p)

@[reducible] noncomputable def ec59007_1931_1_755 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 67343938137117433399588828855032508542)) ec59007_1931_1_734

@[reducible] noncomputable def ec59007_1931_1_756 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_475 p (ec59007_1931_1_594 p)

@[reducible] noncomputable def ec59007_1931_1_757 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_190

@[reducible] noncomputable def ec59007_1931_1_758 :
    Nat :=
  Nat.mul (nat_lit 594) ec59007_1931_1_751

@[reducible] noncomputable def ec59007_1931_1_759 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1931_1_753

@[reducible] noncomputable def ec59007_1931_1_760 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_750

@[reducible] noncomputable def ec59007_1931_1_761 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_143

@[reducible] noncomputable def ec59007_1931_1_762 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_190

@[reducible] noncomputable def ec59007_1931_1_763 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_143

@[reducible] noncomputable def ec59007_1931_1_764 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_118 (ec59007_1931_1_599 p) ec59007_1931_1_428

@[reducible] noncomputable def ec59007_1931_1_765 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_186

@[reducible] noncomputable def ec59007_1931_1_766 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_243

@[reducible] noncomputable def ec59007_1931_1_767 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_243

@[reducible] noncomputable def ec59007_1931_1_768 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1931_1_763

@[reducible] noncomputable def ec59007_1931_1_769 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_760

@[reducible] noncomputable def ec59007_1931_1_770 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_186

@[reducible] noncomputable def ec59007_1931_1_771 :
    Nat :=
  Nat.mul (nat_lit 594) ec59007_1931_1_761

@[reducible] noncomputable def ec59007_1931_1_772 :
    Nat :=
  Nat.add ec59007_1931_1_494 ec59007_1931_1_588

@[reducible] noncomputable def ec59007_1931_1_773 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_128 ec59007_1931_1_391 (ec59007_1931_1_609 p)

@[reducible] noncomputable def ec59007_1931_1_774 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_125 ec59007_1931_1_391 (ec59007_1931_1_608 p)

@[reducible] noncomputable def ec59007_1931_1_775 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_143 ec59007_1931_1_391 (ec59007_1931_1_610 p)

@[reducible] noncomputable def ec59007_1931_1_776 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_307

@[reducible] noncomputable def ec59007_1931_1_777 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_307

@[reducible] noncomputable def ec59007_1931_1_778 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_1931_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_1931_1_139 (ec59007_1931_1_422 p) ec59007_1931_1_597

@[reducible] noncomputable def ec59007_1931_1_779 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_1931_1_767

@[reducible] noncomputable def ec59007_1931_1_780 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_1931_1_766

@[reducible] noncomputable def ec59007_1931_1_781 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_256

@[reducible] noncomputable def ec59007_1931_1_782 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_769

@[reducible] noncomputable def ec59007_1931_1_783 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_256

@[reducible] noncomputable def ec59007_1931_1_784 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_326

@[reducible] noncomputable def ec59007_1931_1_785 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_1931_1_777

@[reducible] noncomputable def ec59007_1931_1_786 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_297

@[reducible] noncomputable def ec59007_1931_1_787 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_782

@[reducible] noncomputable def ec59007_1931_1_788 :
    Nat :=
  Nat.add ec59007_1931_1_499 ec59007_1931_1_601

@[reducible] noncomputable def ec59007_1931_1_789 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_297

@[reducible] noncomputable def ec59007_1931_1_790 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_326

@[reducible] noncomputable def ec59007_1931_1_791 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_1931_1_783

@[reducible] noncomputable def ec59007_1931_1_792 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_1931_1_776

@[reducible] noncomputable def ec59007_1931_1_793 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_1931_1_781

@[reducible] noncomputable def ec59007_1931_1_794 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_356

@[reducible] noncomputable def ec59007_1931_1_795 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_323

@[reducible] noncomputable def ec59007_1931_1_796 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_323

@[reducible] noncomputable def ec59007_1931_1_797 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_356

@[reducible] noncomputable def ec59007_1931_1_798 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p)

@[reducible] noncomputable def ec59007_1931_1_801 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_1931_1_786

@[reducible] noncomputable def ec59007_1931_1_802 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_1931_1_789

@[reducible] noncomputable def ec59007_1931_1_804 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_787

@[reducible] noncomputable def ec59007_1931_1_812 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_366

@[reducible] noncomputable def ec59007_1931_1_813 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_366

@[reducible] noncomputable def ec59007_1931_1_814 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_804

@[reducible] noncomputable def ec59007_1931_1_815 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_354

@[reducible] noncomputable def ec59007_1931_1_817 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_212 (ec59007_1931_1_764 p)

@[reducible] noncomputable def ec59007_1931_1_818 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814

@[reducible] noncomputable def ec59007_1931_1_821 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814

@[reducible] noncomputable def ec59007_1931_1_824 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1931_1_815

@[reducible] noncomputable def ec59007_1931_1_827 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_397

@[reducible] noncomputable def ec59007_1931_1_828 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_369

@[reducible] noncomputable def ec59007_1931_1_829 :
    Nat :=
  ec59007_1931_1_818 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_830 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_397

@[reducible] noncomputable def ec59007_1931_1_831 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_369

@[reducible] noncomputable def ec59007_1931_1_832 :
    Nat :=
  ec59007_1931_1_821 (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_833 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_118 (ec59007_1931_1_503 p) (ec59007_1931_1_605 p)

@[reducible] noncomputable def ec59007_1931_1_834 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_396

@[reducible] noncomputable def ec59007_1931_1_835 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_415

@[reducible] noncomputable def ec59007_1931_1_836 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_11

@[reducible] noncomputable def ec59007_1931_1_837 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_1931_1_829

@[reducible] noncomputable def ec59007_1931_1_838 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_415

@[reducible] noncomputable def ec59007_1931_1_839 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_1931_1_829

@[reducible] noncomputable def ec59007_1931_1_840 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1931_1_829

@[reducible] noncomputable def ec59007_1931_1_841 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_396

@[reducible] noncomputable def ec59007_1931_1_842 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_1931_1_832

@[reducible] noncomputable def ec59007_1931_1_843 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_11

@[reducible] noncomputable def ec59007_1931_1_846 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p)

@[reducible] noncomputable def ec59007_1931_1_850 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_430

@[reducible] noncomputable def ec59007_1931_1_852 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_412

@[reducible] noncomputable def ec59007_1931_1_853 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_70

@[reducible] noncomputable def ec59007_1931_1_855 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_412

@[reducible] noncomputable def ec59007_1931_1_858 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_430

@[reducible] noncomputable def ec59007_1931_1_859 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_70

@[reducible] noncomputable def ec59007_1931_1_860 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3367157292774614537755304441991103083263)) ec59007_1931_1_840

@[reducible] noncomputable def ec59007_1931_1_861 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_125

@[reducible] noncomputable def ec59007_1931_1_862 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_125

@[reducible] noncomputable def ec59007_1931_1_863 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_438

@[reducible] noncomputable def ec59007_1931_1_864 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_455

@[reducible] noncomputable def ec59007_1931_1_865 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_438

@[reducible] noncomputable def ec59007_1931_1_866 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_455

@[reducible] noncomputable def ec59007_1931_1_867 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_182 (ec59007_1931_1_554 p) (ec59007_1931_1_571 p)

@[reducible] noncomputable def ec59007_1931_1_868 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_199

@[reducible] noncomputable def ec59007_1931_1_869 :
    Nat :=
  Nat.mul (nat_lit 595) ec59007_1931_1_861

@[reducible] noncomputable def ec59007_1931_1_870 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_1931_1_861

@[reducible] noncomputable def ec59007_1931_1_871 :
    Nat :=
  Nat.mul (nat_lit 406) ec59007_1931_1_861

@[reducible] noncomputable def ec59007_1931_1_872 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_474

@[reducible] noncomputable def ec59007_1931_1_873 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1931_1_862

@[reducible] noncomputable def ec59007_1931_1_874 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_456

@[reducible] noncomputable def ec59007_1931_1_875 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_456

@[reducible] noncomputable def ec59007_1931_1_876 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_199

@[reducible] noncomputable def ec59007_1931_1_877 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_593 p (ec59007_1931_1_587 p)

@[reducible] noncomputable def ec59007_1931_1_878 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_474

@[reducible] noncomputable def ec59007_1931_1_879 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_186) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_186 (ec59007_1931_1_116 p) (ec59007_1931_1_775 p)

@[reducible] noncomputable def ec59007_1931_1_880 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_190) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_190 (ec59007_1931_1_116 p) (ec59007_1931_1_773 p)

@[reducible] noncomputable def ec59007_1931_1_882 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_471

@[reducible] noncomputable def ec59007_1931_1_883 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_877 p)

@[reducible] noncomputable def ec59007_1931_1_884 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_485

@[reducible] noncomputable def ec59007_1931_1_886 :
    Nat :=
  Nat.mul (nat_lit 1000) ec59007_1931_1_878

@[reducible] noncomputable def ec59007_1931_1_887 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_212 (ec59007_1931_1_833 p)

@[reducible] noncomputable def ec59007_1931_1_888 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_263

@[reducible] noncomputable def ec59007_1931_1_889 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_263

@[reducible] noncomputable def ec59007_1931_1_890 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_471

@[reducible] noncomputable def ec59007_1931_1_891 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_485

@[reducible] noncomputable def ec59007_1931_1_895 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_496

@[reducible] noncomputable def ec59007_1931_1_896 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_286

@[reducible] noncomputable def ec59007_1931_1_897 :
    Nat :=
  Nat.mul (nat_lit 4) ec59007_1931_1_884

@[reducible] noncomputable def ec59007_1931_1_898 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_488

@[reducible] noncomputable def ec59007_1931_1_899 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_496

@[reducible] noncomputable def ec59007_1931_1_900 :
    Nat :=
  Nat.mul (nat_lit 90) ec59007_1931_1_891

@[reducible] noncomputable def ec59007_1931_1_901 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_286

@[reducible] noncomputable def ec59007_1931_1_902 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_488

@[reducible] noncomputable def ec59007_1931_1_903 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_495

@[reducible] noncomputable def ec59007_1931_1_904 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_495

@[reducible] noncomputable def ec59007_1931_1_905 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_333

@[reducible] noncomputable def ec59007_1931_1_906 :
    Nat :=
  Nat.mul (nat_lit 1000) ec59007_1931_1_902

@[reducible] noncomputable def ec59007_1931_1_907 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_510

@[reducible] noncomputable def ec59007_1931_1_908 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_333

@[reducible] noncomputable def ec59007_1931_1_910 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_510

@[reducible] noncomputable def ec59007_1931_1_911 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_99 (ec59007_1931_1_877 p)

@[reducible] noncomputable def ec59007_1931_1_912 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_363

@[reducible] noncomputable def ec59007_1931_1_913 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_512

@[reducible] noncomputable def ec59007_1931_1_914 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_517

@[reducible] noncomputable def ec59007_1931_1_915 :
    Nat :=
  Nat.mul (nat_lit 4) ec59007_1931_1_903

@[reducible] noncomputable def ec59007_1931_1_916 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_363

@[reducible] noncomputable def ec59007_1931_1_917 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_512

@[reducible] noncomputable def ec59007_1931_1_919 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_517

@[reducible] noncomputable def ec59007_1931_1_920 :
    Nat :=
  Nat.mul (nat_lit 90) ec59007_1931_1_904

@[reducible] noncomputable def ec59007_1931_1_921 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_640 p (ec59007_1931_1_605 p)

@[reducible] noncomputable def ec59007_1931_1_922 :
    Nat :=
  Nat.mul (nat_lit 2) ec59007_1931_1_916

@[reducible] noncomputable def ec59007_1931_1_923 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_533

@[reducible] noncomputable def ec59007_1931_1_924 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_374

@[reducible] noncomputable def ec59007_1931_1_925 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_1931_1_916

@[reducible] noncomputable def ec59007_1931_1_926 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_519

@[reducible] noncomputable def ec59007_1931_1_927 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_533

@[reducible] noncomputable def ec59007_1931_1_928 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_519

@[reducible] noncomputable def ec59007_1931_1_929 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_374

@[reducible] noncomputable def ec59007_1931_1_930 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_398

@[reducible] noncomputable def ec59007_1931_1_931 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_1931_1_929

@[reducible] noncomputable def ec59007_1931_1_932 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_398

@[reducible] noncomputable def ec59007_1931_1_933 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_529

@[reducible] noncomputable def ec59007_1931_1_934 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_529

@[reducible] noncomputable def ec59007_1931_1_935 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_542

@[reducible] noncomputable def ec59007_1931_1_936 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_135 ec59007_1931_1_99 (ec59007_1931_1_867 p)

@[reducible] noncomputable def ec59007_1931_1_937 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_542

@[reducible] noncomputable def ec59007_1931_1_938 :
    Nat :=
  Nat.mul (nat_lit 2) ec59007_1931_1_924

@[reducible] noncomputable def ec59007_1931_1_939 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_593 p (ec59007_1931_1_676 p)

@[reducible] noncomputable def ec59007_1931_1_940 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_543

@[reducible] noncomputable def ec59007_1931_1_941 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_552

@[reducible] noncomputable def ec59007_1931_1_942 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_552

@[reducible] noncomputable def ec59007_1931_1_943 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_410

@[reducible] noncomputable def ec59007_1931_1_944 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_410

@[reducible] noncomputable def ec59007_1931_1_946 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_543

@[reducible] noncomputable def ec59007_1931_1_947 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_936 p)

@[reducible] noncomputable def ec59007_1931_1_949 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_551

@[reducible] noncomputable def ec59007_1931_1_950 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_565

@[reducible] noncomputable def ec59007_1931_1_951 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1931_1_947 p)

@[reducible] noncomputable def ec59007_1931_1_952 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_551

@[reducible] noncomputable def ec59007_1931_1_953 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_565

@[reducible] noncomputable def ec59007_1931_1_954 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_439

@[reducible] noncomputable def ec59007_1931_1_955 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_439

@[reducible] noncomputable def ec59007_1931_1_956 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_243) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_243 ec59007_1931_1_48 (ec59007_1931_1_880 p)

@[reducible] noncomputable def ec59007_1931_1_957 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_563

@[reducible] noncomputable def ec59007_1931_1_959 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_568

@[reducible] noncomputable def ec59007_1931_1_960 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_256) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_256 ec59007_1931_1_48 (ec59007_1931_1_879 p)

@[reducible] noncomputable def ec59007_1931_1_961 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_450

@[reducible] noncomputable def ec59007_1931_1_962 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_563

@[reducible] noncomputable def ec59007_1931_1_963 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_212 (ec59007_1931_1_921 p)

@[reducible] noncomputable def ec59007_1931_1_964 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_450

@[reducible] noncomputable def ec59007_1931_1_966 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_568

@[reducible] noncomputable def ec59007_1931_1_970 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_138 (ec59007_1931_1_936 p)

@[reducible] noncomputable def ec59007_1931_1_972 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_579

@[reducible] noncomputable def ec59007_1931_1_973 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_579

@[reducible] noncomputable def ec59007_1931_1_974 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_572

@[reducible] noncomputable def ec59007_1931_1_975 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_470

@[reducible] noncomputable def ec59007_1931_1_976 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_470

@[reducible] noncomputable def ec59007_1931_1_977 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_572

@[reducible] noncomputable def ec59007_1931_1_978 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_936 p) ec59007_1931_1_150

@[reducible] noncomputable def ec59007_1931_1_979 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_590

@[reducible] noncomputable def ec59007_1931_1_980 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_487

@[reducible] noncomputable def ec59007_1931_1_981 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_590

@[reducible] noncomputable def ec59007_1931_1_982 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_487

@[reducible] noncomputable def ec59007_1931_1_983 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_577

@[reducible] noncomputable def ec59007_1931_1_984 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_577

@[reducible] noncomputable def ec59007_1931_1_986 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_497

@[reducible] noncomputable def ec59007_1931_1_987 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_606

@[reducible] noncomputable def ec59007_1931_1_988 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1931_1_981

@[reducible] noncomputable def ec59007_1931_1_989 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_589

@[reducible] noncomputable def ec59007_1931_1_990 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_497

@[reducible] noncomputable def ec59007_1931_1_991 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1931_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_640 p (ec59007_1931_1_691 p)

@[reducible] noncomputable def ec59007_1931_1_992 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_606

@[reducible] noncomputable def ec59007_1931_1_993 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_589

@[reducible] noncomputable def ec59007_1931_1_994 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_507

@[reducible] noncomputable def ec59007_1931_1_995 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_507

@[reducible] noncomputable def ec59007_1931_1_996 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_602

@[reducible] noncomputable def ec59007_1931_1_997 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_602

@[reducible] noncomputable def ec59007_1931_1_998 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_616

@[reducible] noncomputable def ec59007_1931_1_999 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_616

@[reducible] noncomputable def ec59007_1931_1_1000 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_623

@[reducible] noncomputable def ec59007_1931_1_1002 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_522

@[reducible] noncomputable def ec59007_1931_1_1003 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_1931_1_994

@[reducible] noncomputable def ec59007_1931_1_1004 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_623

@[reducible] noncomputable def ec59007_1931_1_1005 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_637

@[reducible] noncomputable def ec59007_1931_1_1006 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_1931_1_995

@[reducible] noncomputable def ec59007_1931_1_1007 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_522

@[reducible] noncomputable def ec59007_1931_1_1008 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_637

@[reducible] noncomputable def ec59007_1931_1_1009 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1931_1_996

@[reducible] noncomputable def ec59007_1931_1_1010 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_643

@[reducible] noncomputable def ec59007_1931_1_1011 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_658

@[reducible] noncomputable def ec59007_1931_1_1012 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_658

@[reducible] noncomputable def ec59007_1931_1_1013 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_643

@[reducible] noncomputable def ec59007_1931_1_1014 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_532

@[reducible] noncomputable def ec59007_1931_1_1015 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_532

@[reducible] noncomputable def ec59007_1931_1_1017 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_666

@[reducible] noncomputable def ec59007_1931_1_1018 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_657

@[reducible] noncomputable def ec59007_1931_1_1019 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_547

@[reducible] noncomputable def ec59007_1931_1_1020 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_547

@[reducible] noncomputable def ec59007_1931_1_1022 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_657

@[reducible] noncomputable def ec59007_1931_1_1023 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1931_1_1011

@[reducible] noncomputable def ec59007_1931_1_1024 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_666

@[reducible] noncomputable def ec59007_1931_1_1029 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_970 p (ec59007_1931_1_318 p)

@[reducible] noncomputable def ec59007_1931_1_1030 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_212 (ec59007_1931_1_991 p)

@[reducible] noncomputable def ec59007_1931_1_1031 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_665

@[reducible] noncomputable def ec59007_1931_1_1032 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_553

@[reducible] noncomputable def ec59007_1931_1_1034 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_672

@[reducible] noncomputable def ec59007_1931_1_1035 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_553

@[reducible] noncomputable def ec59007_1931_1_1036 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1931_1_1017

@[reducible] noncomputable def ec59007_1931_1_1037 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_672

@[reducible] noncomputable def ec59007_1931_1_1038 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_665

@[reducible] noncomputable def ec59007_1931_1_1039 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec59007_1931_1_1029 p)

@[reducible] noncomputable def ec59007_1931_1_1040 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_681

@[reducible] noncomputable def ec59007_1931_1_1041 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_1931_1_1037

@[reducible] noncomputable def ec59007_1931_1_1042 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_1931_1_1034

@[reducible] noncomputable def ec59007_1931_1_1043 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_566

@[reducible] noncomputable def ec59007_1931_1_1044 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_681

@[reducible] noncomputable def ec59007_1931_1_1045 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_566

@[reducible] noncomputable def ec59007_1931_1_1046 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_670

@[reducible] noncomputable def ec59007_1931_1_1047 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_670

@[reducible] noncomputable def ec59007_1931_1_1048 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1931_1_1038

@[reducible] noncomputable def ec59007_1931_1_1049 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_297) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_297 ec59007_1931_1_52 (ec59007_1931_1_960 p)

@[reducible] noncomputable def ec59007_1931_1_1050 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_307) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_307 ec59007_1931_1_52 (ec59007_1931_1_956 p)

@[reducible] noncomputable def ec59007_1931_1_1051 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_682

@[reducible] noncomputable def ec59007_1931_1_1052 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_570

@[reducible] noncomputable def ec59007_1931_1_1053 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_682

@[reducible] noncomputable def ec59007_1931_1_1055 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_570

@[reducible] noncomputable def ec59007_1931_1_1056 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec59007_1931_1_1029 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec59007_1931_1_1057 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1931_1_1046

@[reducible] noncomputable def ec59007_1931_1_1058 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_690

@[reducible] noncomputable def ec59007_1931_1_1059 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_690

@[reducible] noncomputable def ec59007_1931_1_1060 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_689

@[reducible] noncomputable def ec59007_1931_1_1061 :
    Nat :=
  ec59007_1931_1_701 ec59007_1931_1_696

@[reducible] noncomputable def ec59007_1931_1_1062 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_580

@[reducible] noncomputable def ec59007_1931_1_1063 :
    Nat :=
  ec59007_1931_1_702 ec59007_1931_1_696

@[reducible] noncomputable def ec59007_1931_1_1064 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_1931_1_1051

@[reducible] noncomputable def ec59007_1931_1_1065 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_580

@[reducible] noncomputable def ec59007_1931_1_1066 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_689

@[reducible] noncomputable def ec59007_1931_1_1067 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_1931_1_1053

@[reducible] noncomputable def ec59007_1931_1_1068 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_694

@[reducible] noncomputable def ec59007_1931_1_1069 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_595

@[reducible] noncomputable def ec59007_1931_1_1070 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_694

@[reducible] noncomputable def ec59007_1931_1_1071 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_595

@[reducible] noncomputable def ec59007_1931_1_1072 :
    Nat :=
  ec59007_1931_1_708 ec59007_1931_1_700

@[reducible] noncomputable def ec59007_1931_1_1073 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_604

@[reducible] noncomputable def ec59007_1931_1_1074 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_604

@[reducible] noncomputable def ec59007_1931_1_1075 :
    Nat :=
  ec59007_1931_1_709 ec59007_1931_1_700

@[reducible] noncomputable def ec59007_1931_1_1076 :
    Nat :=
  Nat.mul (nat_lit 1000) ec59007_1931_1_1073

@[reducible] noncomputable def ec59007_1931_1_1077 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_619

@[reducible] noncomputable def ec59007_1931_1_1078 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_619

@[reducible] noncomputable def ec59007_1931_1_1079 :
    Nat :=
  Nat.mul (nat_lit 90) ec59007_1931_1_1078

@[reducible] noncomputable def ec59007_1931_1_1080 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_638

@[reducible] noncomputable def ec59007_1931_1_1081 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_638

@[reducible] noncomputable def ec59007_1931_1_1082 :
    Nat :=
  Nat.mul (nat_lit 4) ec59007_1931_1_1077

@[reducible] noncomputable def ec59007_1931_1_1083 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_661

@[reducible] noncomputable def ec59007_1931_1_1084 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_661

@[reducible] noncomputable def ec59007_1931_1_1086 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_667

@[reducible] noncomputable def ec59007_1931_1_1087 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_667

@[reducible] noncomputable def ec59007_1931_1_1088 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_677

@[reducible] noncomputable def ec59007_1931_1_1089 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_677

@[reducible] noncomputable def ec59007_1931_1_1092 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_685

@[reducible] noncomputable def ec59007_1931_1_1093 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_685

@[reducible] noncomputable def ec59007_1931_1_1094 :
    Nat :=
  Nat.add ec59007_1931_1_722 ec59007_1931_1_759

@[reducible] noncomputable def ec59007_1931_1_1095 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_947 p) (ec59007_1931_1_549 p)

@[reducible] noncomputable def ec59007_1931_1_1096 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_687

@[reducible] noncomputable def ec59007_1931_1_1098 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_687

@[reducible] noncomputable def ec59007_1931_1_1099 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_970 p (ec59007_1931_1_536 p)

@[reducible] noncomputable def ec59007_1931_1_1100 :
    Nat :=
  ec59007_1931_1_1 ec59007_1931_1_1094

@[reducible] noncomputable def ec59007_1931_1_1103 :
    Nat :=
  Nat.add ec59007_1931_1_730 ec59007_1931_1_768

@[reducible] noncomputable def ec59007_1931_1_1104 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_695

@[reducible] noncomputable def ec59007_1931_1_1105 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_695

@[reducible] noncomputable def ec59007_1931_1_1106 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_1099 p)

@[reducible] noncomputable def ec59007_1931_1_1107 :
    Nat :=
  Nat.mul (nat_lit 21) ec59007_1931_1_1104

@[reducible] noncomputable def ec59007_1931_1_1108 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_698

@[reducible] noncomputable def ec59007_1931_1_1109 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_698

@[reducible] noncomputable def ec59007_1931_1_1110 :
    Nat :=
  Nat.add ec59007_1931_1_751 ec59007_1931_1_766

@[reducible] noncomputable def ec59007_1931_1_1111 :
    Nat :=
  ec59007_1931_1_1 ec59007_1931_1_1103

@[reducible] noncomputable def ec59007_1931_1_1112 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_705

@[reducible] noncomputable def ec59007_1931_1_1113 :
    Nat :=
  Nat.add ec59007_1931_1_742 ec59007_1931_1_784

@[reducible] noncomputable def ec59007_1931_1_1114 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_705

@[reducible] noncomputable def ec59007_1931_1_1115 :
    Nat :=
  ec59007_1931_1_22 ec59007_1931_1_1110

@[reducible] noncomputable def ec59007_1931_1_1116 :
    Nat :=
  Nat.add ec59007_1931_1_761 ec59007_1931_1_783

@[reducible] noncomputable def ec59007_1931_1_1117 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_716

@[reducible] noncomputable def ec59007_1931_1_1119 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_716

@[reducible] noncomputable def ec59007_1931_1_1120 :
    Nat :=
  Nat.add ec59007_1931_1_727 ec59007_1931_1_813

@[reducible] noncomputable def ec59007_1931_1_1122 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1113

@[reducible] noncomputable def ec59007_1931_1_1123 :
    Nat :=
  Nat.add ec59007_1931_1_758 ec59007_1931_1_785

@[reducible] noncomputable def ec59007_1931_1_1124 :
    Nat :=
  Nat.add ec59007_1931_1_749 ec59007_1931_1_796

@[reducible] noncomputable def ec59007_1931_1_1125 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_741

@[reducible] noncomputable def ec59007_1931_1_1126 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_741

@[reducible] noncomputable def ec59007_1931_1_1127 :
    Nat :=
  ec59007_1931_1_22 ec59007_1931_1_1116

@[reducible] noncomputable def ec59007_1931_1_1128 :
    Nat :=
  ec59007_1931_1_2 ec59007_1931_1_1120

@[reducible] noncomputable def ec59007_1931_1_1129 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_750

@[reducible] noncomputable def ec59007_1931_1_1130 :
    Nat :=
  Nat.add ec59007_1931_1_780 ec59007_1931_1_777

@[reducible] noncomputable def ec59007_1931_1_1131 :
    Nat :=
  Nat.add ec59007_1931_1_838 ec59007_1931_1_723

@[reducible] noncomputable def ec59007_1931_1_1132 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_750

@[reducible] noncomputable def ec59007_1931_1_1133 :
    Nat :=
  ec59007_1931_1_6 ec59007_1931_1_1123

@[reducible] noncomputable def ec59007_1931_1_1134 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1124

@[reducible] noncomputable def ec59007_1931_1_1135 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_760

@[reducible] noncomputable def ec59007_1931_1_1136 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1931_1_1132

@[reducible] noncomputable def ec59007_1931_1_1137 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_760

@[reducible] noncomputable def ec59007_1931_1_1138 :
    Nat :=
  Nat.add ec59007_1931_1_771 ec59007_1931_1_801

@[reducible] noncomputable def ec59007_1931_1_1139 :
    Nat :=
  Nat.add ec59007_1931_1_738 ec59007_1931_1_841

@[reducible] noncomputable def ec59007_1931_1_1140 :
    Nat :=
  Nat.add ec59007_1931_1_791 ec59007_1931_1_786

@[reducible] noncomputable def ec59007_1931_1_1141 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_769

@[reducible] noncomputable def ec59007_1931_1_1142 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_769

@[reducible] noncomputable def ec59007_1931_1_1143 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1931_1_1135

@[reducible] noncomputable def ec59007_1931_1_1144 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1931_1_1135

@[reducible] noncomputable def ec59007_1931_1_1145 :
    Nat :=
  ec59007_1931_1_6 ec59007_1931_1_1138

@[reducible] noncomputable def ec59007_1931_1_1146 :
    Nat :=
  ec59007_1931_1_2 ec59007_1931_1_1139

@[reducible] noncomputable def ec59007_1931_1_1147 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_782

@[reducible] noncomputable def ec59007_1931_1_1148 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1931_1_1142

@[reducible] noncomputable def ec59007_1931_1_1149 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_782

@[reducible] noncomputable def ec59007_1931_1_1150 :
    Nat :=
  Nat.add ec59007_1931_1_865 ec59007_1931_1_729

@[reducible] noncomputable def ec59007_1931_1_1152 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_1931_1_1149

@[reducible] noncomputable def ec59007_1931_1_1153 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_787

@[reducible] noncomputable def ec59007_1931_1_1154 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_323) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_323 (ec59007_1931_1_423 p) (ec59007_1931_1_1049 p)

@[reducible] noncomputable def ec59007_1931_1_1155 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_1931_1_1147

@[reducible] noncomputable def ec59007_1931_1_1156 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_787

@[reducible] noncomputable def ec59007_1931_1_1157 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_326) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_326 (ec59007_1931_1_423 p) (ec59007_1931_1_1050 p)

@[reducible] noncomputable def ec59007_1931_1_1158 :
    Nat :=
  ec59007_1931_1_818 ec59007_1931_1_804

@[reducible] noncomputable def ec59007_1931_1_1159 :
    Nat :=
  ec59007_1931_1_821 ec59007_1931_1_804

@[reducible] noncomputable def ec59007_1931_1_1160 :
    Nat :=
  Nat.add ec59007_1931_1_812 ec59007_1931_1_794

@[reducible] noncomputable def ec59007_1931_1_1161 :
    Nat :=
  ec59007_1931_1_2 ec59007_1931_1_1160

@[reducible] noncomputable def ec59007_1931_1_1162 :
    Nat :=
  Nat.add ec59007_1931_1_757 ec59007_1931_1_884

@[reducible] noncomputable def ec59007_1931_1_1163 :
    Nat :=
  Nat.add ec59007_1931_1_835 ec59007_1931_1_830

@[reducible] noncomputable def ec59007_1931_1_1164 :
    Nat :=
  Nat.add ec59007_1931_1_834 ec59007_1931_1_831

@[reducible] noncomputable def ec59007_1931_1_1166 :
    Nat :=
  Nat.add ec59007_1931_1_762 ec59007_1931_1_914

@[reducible] noncomputable def ec59007_1931_1_1167 :
    Nat :=
  Nat.add ec59007_1931_1_765 ec59007_1931_1_903

@[reducible] noncomputable def ec59007_1931_1_1168 :
    Nat :=
  ec59007_1931_1_2 ec59007_1931_1_1164

@[reducible] noncomputable def ec59007_1931_1_1169 :
    Nat :=
  ec59007_1931_1_37 ec59007_1931_1_1163

@[reducible] noncomputable def ec59007_1931_1_1170 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1166

@[reducible] noncomputable def ec59007_1931_1_1171 :
    Nat :=
  Nat.add ec59007_1931_1_827 ec59007_1931_1_872

@[reducible] noncomputable def ec59007_1931_1_1172 :
    Nat :=
  Nat.add ec59007_1931_1_959 ec59007_1931_1_723

@[reducible] noncomputable def ec59007_1931_1_1173 :
    Nat :=
  Nat.add ec59007_1931_1_873 ec59007_1931_1_839

@[reducible] noncomputable def ec59007_1931_1_1174 :
    Nat :=
  Nat.add ec59007_1931_1_863 ec59007_1931_1_852

@[reducible] noncomputable def ec59007_1931_1_1175 :
    Nat :=
  Nat.add ec59007_1931_1_770 ec59007_1931_1_934

@[reducible] noncomputable def ec59007_1931_1_1176 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_199) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_199 (ec59007_1931_1_883 p) (ec59007_1931_1_774 p)

@[reducible] noncomputable def ec59007_1931_1_1177 :
    Nat :=
  ec59007_1931_1_37 ec59007_1931_1_1171

@[reducible] noncomputable def ec59007_1931_1_1178 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 444287)) ec59007_1931_1_1173

@[reducible] noncomputable def ec59007_1931_1_1179 :
    Nat :=
  ec59007_1931_1_37 ec59007_1931_1_1174

@[reducible] noncomputable def ec59007_1931_1_1180 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1175

@[reducible] noncomputable def ec59007_1931_1_1181 :
    Nat :=
  Nat.add ec59007_1931_1_886 ec59007_1931_1_850

@[reducible] noncomputable def ec59007_1931_1_1182 :
    Nat :=
  Nat.add ec59007_1931_1_984 ec59007_1931_1_729

@[reducible] noncomputable def ec59007_1931_1_1183 :
    Nat :=
  Nat.add ec59007_1931_1_858 ec59007_1931_1_884

@[reducible] noncomputable def ec59007_1931_1_1184 :
    Nat :=
  Nat.add ec59007_1931_1_855 ec59007_1931_1_898

@[reducible] noncomputable def ec59007_1931_1_1185 :
    Nat :=
  Nat.add ec59007_1931_1_876 ec59007_1931_1_870

@[reducible] noncomputable def ec59007_1931_1_1186 :
    Nat :=
  ec59007_1931_1_13 ec59007_1931_1_1181

@[reducible] noncomputable def ec59007_1931_1_1187 :
    Nat :=
  ec59007_1931_1_13 ec59007_1931_1_1183

@[reducible] noncomputable def ec59007_1931_1_1188 :
    Nat :=
  ec59007_1931_1_37 ec59007_1931_1_1184

@[reducible] noncomputable def ec59007_1931_1_1189 :
    Nat :=
  Nat.add ec59007_1931_1_875 ec59007_1931_1_903

@[reducible] noncomputable def ec59007_1931_1_1190 :
    Nat :=
  Nat.add ec59007_1931_1_889 ec59007_1931_1_896

@[reducible] noncomputable def ec59007_1931_1_1191 :
    Nat :=
  Nat.add ec59007_1931_1_912 ec59007_1931_1_861

@[reducible] noncomputable def ec59007_1931_1_1192 :
    Nat :=
  Nat.add ec59007_1931_1_906 ec59007_1931_1_874

@[reducible] noncomputable def ec59007_1931_1_1193 :
    Nat :=
  Nat.add ec59007_1931_1_923 ec59007_1931_1_864

@[reducible] noncomputable def ec59007_1931_1_1195 :
    Nat :=
  Nat.add ec59007_1931_1_895 ec59007_1931_1_897

@[reducible] noncomputable def ec59007_1931_1_1196 :
    Nat :=
  Nat.add ec59007_1931_1_859 ec59007_1931_1_930

@[reducible] noncomputable def ec59007_1931_1_1197 :
    Nat :=
  ec59007_1931_1_13 ec59007_1931_1_1192

@[reducible] noncomputable def ec59007_1931_1_1198 :
    Nat :=
  ec59007_1931_1_13 ec59007_1931_1_1189

@[reducible] noncomputable def ec59007_1931_1_1199 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13107199)) ec59007_1931_1_1191

@[reducible] noncomputable def ec59007_1931_1_1200 :
    Nat :=
  Nat.add ec59007_1931_1_703 ec59007_1931_1_1059

@[reducible] noncomputable def ec59007_1931_1_1201 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1195

@[reducible] noncomputable def ec59007_1931_1_1202 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1196

@[reducible] noncomputable def ec59007_1931_1_1203 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1193

@[reducible] noncomputable def ec59007_1931_1_1204 :
    Nat :=
  Nat.add ec59007_1931_1_931 ec59007_1931_1_869

@[reducible] noncomputable def ec59007_1931_1_1205 :
    Nat :=
  Nat.add ec59007_1931_1_1040 ec59007_1931_1_732

@[reducible] noncomputable def ec59007_1931_1_1206 :
    Nat :=
  Nat.add ec59007_1931_1_779 ec59007_1931_1_1008

@[reducible] noncomputable def ec59007_1931_1_1208 :
    Nat :=
  Nat.add ec59007_1931_1_792 ec59007_1931_1_1005

@[reducible] noncomputable def ec59007_1931_1_1209 :
    Nat :=
  Nat.add ec59007_1931_1_1063 ec59007_1931_1_718

@[reducible] noncomputable def ec59007_1931_1_1210 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec59007_1931_1_1204

@[reducible] noncomputable def ec59007_1931_1_1212 :
    Nat :=
  Nat.add ec59007_1931_1_937 ec59007_1931_1_899

@[reducible] noncomputable def ec59007_1931_1_1213 :
    Nat :=
  Nat.add ec59007_1931_1_940 ec59007_1931_1_890

@[reducible] noncomputable def ec59007_1931_1_1214 :
    Nat :=
  Nat.add ec59007_1931_1_720 ec59007_1931_1_1068

@[reducible] noncomputable def ec59007_1931_1_1215 :
    Nat :=
  Nat.add ec59007_1931_1_913 ec59007_1931_1_915

@[reducible] noncomputable def ec59007_1931_1_1216 :
    Nat :=
  ec59007_1931_1_15 ec59007_1931_1_1208

@[reducible] noncomputable def ec59007_1931_1_1218 :
    Nat :=
  Nat.add ec59007_1931_1_901 ec59007_1931_1_943

@[reducible] noncomputable def ec59007_1931_1_1219 :
    Nat :=
  Nat.add ec59007_1931_1_1023 ec59007_1931_1_790

@[reducible] noncomputable def ec59007_1931_1_1220 :
    Nat :=
  Nat.add ec59007_1931_1_1060 ec59007_1931_1_752

@[reducible] noncomputable def ec59007_1931_1_1221 :
    Nat :=
  Nat.add ec59007_1931_1_793 ec59007_1931_1_1018

@[reducible] noncomputable def ec59007_1931_1_1222 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1213

@[reducible] noncomputable def ec59007_1931_1_1223 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1212

@[reducible] noncomputable def ec59007_1931_1_1224 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1215

@[reducible] noncomputable def ec59007_1931_1_1225 :
    Nat :=
  Nat.add ec59007_1931_1_900 ec59007_1931_1_950

@[reducible] noncomputable def ec59007_1931_1_1226 :
    Nat :=
  Nat.add ec59007_1931_1_925 ec59007_1931_1_924

@[reducible] noncomputable def ec59007_1931_1_1227 :
    Nat :=
  Nat.add ec59007_1931_1_1072 ec59007_1931_1_733

@[reducible] noncomputable def ec59007_1931_1_1228 :
    Nat :=
  Nat.add ec59007_1931_1_802 ec59007_1931_1_1022

@[reducible] noncomputable def ec59007_1931_1_1229 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_356) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_356 (ec59007_1931_1_432 p) (ec59007_1931_1_1157 p)

@[reducible] noncomputable def ec59007_1931_1_1230 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1219

@[reducible] noncomputable def ec59007_1931_1_1231 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1218

@[reducible] noncomputable def ec59007_1931_1_1232 :
    Nat :=
  Nat.add ec59007_1931_1_927 ec59007_1931_1_935

@[reducible] noncomputable def ec59007_1931_1_1233 :
    Nat :=
  Nat.add ec59007_1931_1_797 ec59007_1931_1_1034

@[reducible] noncomputable def ec59007_1931_1_1234 :
    Nat :=
  ec59007_1931_1_15 ec59007_1931_1_1228

@[reducible] noncomputable def ec59007_1931_1_1235 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1225

@[reducible] noncomputable def ec59007_1931_1_1236 :
    Nat :=
  Nat.add ec59007_1931_1_949 ec59007_1931_1_917

@[reducible] noncomputable def ec59007_1931_1_1237 :
    Nat :=
  Nat.add ec59007_1931_1_1048 ec59007_1931_1_795

@[reducible] noncomputable def ec59007_1931_1_1238 :
    Nat :=
  ec59007_1931_1_2 ec59007_1931_1_1233

@[reducible] noncomputable def ec59007_1931_1_1239 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1236

@[reducible] noncomputable def ec59007_1931_1_1240 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1237

@[reducible] noncomputable def ec59007_1931_1_1241 :
    Nat :=
  Nat.add ec59007_1931_1_842 ec59007_1931_1_1035

@[reducible] noncomputable def ec59007_1931_1_1242 :
    Nat :=
  Nat.add ec59007_1931_1_1035 ec59007_1931_1_837

@[reducible] noncomputable def ec59007_1931_1_1243 :
    Nat :=
  Nat.add ec59007_1931_1_920 ec59007_1931_1_977

@[reducible] noncomputable def ec59007_1931_1_1244 :
    Nat :=
  Nat.add ec59007_1931_1_1003 ec59007_1931_1_871

@[reducible] noncomputable def ec59007_1931_1_1245 :
    Nat :=
  Nat.add ec59007_1931_1_946 ec59007_1931_1_952

@[reducible] noncomputable def ec59007_1931_1_1246 :
    Nat :=
  Nat.add ec59007_1931_1_953 ec59007_1931_1_941

@[reducible] noncomputable def ec59007_1931_1_1247 :
    Nat :=
  Nat.add ec59007_1931_1_828 ec59007_1931_1_1051

@[reducible] noncomputable def ec59007_1931_1_1248 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1243

@[reducible] noncomputable def ec59007_1931_1_1249 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 182533962596332339196)) ec59007_1931_1_1241

@[reducible] noncomputable def ec59007_1931_1_1250 :
    Nat :=
  ec59007_1931_1_32 ec59007_1931_1_1244

@[reducible] noncomputable def ec59007_1931_1_1251 :
    Nat :=
  Nat.add ec59007_1931_1_998 ec59007_1931_1_910

@[reducible] noncomputable def ec59007_1931_1_1252 :
    Nat :=
  Nat.add ec59007_1931_1_922 ec59007_1931_1_980

@[reducible] noncomputable def ec59007_1931_1_1253 :
    Nat :=
  Nat.add ec59007_1931_1_1052 ec59007_1931_1_837

@[reducible] noncomputable def ec59007_1931_1_1254 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1246

@[reducible] noncomputable def ec59007_1931_1_1256 :
    Nat :=
  ec59007_1931_1_2 ec59007_1931_1_1247

@[reducible] noncomputable def ec59007_1931_1_1257 :
    Nat :=
  Nat.add ec59007_1931_1_942 ec59007_1931_1_973

@[reducible] noncomputable def ec59007_1931_1_1258 :
    Nat :=
  Nat.add ec59007_1931_1_975 ec59007_1931_1_944

@[reducible] noncomputable def ec59007_1931_1_1259 :
    Nat :=
  Nat.add ec59007_1931_1_1070 ec59007_1931_1_824

@[reducible] noncomputable def ec59007_1931_1_1260 :
    Nat :=
  Nat.add ec59007_1931_1_954 ec59007_1931_1_964

@[reducible] noncomputable def ec59007_1931_1_1261 :
    Nat :=
  ec59007_1931_1_15 ec59007_1931_1_1251

@[reducible] noncomputable def ec59007_1931_1_1262 :
    Nat :=
  Nat.add ec59007_1931_1_907 ec59007_1931_1_1012

@[reducible] noncomputable def ec59007_1931_1_1263 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1258

@[reducible] noncomputable def ec59007_1931_1_1264 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1257

@[reducible] noncomputable def ec59007_1931_1_1265 :
    Nat :=
  Nat.add ec59007_1931_1_1014 ec59007_1931_1_916

@[reducible] noncomputable def ec59007_1931_1_1266 :
    Nat :=
  Nat.add ec59007_1931_1_974 ec59007_1931_1_962

@[reducible] noncomputable def ec59007_1931_1_1267 :
    Nat :=
  ec59007_1931_1_15 ec59007_1931_1_1262

@[reducible] noncomputable def ec59007_1931_1_1268 :
    Nat :=
  Nat.add ec59007_1931_1_1002 ec59007_1931_1_938

@[reducible] noncomputable def ec59007_1931_1_1269 :
    Nat :=
  Nat.add ec59007_1931_1_1013 ec59007_1931_1_928

@[reducible] noncomputable def ec59007_1931_1_1270 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1266

@[reducible] noncomputable def ec59007_1931_1_1271 :
    Nat :=
  Nat.add ec59007_1931_1_957 ec59007_1931_1_993

@[reducible] noncomputable def ec59007_1931_1_1272 :
    Nat :=
  ec59007_1931_1_15 ec59007_1931_1_1269

@[reducible] noncomputable def ec59007_1931_1_1273 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1268

@[reducible] noncomputable def ec59007_1931_1_1275 :
    Nat :=
  Nat.add ec59007_1931_1_986 ec59007_1931_1_976

@[reducible] noncomputable def ec59007_1931_1_1276 :
    Nat :=
  Nat.add ec59007_1931_1_926 ec59007_1931_1_1031

@[reducible] noncomputable def ec59007_1931_1_1277 :
    Nat :=
  Nat.add ec59007_1931_1_719 ec59007_1931_1_1130

@[reducible] noncomputable def ec59007_1931_1_1278 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1271

@[reducible] noncomputable def ec59007_1931_1_1279 :
    Nat :=
  Nat.add ec59007_1931_1_979 ec59007_1931_1_992

@[reducible] noncomputable def ec59007_1931_1_1280 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1277

@[reducible] noncomputable def ec59007_1931_1_1281 :
    Nat :=
  ec59007_1931_1_15 ec59007_1931_1_1276

@[reducible] noncomputable def ec59007_1931_1_1282 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1275

@[reducible] noncomputable def ec59007_1931_1_1285 :
    Nat :=
  Nat.add ec59007_1931_1_743 ec59007_1931_1_1140

@[reducible] noncomputable def ec59007_1931_1_1287 :
    Nat :=
  Nat.add ec59007_1931_1_908 ec59007_1931_1_1077

@[reducible] noncomputable def ec59007_1931_1_1288 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1285

@[reducible] noncomputable def ec59007_1931_1_1289 :
    Nat :=
  Nat.add ec59007_1931_1_997 ec59007_1931_1_1000

@[reducible] noncomputable def ec59007_1931_1_1290 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_263) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_263 (ec59007_1931_1_567 p) (ec59007_1931_1_1176 p)

@[reducible] noncomputable def ec59007_1931_1_1291 :
    Nat :=
  Nat.add ec59007_1931_1_905 ec59007_1931_1_1083

@[reducible] noncomputable def ec59007_1931_1_1292 :
    Nat :=
  Nat.add ec59007_1931_1_1006 ec59007_1931_1_1007

@[reducible] noncomputable def ec59007_1931_1_1293 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1291

@[reducible] noncomputable def ec59007_1931_1_1295 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_366) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_366 (ec59007_1931_1_401 p) (ec59007_1931_1_1229 p)

@[reducible] noncomputable def ec59007_1931_1_1296 :
    Nat :=
  Nat.add ec59007_1931_1_1032 ec59007_1931_1_1019

@[reducible] noncomputable def ec59007_1931_1_1297 :
    Nat :=
  Nat.add ec59007_1931_1_1041 ec59007_1931_1_1024

@[reducible] noncomputable def ec59007_1931_1_1298 :
    Nat :=
  ec59007_1931_1_30 ec59007_1931_1_1296

@[reducible] noncomputable def ec59007_1931_1_1299 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_354) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_354 (ec59007_1931_1_724 p) (ec59007_1931_1_1154 p)

@[reducible] noncomputable def ec59007_1931_1_1300 :
    Nat :=
  ec59007_1931_1_3 ec59007_1931_1_1297

@[reducible] noncomputable def ec59007_1931_1_1302 :
    Nat :=
  Nat.add ec59007_1931_1_1044 ec59007_1931_1_1042

@[reducible] noncomputable def ec59007_1931_1_1303 :
    Nat :=
  Nat.add ec59007_1931_1_1156 ec59007_1931_1_853

@[reducible] noncomputable def ec59007_1931_1_1304 :
    Nat :=
  Nat.add ec59007_1931_1_1015 ec59007_1931_1_1074

@[reducible] noncomputable def ec59007_1931_1_1305 :
    Nat :=
  Nat.add ec59007_1931_1_1055 ec59007_1931_1_1043

@[reducible] noncomputable def ec59007_1931_1_1306 :
    Nat :=
  Nat.add ec59007_1931_1_1158 ec59007_1931_1_843

@[reducible] noncomputable def ec59007_1931_1_1307 :
    Nat :=
  Nat.add ec59007_1931_1_955 ec59007_1931_1_1098

@[reducible] noncomputable def ec59007_1931_1_1308 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1302

@[reducible] noncomputable def ec59007_1931_1_1309 :
    Nat :=
  Nat.add ec59007_1931_1_1067 ec59007_1931_1_1047

@[reducible] noncomputable def ec59007_1931_1_1311 :
    Nat :=
  ec59007_1931_1_26 ec59007_1931_1_1305

@[reducible] noncomputable def ec59007_1931_1_1312 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1304

@[reducible] noncomputable def ec59007_1931_1_1313 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1307

@[reducible] noncomputable def ec59007_1931_1_1314 :
    Nat :=
  ec59007_1931_1_3 ec59007_1931_1_1309

@[reducible] noncomputable def ec59007_1931_1_1315 :
    Nat :=
  Nat.add ec59007_1931_1_1066 ec59007_1931_1_1064

@[reducible] noncomputable def ec59007_1931_1_1316 :
    Nat :=
  Nat.add ec59007_1931_1_1045 ec59007_1931_1_1074

@[reducible] noncomputable def ec59007_1931_1_1317 :
    Nat :=
  ec59007_1931_1_26 ec59007_1931_1_1316

@[reducible] noncomputable def ec59007_1931_1_1318 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1315

@[reducible] noncomputable def ec59007_1931_1_1319 :
    Nat :=
  Nat.add ec59007_1931_1_1062 ec59007_1931_1_1077

@[reducible] noncomputable def ec59007_1931_1_1320 :
    Nat :=
  Nat.add ec59007_1931_1_1076 ec59007_1931_1_1065

@[reducible] noncomputable def ec59007_1931_1_1321 :
    Nat :=
  Nat.add ec59007_1931_1_1143 ec59007_1931_1_932

@[reducible] noncomputable def ec59007_1931_1_1322 :
    Nat :=
  ec59007_1931_1_28 ec59007_1931_1_1320

@[reducible] noncomputable def ec59007_1931_1_1323 :
    Nat :=
  ec59007_1931_1_28 ec59007_1931_1_1319

@[reducible] noncomputable def ec59007_1931_1_1324 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1321

@[reducible] noncomputable def ec59007_1931_1_1325 :
    Nat :=
  Nat.add ec59007_1931_1_1086 ec59007_1931_1_1069

@[reducible] noncomputable def ec59007_1931_1_1327 :
    Nat :=
  Nat.add ec59007_1931_1_1080 ec59007_1931_1_1082

@[reducible] noncomputable def ec59007_1931_1_1328 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1325

@[reducible] noncomputable def ec59007_1931_1_1329 :
    Nat :=
  Nat.add ec59007_1931_1_1223 ec59007_1931_1_744

@[reducible] noncomputable def ec59007_1931_1_1330 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1327

@[reducible] noncomputable def ec59007_1931_1_1332 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec59007_1931_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec59007_1931_1_34 (ec59007_1931_1_1099 p) (ec59007_1931_1_1056 p)

@[reducible] noncomputable def ec59007_1931_1_1333 :
    Nat :=
  Nat.add ec59007_1931_1_1088 ec59007_1931_1_1081

@[reducible] noncomputable def ec59007_1931_1_1334 :
    Nat :=
  Nat.add ec59007_1931_1_1036 ec59007_1931_1_1131

@[reducible] noncomputable def ec59007_1931_1_1335 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1333

@[reducible] noncomputable def ec59007_1931_1_1337 :
    Nat :=
  Nat.add ec59007_1931_1_1087 ec59007_1931_1_1089

@[reducible] noncomputable def ec59007_1931_1_1338 :
    Nat :=
  ec59007_1931_1_37 ec59007_1931_1_1334

@[reducible] noncomputable def ec59007_1931_1_1339 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec59007_1931_1_74 (ec59007_1931_1_1332 p)

@[reducible] noncomputable def ec59007_1931_1_1340 :
    Nat :=
  Nat.add ec59007_1931_1_1239 ec59007_1931_1_755

@[reducible] noncomputable def ec59007_1931_1_1341 :
    Nat :=
  Nat.add ec59007_1931_1_1020 ec59007_1931_1_1147

@[reducible] noncomputable def ec59007_1931_1_1342 :
    Nat :=
  Nat.add ec59007_1931_1_868 ec59007_1931_1_1190

@[reducible] noncomputable def ec59007_1931_1_1346 :
    Nat :=
  Nat.add ec59007_1931_1_1079 ec59007_1931_1_1108

@[reducible] noncomputable def ec59007_1931_1_1347 :
    Nat :=
  ec59007_1931_1_30 ec59007_1931_1_1341

@[reducible] noncomputable def ec59007_1931_1_1348 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_397 (ec59007_1931_1_445 p) (ec59007_1931_1_1295 p)

@[reducible] noncomputable def ec59007_1931_1_1349 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1342

@[reducible] noncomputable def ec59007_1931_1_1350 :
    Nat :=
  Nat.add ec59007_1931_1_866 ec59007_1931_1_1205

@[reducible] noncomputable def ec59007_1931_1_1351 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1346

@[reducible] noncomputable def ec59007_1931_1_1352 :
    Nat :=
  Nat.add ec59007_1931_1_1057 ec59007_1931_1_1150

@[reducible] noncomputable def ec59007_1931_1_1353 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1350

@[reducible] noncomputable def ec59007_1931_1_1355 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_369) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_369 (ec59007_1931_1_432 p) (ec59007_1931_1_1299 p)

@[reducible] noncomputable def ec59007_1931_1_1356 :
    Nat :=
  Nat.add ec59007_1931_1_836 ec59007_1931_1_1226

@[reducible] noncomputable def ec59007_1931_1_1357 :
    Nat :=
  ec59007_1931_1_37 ec59007_1931_1_1352

@[reducible] noncomputable def ec59007_1931_1_1358 :
    Nat :=
  Nat.add ec59007_1931_1_1109 ec59007_1931_1_1093

@[reducible] noncomputable def ec59007_1931_1_1359 :
    Nat :=
  Nat.add ec59007_1931_1_988 ec59007_1931_1_1172

@[reducible] noncomputable def ec59007_1931_1_1360 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1356

@[reducible] noncomputable def ec59007_1931_1_1361 :
    Nat :=
  Nat.add ec59007_1931_1_1092 ec59007_1931_1_1112

@[reducible] noncomputable def ec59007_1931_1_1362 :
    Nat :=
  Nat.add ec59007_1931_1_1096 ec59007_1931_1_1107

@[reducible] noncomputable def ec59007_1931_1_1363 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_286) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_286 (ec59007_1931_1_599 p) (ec59007_1931_1_1290 p)

@[reducible] noncomputable def ec59007_1931_1_1364 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1358

@[reducible] noncomputable def ec59007_1931_1_1365 :
    Nat :=
  Nat.add ec59007_1931_1_882 ec59007_1931_1_1220

@[reducible] noncomputable def ec59007_1931_1_1366 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1362

@[reducible] noncomputable def ec59007_1931_1_1367 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1361

@[reducible] noncomputable def ec59007_1931_1_1368 :
    Nat :=
  Nat.add ec59007_1931_1_1061 ec59007_1931_1_1162

@[reducible] noncomputable def ec59007_1931_1_1369 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1365

@[reducible] noncomputable def ec59007_1931_1_1370 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1368

@[reducible] noncomputable def ec59007_1931_1_1371 :
    Nat :=
  Nat.add ec59007_1931_1_1009 ec59007_1931_1_1182

@[reducible] noncomputable def ec59007_1931_1_1372 :
    Nat :=
  Nat.add ec59007_1931_1_966 ec59007_1931_1_1200

@[reducible] noncomputable def ec59007_1931_1_1373 :
    Nat :=
  Nat.add ec59007_1931_1_919 ec59007_1931_1_1232

@[reducible] noncomputable def ec59007_1931_1_1374 :
    Nat :=
  Nat.add ec59007_1931_1_1105 ec59007_1931_1_1137

@[reducible] noncomputable def ec59007_1931_1_1375 :
    Nat :=
  ec59007_1931_1_24 ec59007_1931_1_1372

@[reducible] noncomputable def ec59007_1931_1_1376 :
    Nat :=
  Nat.add ec59007_1931_1_1075 ec59007_1931_1_1167

@[reducible] noncomputable def ec59007_1931_1_1377 :
    Nat :=
  Nat.add ec59007_1931_1_1117 ec59007_1931_1_1126

@[reducible] noncomputable def ec59007_1931_1_1378 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68812799)) ec59007_1931_1_1374

@[reducible] noncomputable def ec59007_1931_1_1379 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1373

@[reducible] noncomputable def ec59007_1931_1_1380 :
    Nat :=
  Nat.add ec59007_1931_1_1115 ec59007_1931_1_1133

@[reducible] noncomputable def ec59007_1931_1_1381 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1376

@[reducible] noncomputable def ec59007_1931_1_1382 :
    Nat :=
  Nat.add ec59007_1931_1_888 ec59007_1931_1_1260

@[reducible] noncomputable def ec59007_1931_1_1383 :
    Nat :=
  Nat.add ec59007_1931_1_987 ec59007_1931_1_1209

@[reducible] noncomputable def ec59007_1931_1_1384 :
    Nat :=
  Nat.add ec59007_1931_1_1206 ec59007_1931_1_999

@[reducible] noncomputable def ec59007_1931_1_1385 :
    Nat :=
  Nat.add ec59007_1931_1_983 ec59007_1931_1_1214

@[reducible] noncomputable def ec59007_1931_1_1386 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1382

@[reducible] noncomputable def ec59007_1931_1_1387 :
    Nat :=
  ec59007_1931_1_15 ec59007_1931_1_1384

@[reducible] noncomputable def ec59007_1931_1_1389 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1383

@[reducible] noncomputable def ec59007_1931_1_1390 :
    Nat :=
  Nat.add ec59007_1931_1_933 ec59007_1931_1_1245

@[reducible] noncomputable def ec59007_1931_1_1391 :
    Nat :=
  Nat.add ec59007_1931_1_1144 ec59007_1931_1_1129

@[reducible] noncomputable def ec59007_1931_1_1392 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_333) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_333 (ec59007_1931_1_116 p) (ec59007_1931_1_1363 p)

@[reducible] noncomputable def ec59007_1931_1_1393 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1390

@[reducible] noncomputable def ec59007_1931_1_1394 :
    Nat :=
  ec59007_1931_1_15 ec59007_1931_1_1391

@[reducible] noncomputable def ec59007_1931_1_1395 :
    Nat :=
  Nat.add ec59007_1931_1_1004 ec59007_1931_1_1227

@[reducible] noncomputable def ec59007_1931_1_1396 :
    Nat :=
  Nat.add ec59007_1931_1_1221 ec59007_1931_1_1010

@[reducible] noncomputable def ec59007_1931_1_1397 :
    Nat :=
  Nat.add ec59007_1931_1_1152 ec59007_1931_1_1141

@[reducible] noncomputable def ec59007_1931_1_1398 :
    Nat :=
  Nat.add ec59007_1931_1_961 ec59007_1931_1_1252

@[reducible] noncomputable def ec59007_1931_1_1399 :
    Nat :=
  ec59007_1931_1_15 ec59007_1931_1_1396

@[reducible] noncomputable def ec59007_1931_1_1400 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1395

@[reducible] noncomputable def ec59007_1931_1_1401 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18253396259635199)) ec59007_1931_1_1397

@[reducible] noncomputable def ec59007_1931_1_1402 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1398

@[reducible] noncomputable def ec59007_1931_1_1403 :
    Nat :=
  Nat.add ec59007_1931_1_1153 ec59007_1931_1_1155

@[reducible] noncomputable def ec59007_1931_1_1404 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_415) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_415 (ec59007_1931_1_403 p) (ec59007_1931_1_1348 p)

@[reducible] noncomputable def ec59007_1931_1_1405 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1403

@[reducible] noncomputable def ec59007_1931_1_1406 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_396) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_396 (ec59007_1931_1_401 p) (ec59007_1931_1_1355 p)

@[reducible] noncomputable def ec59007_1931_1_1407 :
    Nat :=
  Nat.add ec59007_1931_1_1100 ec59007_1931_1_1187

@[reducible] noncomputable def ec59007_1931_1_1408 :
    Nat :=
  Nat.add ec59007_1931_1_990 ec59007_1931_1_1265

@[reducible] noncomputable def ec59007_1931_1_1409 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1408

@[reducible] noncomputable def ec59007_1931_1_1410 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_363) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_363 ec59007_1931_1_48 (ec59007_1931_1_1392 p)

@[reducible] noncomputable def ec59007_1931_1_1411 :
    Nat :=
  Nat.add ec59007_1931_1_972 ec59007_1931_1_1279

@[reducible] noncomputable def ec59007_1931_1_1412 :
    Nat :=
  Nat.add ec59007_1931_1_1119 ec59007_1931_1_1185

@[reducible] noncomputable def ec59007_1931_1_1414 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1411

@[reducible] noncomputable def ec59007_1931_1_1415 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1412

@[reducible] noncomputable def ec59007_1931_1_1416 :
    Nat :=
  Nat.add ec59007_1931_1_1111 ec59007_1931_1_1198

@[reducible] noncomputable def ec59007_1931_1_1417 :
    Nat :=
  Nat.add ec59007_1931_1_1312 ec59007_1931_1_860

@[reducible] noncomputable def ec59007_1931_1_1418 :
    Nat :=
  Nat.add ec59007_1931_1_1170 ec59007_1931_1_1161

@[reducible] noncomputable def ec59007_1931_1_1420 :
    Nat :=
  Nat.add ec59007_1931_1_982 ec59007_1931_1_1292

@[reducible] noncomputable def ec59007_1931_1_1421 :
    Nat :=
  Nat.add ec59007_1931_1_989 ec59007_1931_1_1289

@[reducible] noncomputable def ec59007_1931_1_1422 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1420

@[reducible] noncomputable def ec59007_1931_1_1423 :
    Nat :=
  ec59007_1931_1_25 ec59007_1931_1_1421

@[reducible] noncomputable def ec59007_1931_1_1425 :
    Nat :=
  Nat.add ec59007_1931_1_1180 ec59007_1931_1_1168

@[reducible] noncomputable def ec59007_1931_1_1426 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_374 ec59007_1931_1_52 (ec59007_1931_1_1410 p)

@[reducible] noncomputable def ec59007_1931_1_1427 :
    Nat :=
  Nat.add ec59007_1931_1_1169 ec59007_1931_1_1186

@[reducible] noncomputable def ec59007_1931_1_1428 :
    Nat :=
  Nat.add ec59007_1931_1_1136 ec59007_1931_1_1242

@[reducible] noncomputable def ec59007_1931_1_1430 :
    Nat :=
  Nat.add ec59007_1931_1_1145 ec59007_1931_1_1240

@[reducible] noncomputable def ec59007_1931_1_1431 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec59007_1931_1_1428

@[reducible] noncomputable def ec59007_1931_1_1432 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_430) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_430 (ec59007_1931_1_394 p) (ec59007_1931_1_1404 p)

@[reducible] noncomputable def ec59007_1931_1_1433 :
    Nat :=
  Nat.add ec59007_1931_1_1148 ec59007_1931_1_1253

@[reducible] noncomputable def ec59007_1931_1_1434 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_412) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_412 (ec59007_1931_1_445 p) (ec59007_1931_1_1406 p)

@[reducible] noncomputable def ec59007_1931_1_1435 :
    Nat :=
  ec59007_1931_1_26 ec59007_1931_1_1433

@[reducible] noncomputable def ec59007_1931_1_1437 :
    Nat :=
  Nat.add ec59007_1931_1_1071 ec59007_1931_1_1303

@[reducible] noncomputable def ec59007_1931_1_1438 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1437

@[reducible] noncomputable def ec59007_1931_1_1439 :
    Nat :=
  Nat.add ec59007_1931_1_1288 ec59007_1931_1_1134

@[reducible] noncomputable def ec59007_1931_1_1440 :
    Nat :=
  Nat.add ec59007_1931_1_1199 ec59007_1931_1_1210

@[reducible] noncomputable def ec59007_1931_1_1441 :
    Nat :=
  Nat.add ec59007_1931_1_1197 ec59007_1931_1_1224

@[reducible] noncomputable def ec59007_1931_1_1442 :
    Nat :=
  Nat.add ec59007_1931_1_1159 ec59007_1931_1_1287

@[reducible] noncomputable def ec59007_1931_1_1443 :
    Nat :=
  Nat.add ec59007_1931_1_1230 ec59007_1931_1_1203

@[reducible] noncomputable def ec59007_1931_1_1444 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1442

@[reducible] noncomputable def ec59007_1931_1_1445 :
    Nat :=
  Nat.add ec59007_1931_1_1201 ec59007_1931_1_1235

@[reducible] noncomputable def ec59007_1931_1_1446 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_398) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_398 (ec59007_1931_1_423 p) (ec59007_1931_1_1426 p)

@[reducible] noncomputable def ec59007_1931_1_1447 :
    Nat :=
  Nat.add ec59007_1931_1_1125 ec59007_1931_1_1306

@[reducible] noncomputable def ec59007_1931_1_1448 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1447

@[reducible] noncomputable def ec59007_1931_1_1450 :
    Nat :=
  Nat.add ec59007_1931_1_1222 ec59007_1931_1_1259

@[reducible] noncomputable def ec59007_1931_1_1451 :
    Nat :=
  Nat.add ec59007_1931_1_1084 ec59007_1931_1_1337

@[reducible] noncomputable def ec59007_1931_1_1452 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_438) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_438 (ec59007_1931_1_403 p) (ec59007_1931_1_1434 p)

@[reducible] noncomputable def ec59007_1931_1_1453 :
    Nat :=
  Nat.add ec59007_1931_1_1216 ec59007_1931_1_1267

@[reducible] noncomputable def ec59007_1931_1_1454 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1451

@[reducible] noncomputable def ec59007_1931_1_1455 :
    Nat :=
  Nat.add ec59007_1931_1_1234 ec59007_1931_1_1281

@[reducible] noncomputable def ec59007_1931_1_1456 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_455) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_455 (ec59007_1931_1_634 p) (ec59007_1931_1_1432 p)

@[reducible] noncomputable def ec59007_1931_1_1457 :
    Nat :=
  Nat.add ec59007_1931_1_1114 ec59007_1931_1_1377

@[reducible] noncomputable def ec59007_1931_1_1458 :
    Nat :=
  ec59007_1931_1_5 ec59007_1931_1_1457

@[reducible] noncomputable def ec59007_1931_1_1459 :
    Nat :=
  Nat.add ec59007_1931_1_1122 ec59007_1931_1_1380

@[reducible] noncomputable def ec59007_1931_1_1460 :
    Nat :=
  Nat.add ec59007_1931_1_1177 ec59007_1931_1_1338

@[reducible] noncomputable def ec59007_1931_1_1461 :
    Nat :=
  Nat.add ec59007_1931_1_1379 ec59007_1931_1_1128

@[reducible] noncomputable def ec59007_1931_1_1462 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_456) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_456 (ec59007_1931_1_394 p) (ec59007_1931_1_1452 p)

@[reducible] noncomputable def ec59007_1931_1_1464 :
    Nat :=
  Nat.add ec59007_1931_1_1248 ec59007_1931_1_1314

@[reducible] noncomputable def ec59007_1931_1_1465 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_410) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_410 (ec59007_1931_1_585 p) (ec59007_1931_1_1446 p)

@[reducible] noncomputable def ec59007_1931_1_1466 :
    Nat :=
  Nat.add ec59007_1931_1_1393 ec59007_1931_1_1146

@[reducible] noncomputable def ec59007_1931_1_1467 :
    Nat :=
  Nat.add ec59007_1931_1_1188 ec59007_1931_1_1357

@[reducible] noncomputable def ec59007_1931_1_1468 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_474) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_474 (ec59007_1931_1_44 p) (ec59007_1931_1_1456 p)

@[reducible] noncomputable def ec59007_1931_1_1469 :
    Nat :=
  Nat.add ec59007_1931_1_1360 ec59007_1931_1_1202

@[reducible] noncomputable def ec59007_1931_1_1472 :
    Nat :=
  Nat.add ec59007_1931_1_1273 ec59007_1931_1_1328

@[reducible] noncomputable def ec59007_1931_1_1473 :
    Nat :=
  Nat.add ec59007_1931_1_1249 ec59007_1931_1_1349

@[reducible] noncomputable def ec59007_1931_1_1474 :
    Nat :=
  Nat.add ec59007_1931_1_1300 ec59007_1931_1_1308

@[reducible] noncomputable def ec59007_1931_1_1475 :
    Nat :=
  Nat.add ec59007_1931_1_1298 ec59007_1931_1_1311

@[reducible] noncomputable def ec59007_1931_1_1476 :
    Nat :=
  Nat.add ec59007_1931_1_1323 ec59007_1931_1_1293

@[reducible] noncomputable def ec59007_1931_1_1477 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_439) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_439 (ec59007_1931_1_383 p) (ec59007_1931_1_1465 p)

@[reducible] noncomputable def ec59007_1931_1_1478 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_485) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_485 (ec59007_1931_1_45 p) (ec59007_1931_1_1468 p)

@[reducible] noncomputable def ec59007_1931_1_1479 :
    Nat :=
  Nat.add ec59007_1931_1_1370 ec59007_1931_1_1254

@[reducible] noncomputable def ec59007_1931_1_1480 :
    Nat :=
  Nat.add ec59007_1931_1_1127 ec59007_1931_1_1430

@[reducible] noncomputable def ec59007_1931_1_1481 :
    Nat :=
  Nat.add ec59007_1931_1_1261 ec59007_1931_1_1387

@[reducible] noncomputable def ec59007_1931_1_1482 :
    Nat :=
  Nat.add ec59007_1931_1_1381 ec59007_1931_1_1270

@[reducible] noncomputable def ec59007_1931_1_1483 :
    Nat :=
  Nat.add ec59007_1931_1_1375 ec59007_1931_1_1280

@[reducible] noncomputable def ec59007_1931_1_1485 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_450) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_450 ec59007_1931_1_56 (ec59007_1931_1_1477 p)

@[reducible] noncomputable def ec59007_1931_1_1486 :
    Nat :=
  Nat.add ec59007_1931_1_1263 ec59007_1931_1_1402

@[reducible] noncomputable def ec59007_1931_1_1487 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_471) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_471 (ec59007_1931_1_634 p) (ec59007_1931_1_1462 p)

@[reducible] noncomputable def ec59007_1931_1_1488 :
    Nat :=
  Nat.add ec59007_1931_1_1272 ec59007_1931_1_1399

@[reducible] noncomputable def ec59007_1931_1_1489 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_496 (ec59007_1931_1_395 p) (ec59007_1931_1_1478 p)

@[reducible] noncomputable def ec59007_1931_1_1490 :
    Nat :=
  Nat.add ec59007_1931_1_1313 ec59007_1931_1_1386

@[reducible] noncomputable def ec59007_1931_1_1491 :
    Nat :=
  Nat.add ec59007_1931_1_1330 ec59007_1931_1_1366

@[reducible] noncomputable def ec59007_1931_1_1492 :
    Nat :=
  Nat.add ec59007_1931_1_1318 ec59007_1931_1_1385

@[reducible] noncomputable def ec59007_1931_1_1493 :
    Nat :=
  Nat.add ec59007_1931_1_1335 ec59007_1931_1_1367

@[reducible] noncomputable def ec59007_1931_1_1494 :
    Nat :=
  Nat.add ec59007_1931_1_1179 ec59007_1931_1_1441

@[reducible] noncomputable def ec59007_1931_1_1495 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_488) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_488 (ec59007_1931_1_44 p) (ec59007_1931_1_1487 p)

@[reducible] noncomputable def ec59007_1931_1_1496 :
    Nat :=
  Nat.add ec59007_1931_1_1282 ec59007_1931_1_1422

@[reducible] noncomputable def ec59007_1931_1_1498 :
    Nat :=
  Nat.add ec59007_1931_1_1231 ec59007_1931_1_1440

@[reducible] noncomputable def ec59007_1931_1_1500 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_470) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_470 (ec59007_1931_1_524 p) (ec59007_1931_1_1485 p)

@[reducible] noncomputable def ec59007_1931_1_1501 :
    Nat :=
  Nat.add ec59007_1931_1_1329 ec59007_1931_1_1407

@[reducible] noncomputable def ec59007_1931_1_1502 :
    Nat :=
  Nat.add ec59007_1931_1_1359 ec59007_1931_1_1389

@[reducible] noncomputable def ec59007_1931_1_1503 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_495) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_495 (ec59007_1931_1_45 p) (ec59007_1931_1_1495 p)

@[reducible] noncomputable def ec59007_1931_1_1504 :
    Nat :=
  Nat.add ec59007_1931_1_1371 ec59007_1931_1_1400

@[reducible] noncomputable def ec59007_1931_1_1505 :
    Nat :=
  Nat.add ec59007_1931_1_1340 ec59007_1931_1_1416

@[reducible] noncomputable def ec59007_1931_1_1506 :
    Nat :=
  Nat.add ec59007_1931_1_1414 ec59007_1931_1_1353

@[reducible] noncomputable def ec59007_1931_1_1507 :
    Nat :=
  Nat.add ec59007_1931_1_1317 ec59007_1931_1_1431

@[reducible] noncomputable def ec59007_1931_1_1508 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_510) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_510 ec59007_1931_1_526 (ec59007_1931_1_1489 p)

@[reducible] noncomputable def ec59007_1931_1_1509 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_487) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_487 ec59007_1931_1_55 (ec59007_1931_1_1500 p)

@[reducible] noncomputable def ec59007_1931_1_1510 :
    Nat :=
  Nat.add ec59007_1931_1_1394 ec59007_1931_1_1401

@[reducible] noncomputable def ec59007_1931_1_1511 :
    Nat :=
  Nat.add ec59007_1931_1_1423 ec59007_1931_1_1369

@[reducible] noncomputable def ec59007_1931_1_1512 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_512) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_512 (ec59007_1931_1_395 p) (ec59007_1931_1_1503 p)

@[reducible] noncomputable def ec59007_1931_1_1513 :
    Nat :=
  Nat.add ec59007_1931_1_1238 ec59007_1931_1_1460

@[reducible] noncomputable def ec59007_1931_1_1514 :
    Nat :=
  Nat.add ec59007_1931_1_1264 ec59007_1931_1_1461

@[reducible] noncomputable def ec59007_1931_1_1515 :
    Nat :=
  Nat.add ec59007_1931_1_1178 ec59007_1931_1_1476

@[reducible] noncomputable def ec59007_1931_1_1516 :
    Nat :=
  Nat.add ec59007_1931_1_1256 ec59007_1931_1_1467

@[reducible] noncomputable def ec59007_1931_1_1517 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_497) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_497 (ec59007_1931_1_503 p) (ec59007_1931_1_1509 p)

@[reducible] noncomputable def ec59007_1931_1_1518 :
    Nat :=
  Nat.add ec59007_1931_1_1278 ec59007_1931_1_1466

@[reducible] noncomputable def ec59007_1931_1_1519 :
    Nat :=
  Nat.add ec59007_1931_1_1418 ec59007_1931_1_1427

@[reducible] noncomputable def ec59007_1931_1_1520 :
    Nat :=
  Nat.add ec59007_1931_1_1250 ec59007_1931_1_1472

@[reducible] noncomputable def ec59007_1931_1_1521 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_519) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_519 ec59007_1931_1_526 (ec59007_1931_1_1512 p)

@[reducible] noncomputable def ec59007_1931_1_1522 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_507) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_507 ec59007_1931_1_42 (ec59007_1931_1_1517 p)

@[reducible] noncomputable def ec59007_1931_1_1523 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_517) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_517 (ec59007_1931_1_754 p) (ec59007_1931_1_1508 p)

@[reducible] noncomputable def ec59007_1931_1_1524 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_522) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_522 ec59007_1931_1_41 (ec59007_1931_1_1522 p)

@[reducible] noncomputable def ec59007_1931_1_1525 :
    Nat :=
  Nat.add ec59007_1931_1_1458 ec59007_1931_1_1409

@[reducible] noncomputable def ec59007_1931_1_1526 :
    Nat :=
  Nat.add ec59007_1931_1_1448 ec59007_1931_1_1444

@[reducible] noncomputable def ec59007_1931_1_1527 :
    Nat :=
  Nat.add ec59007_1931_1_1324 ec59007_1931_1_1486

@[reducible] noncomputable def ec59007_1931_1_1528 :
    Nat :=
  Nat.add ec59007_1931_1_1378 ec59007_1931_1_1475

@[reducible] noncomputable def ec59007_1931_1_1529 :
    Nat :=
  Nat.add ec59007_1931_1_1405 ec59007_1931_1_1469

@[reducible] noncomputable def ec59007_1931_1_1530 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_532) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_532 (ec59007_1931_1_162 p) (ec59007_1931_1_1524 p)

@[reducible] noncomputable def ec59007_1931_1_1531 :
    Nat :=
  Nat.add ec59007_1931_1_1322 ec59007_1931_1_1491

@[reducible] noncomputable def ec59007_1931_1_1533 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_533) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_533 (ec59007_1931_1_692 p) (ec59007_1931_1_1523 p)

@[reducible] noncomputable def ec59007_1931_1_1534 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_529) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_529 (ec59007_1931_1_754 p) (ec59007_1931_1_1521 p)

@[reducible] noncomputable def ec59007_1931_1_1535 :
    Nat :=
  Nat.add ec59007_1931_1_1364 ec59007_1931_1_1493

@[reducible] noncomputable def ec59007_1931_1_1536 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_547) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_547 (ec59007_1931_1_432 p) (ec59007_1931_1_1530 p)

@[reducible] noncomputable def ec59007_1931_1_1537 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_542) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_542 (ec59007_1931_1_124 p) (ec59007_1931_1_1533 p)

@[reducible] noncomputable def ec59007_1931_1_1538 :
    Nat :=
  Nat.add ec59007_1931_1_1445 ec59007_1931_1_1474

@[reducible] noncomputable def ec59007_1931_1_1539 :
    Nat :=
  Nat.add ec59007_1931_1_1415 ec59007_1931_1_1490

@[reducible] noncomputable def ec59007_1931_1_1540 :
    Nat :=
  Nat.add ec59007_1931_1_1439 ec59007_1931_1_1480

@[reducible] noncomputable def ec59007_1931_1_1541 :
    Nat :=
  Nat.add ec59007_1931_1_1347 ec59007_1931_1_1507

@[reducible] noncomputable def ec59007_1931_1_1542 :
    Nat :=
  Nat.add ec59007_1931_1_1454 ec59007_1931_1_1473

@[reducible] noncomputable def ec59007_1931_1_1543 :
    Nat :=
  Nat.add ec59007_1931_1_1443 ec59007_1931_1_1481

@[reducible] noncomputable def ec59007_1931_1_1544 :
    Nat :=
  Nat.add ec59007_1931_1_1351 ec59007_1931_1_1510

@[reducible] noncomputable def ec59007_1931_1_1545 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_552) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_552 (ec59007_1931_1_170 p) (ec59007_1931_1_1537 p)

@[reducible] noncomputable def ec59007_1931_1_1546 :
    Nat :=
  Nat.add ec59007_1931_1_1425 ec59007_1931_1_1494

@[reducible] noncomputable def ec59007_1931_1_1547 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_553) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_553 (ec59007_1931_1_401 p) (ec59007_1931_1_1536 p)

@[reducible] noncomputable def ec59007_1931_1_1548 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_543) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_543 (ec59007_1931_1_692 p) (ec59007_1931_1_1534 p)

@[reducible] noncomputable def ec59007_1931_1_1549 :
    Nat :=
  Nat.add ec59007_1931_1_1450 ec59007_1931_1_1488

@[reducible] noncomputable def ec59007_1931_1_1550 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_551) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_551 (ec59007_1931_1_124 p) (ec59007_1931_1_1548 p)

@[reducible] noncomputable def ec59007_1931_1_1551 :
    Nat :=
  Nat.add ec59007_1931_1_1483 ec59007_1931_1_1459

@[reducible] noncomputable def ec59007_1931_1_1552 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_565) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_565 (ec59007_1931_1_393 p) (ec59007_1931_1_1545 p)

@[reducible] noncomputable def ec59007_1931_1_1553 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_566) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_566 (ec59007_1931_1_445 p) (ec59007_1931_1_1547 p)

@[reducible] noncomputable def ec59007_1931_1_1554 :
    Nat :=
  Nat.add ec59007_1931_1_1417 ec59007_1931_1_1515

@[reducible] noncomputable def ec59007_1931_1_1555 :
    Nat :=
  Nat.add ec59007_1931_1_1464 ec59007_1931_1_1492

@[reducible] noncomputable def ec59007_1931_1_1556 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_563) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_563 (ec59007_1931_1_170 p) (ec59007_1931_1_1550 p)

@[reducible] noncomputable def ec59007_1931_1_1557 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_570) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_570 (ec59007_1931_1_403 p) (ec59007_1931_1_1553 p)

@[reducible] noncomputable def ec59007_1931_1_1558 :
    Nat :=
  Nat.add ec59007_1931_1_1453 ec59007_1931_1_1513

@[reducible] noncomputable def ec59007_1931_1_1559 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_572) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_572 (ec59007_1931_1_393 p) (ec59007_1931_1_1556 p)

@[reducible] noncomputable def ec59007_1931_1_1560 :
    Nat :=
  Nat.add ec59007_1931_1_1455 ec59007_1931_1_1516

@[reducible] noncomputable def ec59007_1931_1_1561 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_580) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_580 (ec59007_1931_1_394 p) (ec59007_1931_1_1557 p)

@[reducible] noncomputable def ec59007_1931_1_1562 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_568) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_568 (ec59007_1931_1_936 p) (ec59007_1931_1_1552 p)

@[reducible] noncomputable def ec59007_1931_1_1563 :
    Nat :=
  Nat.add ec59007_1931_1_1435 ec59007_1931_1_1525

@[reducible] noncomputable def ec59007_1931_1_1564 :
    Nat :=
  Nat.add ec59007_1931_1_1438 ec59007_1931_1_1526

@[reducible] noncomputable def ec59007_1931_1_1565 :
    Nat :=
  Nat.add ec59007_1931_1_1479 ec59007_1931_1_1514

@[reducible] noncomputable def ec59007_1931_1_1566 :
    Nat :=
  Nat.add ec59007_1931_1_1482 ec59007_1931_1_1518

@[reducible] noncomputable def ec59007_1931_1_1567 :
    Nat :=
  Nat.add ec59007_1931_1_1506 ec59007_1931_1_1502

@[reducible] noncomputable def ec59007_1931_1_1568 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_595) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_595 (ec59007_1931_1_634 p) (ec59007_1931_1_1561 p)

@[reducible] noncomputable def ec59007_1931_1_1569 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_577) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_577 (ec59007_1931_1_936 p) (ec59007_1931_1_1559 p)

@[reducible] noncomputable def ec59007_1931_1_1570 :
    Nat :=
  Nat.add ec59007_1931_1_1511 ec59007_1931_1_1504

@[reducible] noncomputable def ec59007_1931_1_1571 :
    Nat :=
  Nat.add ec59007_1931_1_1496 ec59007_1931_1_1520

@[reducible] noncomputable def ec59007_1931_1_1572 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_604 (ec59007_1931_1_44 p) (ec59007_1931_1_1568 p)

@[reducible] noncomputable def ec59007_1931_1_1573 :
    Nat :=
  Nat.add ec59007_1931_1_1501 ec59007_1931_1_1519

@[reducible] noncomputable def ec59007_1931_1_1574 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_579) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_579 (ec59007_1931_1_1106 p) (ec59007_1931_1_1562 p)

@[reducible] noncomputable def ec59007_1931_1_1575 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_619) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_619 (ec59007_1931_1_45 p) (ec59007_1931_1_1572 p)

@[reducible] noncomputable def ec59007_1931_1_1576 :
    Nat :=
  Nat.add ec59007_1931_1_1498 ec59007_1931_1_1527

@[reducible] noncomputable def ec59007_1931_1_1577 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_638) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_638 (ec59007_1931_1_395 p) (ec59007_1931_1_1575 p)

@[reducible] noncomputable def ec59007_1931_1_1579 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_589 (ec59007_1931_1_1106 p) (ec59007_1931_1_1569 p)

@[reducible] noncomputable def ec59007_1931_1_1582 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_590) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_590 (ec59007_1931_1_947 p) (ec59007_1931_1_1574 p)

@[reducible] noncomputable def ec59007_1931_1_1584 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_661) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_661 (ec59007_1931_1_754 p) (ec59007_1931_1_1577 p)

@[reducible] noncomputable def ec59007_1931_1_1585 :
    Nat :=
  Nat.add ec59007_1931_1_1505 ec59007_1931_1_1546

@[reducible] noncomputable def ec59007_1931_1_1586 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_606) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_606 (ec59007_1931_1_549 p) (ec59007_1931_1_1582 p)

@[reducible] noncomputable def ec59007_1931_1_1587 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_602) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_602 (ec59007_1931_1_947 p) (ec59007_1931_1_1579 p)

@[reducible] noncomputable def ec59007_1931_1_1588 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_616) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_616 ec59007_1931_1_49 (ec59007_1931_1_1586 p)

@[reducible] noncomputable def ec59007_1931_1_1589 :
    Nat :=
  Nat.add ec59007_1931_1_1528 ec59007_1931_1_1531

@[reducible] noncomputable def ec59007_1931_1_1590 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_667) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_667 (ec59007_1931_1_692 p) (ec59007_1931_1_1584 p)

@[reducible] noncomputable def ec59007_1931_1_1592 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_637) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_637 ec59007_1931_1_50 (ec59007_1931_1_1588 p)

@[reducible] noncomputable def ec59007_1931_1_1593 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_623) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_623 (ec59007_1931_1_549 p) (ec59007_1931_1_1587 p)

@[reducible] noncomputable def ec59007_1931_1_1594 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_677) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_677 (ec59007_1931_1_124 p) (ec59007_1931_1_1590 p)

@[reducible] noncomputable def ec59007_1931_1_1595 :
    Nat :=
  Nat.add ec59007_1931_1_1544 ec59007_1931_1_1529

@[reducible] noncomputable def ec59007_1931_1_1596 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_658) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_658 (ec59007_1931_1_119 p) (ec59007_1931_1_1592 p)

@[reducible] noncomputable def ec59007_1931_1_1597 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_643) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_643 ec59007_1931_1_49 (ec59007_1931_1_1593 p)

@[reducible] noncomputable def ec59007_1931_1_1598 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_685) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_685 (ec59007_1931_1_170 p) (ec59007_1931_1_1594 p)

@[reducible] noncomputable def ec59007_1931_1_1599 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_657) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_657 ec59007_1931_1_50 (ec59007_1931_1_1597 p)

@[reducible] noncomputable def ec59007_1931_1_1600 :
    Nat :=
  Nat.add ec59007_1931_1_1542 ec59007_1931_1_1539

@[reducible] noncomputable def ec59007_1931_1_1601 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_666) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_666 (ec59007_1931_1_427 p) (ec59007_1931_1_1596 p)

@[reducible] noncomputable def ec59007_1931_1_1602 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_665 (ec59007_1931_1_119 p) (ec59007_1931_1_1599 p)

@[reducible] noncomputable def ec59007_1931_1_1603 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_687) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_687 (ec59007_1931_1_399 p) (ec59007_1931_1_1598 p)

@[reducible] noncomputable def ec59007_1931_1_1604 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_672) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_672 (ec59007_1931_1_132 p) (ec59007_1931_1_1601 p)

@[reducible] noncomputable def ec59007_1931_1_1605 :
    Nat :=
  Nat.add ec59007_1931_1_1538 ec59007_1931_1_1551

@[reducible] noncomputable def ec59007_1931_1_1606 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_695) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_695 (ec59007_1931_1_58 p) (ec59007_1931_1_1603 p)

@[reducible] noncomputable def ec59007_1931_1_1607 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_670) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_670 (ec59007_1931_1_427 p) (ec59007_1931_1_1602 p)

@[reducible] noncomputable def ec59007_1931_1_1608 :
    Nat :=
  Nat.add ec59007_1931_1_1555 ec59007_1931_1_1540

@[reducible] noncomputable def ec59007_1931_1_1609 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_681) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_681 (ec59007_1931_1_426 p) (ec59007_1931_1_1604 p)

@[reducible] noncomputable def ec59007_1931_1_1610 :
    Nat :=
  Nat.add ec59007_1931_1_1543 ec59007_1931_1_1558

@[reducible] noncomputable def ec59007_1931_1_1611 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_682) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_682 (ec59007_1931_1_132 p) (ec59007_1931_1_1607 p)

@[reducible] noncomputable def ec59007_1931_1_1612 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_698) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_698 (ec59007_1931_1_393 p) (ec59007_1931_1_1606 p)

@[reducible] noncomputable def ec59007_1931_1_1613 :
    Nat :=
  Nat.add ec59007_1931_1_1564 ec59007_1931_1_1535

@[reducible] noncomputable def ec59007_1931_1_1614 :
    Nat :=
  Nat.add ec59007_1931_1_1541 ec59007_1931_1_1563

@[reducible] noncomputable def ec59007_1931_1_1615 :
    Nat :=
  Nat.add ec59007_1931_1_1549 ec59007_1931_1_1560

@[reducible] noncomputable def ec59007_1931_1_1616 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_689) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_689 (ec59007_1931_1_426 p) (ec59007_1931_1_1611 p)

@[reducible] noncomputable def ec59007_1931_1_1617 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_690) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_690 (ec59007_1931_1_877 p) (ec59007_1931_1_1609 p)

@[reducible] noncomputable def ec59007_1931_1_1619 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_696) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_696 (ec59007_1931_1_343 p) (ec59007_1931_1_1617 p)

@[reducible] noncomputable def ec59007_1931_1_1620 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_705) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_705 (ec59007_1931_1_1106 p) (ec59007_1931_1_1612 p)

@[reducible] noncomputable def ec59007_1931_1_1621 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_694) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_694 (ec59007_1931_1_877 p) (ec59007_1931_1_1616 p)

@[reducible] noncomputable def ec59007_1931_1_1624 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)

@[reducible] noncomputable def ec59007_1931_1_1636 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_700) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_700 (ec59007_1931_1_343 p) (ec59007_1931_1_1621 p)

@[reducible] noncomputable def ec59007_1931_1_1641 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)

@[reducible] noncomputable def ec59007_1931_1_1652 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_716) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_716 (ec59007_1931_1_947 p) (ec59007_1931_1_1620 p)

@[reducible] noncomputable def ec59007_1931_1_1653 :
    Nat :=
  Nat.add ec59007_1931_1_1567 ec59007_1931_1_1565

@[reducible] noncomputable def ec59007_1931_1_1655 :
    Nat :=
  Nat.add ec59007_1931_1_1570 ec59007_1931_1_1566

@[reducible] noncomputable def ec59007_1931_1_1656 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_741) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_741 (ec59007_1931_1_549 p) (ec59007_1931_1_1652 p)

@[reducible] noncomputable def ec59007_1931_1_1657 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_750) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_750 (ec59007_1931_1_422 p) (ec59007_1931_1_1656 p)

@[reducible] noncomputable def ec59007_1931_1_1658 :
    Nat :=
  Nat.add ec59007_1931_1_1554 ec59007_1931_1_1589

@[reducible] noncomputable def ec59007_1931_1_1659 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_760) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_760 (ec59007_1931_1_119 p) (ec59007_1931_1_1657 p)

@[reducible] noncomputable def ec59007_1931_1_1660 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_769) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_769 (ec59007_1931_1_427 p) (ec59007_1931_1_1659 p)

@[reducible] noncomputable def ec59007_1931_1_1661 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_782) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_782 (ec59007_1931_1_132 p) (ec59007_1931_1_1660 p)

@[reducible] noncomputable def ec59007_1931_1_1662 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_787) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_787 (ec59007_1931_1_426 p) (ec59007_1931_1_1661 p)

@[reducible] noncomputable def ec59007_1931_1_1663 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_804) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_804 (ec59007_1931_1_343 p) (ec59007_1931_1_1662 p)

@[reducible] noncomputable def ec59007_1931_1_1664 :
    Nat :=
  Nat.add ec59007_1931_1_1595 ec59007_1931_1_1576

@[reducible] noncomputable def ec59007_1931_1_1666 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)

@[reducible] noncomputable def ec59007_1931_1_1679 :
    Nat :=
  Nat.add ec59007_1931_1_1573 ec59007_1931_1_1605

@[reducible] noncomputable def ec59007_1931_1_1684 :
    Nat :=
  Nat.add ec59007_1931_1_1571 ec59007_1931_1_1614

@[reducible] noncomputable def ec59007_1931_1_1685 :
    Nat :=
  Nat.add ec59007_1931_1_1585 ec59007_1931_1_1608

@[reducible] noncomputable def ec59007_1931_1_1686 :
    Nat :=
  Nat.add ec59007_1931_1_1613 ec59007_1931_1_1600

@[reducible] noncomputable def ec59007_1931_1_1687 :
    Nat :=
  Nat.add ec59007_1931_1_1610 ec59007_1931_1_1653

@[reducible] noncomputable def ec59007_1931_1_1688 :
    Nat :=
  Nat.add ec59007_1931_1_1615 ec59007_1931_1_1655

@[reducible] noncomputable def ec59007_1931_1_1689 :
    Nat :=
  Nat.add ec59007_1931_1_1658 ec59007_1931_1_1664

@[reducible] noncomputable def ec59007_1931_1_1692 :
    Nat :=
  Nat.add ec59007_1931_1_1684 ec59007_1931_1_1686

@[reducible] noncomputable def ec59007_1931_1_1738 :
    Nat :=
  Nat.add ec59007_1931_1_1689 ec59007_1931_1_1692

end OAI.NumberTheory.ABC.Effective.Price
end


