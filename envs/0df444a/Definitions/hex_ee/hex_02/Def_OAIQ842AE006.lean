-- Prove2me | Definitions.hex_ee.hex_02.Def_OAIQ842AE006
-- name    : OAIQ842AE006
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:18:25.895268+00:00
-- url     : https://prove2.me/theorems/ee02b757-873f-5eb5-8b84-3fc72c56af16
-- title:
--   Definitions bundle OAIQ842AE006 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2752 declarations of OpenAI's Lean: 2752 definitions. The definitions and types are `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_79`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_81`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_83`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_84`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_88`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_89`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_90`, `OAI.NumberTheory.ABC.Effective.Fold.ec4237_2497_1_94`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_10`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_11`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_12`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_13`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_25`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_34`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_55`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_80`, `OAI.NumberTheory.ABC.Effective.Line.Root.Killed`, `OAI.NumberTheory.ABC.Effective.Line.data`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_0`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_10`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_100`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_101`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_102`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_103`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_104`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_105`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_106`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_107`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_108`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_109`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_11`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_110`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_111`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_112`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_113`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_114`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_115`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_116`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_118`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_119` and 2712 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ABC_Effective_Fold_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/PaddedPath.lean), [`ABC_Effective_Fold_SimultaneousTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/SimultaneousTransport.lean), [`ABC_Effective_Line_DerivativeEstimate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Line/DerivativeEstimate.lean), [`ABC_Effective_Line_FrobeniusExtraction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Line/FrobeniusExtraction.lean), [`ABC_Effective_Price_Budget`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Price/Budget.lean).
--
--   **Imports.** It imports the bundles `OAIQ842AE000`, `OAIQ842AE001` and `OAIQ842AE002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ842AE010` and `OAIQ842AE011`; the statements `OAI_NumberTheory_ABC_Effective_Price_ec59007_1470_1_447`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_447_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_558`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_558_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4102`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4102_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4938` and `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4938_q842`.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Monoid.ToMulBot
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.TransferInstance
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
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000
import Definitions.hex_f1.hex_24.Def_OAIQ842AE001
import Definitions.hex_ec.hex_19.Def_OAIQ842AE002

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
@[reducible] noncomputable def ec4237_2497_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4237_2497_1_53

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec4237_2497_1_53

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec4237_2497_1_53

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec4237_2497_1_53

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec4237_2497_1_53

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec4237_2497_1_53

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec4237_2497_1_53

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec4237_2497_1_53

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_SimultaneousTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Folding result for the one-target argument

Combine box expansion and repair modulo the auxiliary primes to construct the network.
-/

namespace OAI.NumberTheory.ABC.Effective.Fold

@[reducible] noncomputable def ec68313_865_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec68313_865_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec68313_865_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec68313_865_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec68313_865_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec68313_865_1_12

@[reducible] noncomputable def ec68313_865_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec68313_865_1_27

@[reducible] noncomputable def ec68313_865_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec68313_865_1_54

@[reducible] noncomputable def ec68313_865_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec68313_865_1_78

end OAI.NumberTheory.ABC.Effective.Fold
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_DerivativeEstimate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt OAI.RingTheory MvPolynomial Filter Gauss

section

variable {σ K Γ : Type} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : ℕ} [NeZero s] (p : ℕ) [Fact p.Prime]
variable {t : Γ}

noncomputable def data [CharP K p] (M : ℕ)
    (v : LogValuation (WP σ s K) Γ) (hv : BaseGeneric v) (ht : 0 ≤ t)
    (hX : ∀ i, v (X i) ≤ ↑(wtNat p i • t)) :
    Valued.Data σ s M p K Γ where
  t := ↑t
  nonneg := by exact_mod_cast ht
  μ := μ p v (M • t)
  faithful _ := μ_faithful ..
  enlarge k := μ_enlarge p v _ (nsmul_nonneg ht _) k.val
  slot n x := by
    rw [← WithBot.coe_nsmul]
    apply μ_le_of_degree p v _ hv (nsmul_nonneg ht _) ht hX
    exact Deg.X (by rw [Nat.cast_pow]; exact le_rfl)
  tangent i k f := by
    rw [← WithBot.coe_nsmul, mul_comm M, mul_smul]
    exact μ_tangent p v _ hv i k f
  free := μ_free p v _ hv (nsmul_nonneg ht _)
  base hL hf hd := by
    have h := μ_base p v (M • t) hv (nsmul_nonneg ht _) (by exact_mod_cast hL) hf hd
    exact ⟨(h s).ge, (h 0).le⟩
  recover := μ_recover p v _ hv

end

end OAI.NumberTheory.ABC.Effective.Line
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_FrobeniusExtraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Greedy Frobenius extraction

`greedy` constructs a Frobenius power by cheap operations that also
avoid losing much in **one chosen log valuation** (kernel allowed).
This serves both as

* a way of dropping a level in the valued zero estimate;
* a way of restoring the degree without losing nonvanishing.

This replaces uses of Lemma `lem:frob-coeff`. We need only a suitable
extraction, not a reconstruction as a sum of terms.

Each step applies

`f ↦ D^[p-1](f X^a)`,   `0 ≤ a ≤ p-1`,

where `X` is a slot variable and `D` the corresponding invariant tangent.
It removes dependence in the sense of killing that tangent: `D^p`
is the tangent on the next level, which we have arranged to kill
the input; also it kills `X`. At the end, `ABC.Zero.root_of_D` yields
a Frobenius root.

To choose `a`, use
`(n+1)D^[n](g) = D^[n+1](g X) - D^[n+1](g) X`.
Take either `g X` or `g` as next input.

The sequence of operations is recorded as `Reach`; in particular it
will bound the cost in a **second** log valuation.
-/

section
namespace OAI.NumberTheory.ABC.Effective.Line.Root
open ABC.Zero ABC.Witt OAI.RingTheory MvPolynomial

variable {σ K Γ : Type} [Field K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {p s : ℕ} [Fact p.Prime]

local notation "S" => WP σ s K

variable (p) in
def Killed (k : ℕ) (f : S) : Prop :=
  ∀ i (j : Fin s), j.val = k → D p i j f = 0

end OAI.NumberTheory.ABC.Effective.Line.Root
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

@[reducible] noncomputable def ec59007_541_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_4 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec59007_541_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_15 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec59007_541_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec59007_541_1_29 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec59007_541_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_5

@[reducible] noncomputable def ec59007_541_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_11

@[reducible] noncomputable def ec59007_541_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_541_1_23

@[reducible] noncomputable def ec59007_541_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_541_1_18

@[reducible] noncomputable def ec59007_541_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_541_1_8

@[reducible] noncomputable def ec59007_541_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_541_1_0

@[reducible] noncomputable def ec59007_541_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_541_1_7

@[reducible] noncomputable def ec59007_541_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_541_1_20

@[reducible] noncomputable def ec59007_541_1_43 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_541_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_541_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec59007_541_1_12

@[reducible] noncomputable def ec59007_541_1_44 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_4 p)

@[reducible] noncomputable def ec59007_541_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec59007_541_1_22

@[reducible] noncomputable def ec59007_541_1_46 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_13 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec59007_541_1_47 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_13 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec59007_541_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec59007_541_1_2

@[reducible] noncomputable def ec59007_541_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_541_1_12

@[reducible] noncomputable def ec59007_541_1_55 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_13 (OAI.NumberTheory.ABC.Scale.mstar (OAI.NumberTheory.ABC.Effective.Params.σ p))

@[reducible] noncomputable def ec59007_541_1_64 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_13 (ec59007_541_1_15 p)

@[reducible] noncomputable def ec59007_541_1_65 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_46 p)

@[reducible] noncomputable def ec59007_541_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_541_1_37

@[reducible] noncomputable def ec59007_541_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_541_1_42

@[reducible] noncomputable def ec59007_541_1_71 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_47 p)

@[reducible] noncomputable def ec59007_541_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_541_1_39

@[reducible] noncomputable def ec59007_541_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_541_1_40

@[reducible] noncomputable def ec59007_541_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_541_1_35

@[reducible] noncomputable def ec59007_541_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_541_1_50

@[reducible] noncomputable def ec59007_541_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_31

@[reducible] noncomputable def ec59007_541_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_33

@[reducible] noncomputable def ec59007_541_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_541_1_38

@[reducible] noncomputable def ec59007_541_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_541_1_52

@[reducible] noncomputable def ec59007_541_1_92 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_55 p)

@[reducible] noncomputable def ec59007_541_1_93 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_64 p)

@[reducible] noncomputable def ec59007_541_1_104 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_541_1_71 p)

@[reducible] noncomputable def ec59007_541_1_106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_541_1_76 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76

@[reducible] noncomputable def ec59007_541_1_110 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_541_1_65 p)

@[reducible] noncomputable def ec59007_541_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_541_1_75

@[reducible] noncomputable def ec59007_541_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_79

@[reducible] noncomputable def ec59007_541_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_541_1_74

@[reducible] noncomputable def ec59007_541_1_125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec59007_541_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec59007_541_1_129 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_541_1_65 p)

@[reducible] noncomputable def ec59007_541_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_78

@[reducible] noncomputable def ec59007_541_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_131

@[reducible] noncomputable def ec59007_541_1_140 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec59007_541_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_117

@[reducible] noncomputable def ec59007_541_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec59007_541_1_148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec59007_541_1_152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960))

@[reducible] noncomputable def ec59007_541_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec59007_541_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec59007_541_1_163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec59007_541_1_164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

@[reducible] noncomputable def ec59007_541_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1812300694339616188729943654400))

@[reducible] noncomputable def ec59007_541_1_168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47148106964970537821208832288000))

@[reducible] noncomputable def ec59007_541_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_141

@[reducible] noncomputable def ec59007_541_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_139

@[reducible] noncomputable def ec59007_541_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_180

@[reducible] noncomputable def ec59007_541_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_193

@[reducible] noncomputable def ec59007_541_1_224 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_172 (ec59007_541_1_47 p)

@[reducible] noncomputable def ec59007_541_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_211

@[reducible] noncomputable def ec59007_541_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_201

@[reducible] noncomputable def ec59007_541_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_227

@[reducible] noncomputable def ec59007_541_1_237 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec59007_541_1_34

@[reducible] noncomputable def ec59007_541_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_226

@[reducible] noncomputable def ec59007_541_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_541_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125

@[reducible] noncomputable def ec59007_541_1_240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_541_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160

@[reducible] noncomputable def ec59007_541_1_241 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_172 (ec59007_541_1_4 p) ec59007_541_1_49

@[reducible] noncomputable def ec59007_541_1_242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_541_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140

@[reducible] noncomputable def ec59007_541_1_243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_541_1_12) :=
  ec59007_541_1_43 ec59007_541_1_28 ec59007_541_1_143

@[reducible] noncomputable def ec59007_541_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_238

@[reducible] noncomputable def ec59007_541_1_245 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_541_1_235

@[reducible] noncomputable def ec59007_541_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_233

@[reducible] noncomputable def ec59007_541_1_248 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_172 (ec59007_541_1_46 p) ec59007_541_1_30

@[reducible] noncomputable def ec59007_541_1_249 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_13 (ec59007_541_1_237 p)

@[reducible] noncomputable def ec59007_541_1_250 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_224 p ec59007_541_1_36

@[reducible] noncomputable def ec59007_541_1_251 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_241 p)

@[reducible] noncomputable def ec59007_541_1_252 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_224 p ec59007_541_1_34

@[reducible] noncomputable def ec59007_541_1_253 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec59007_541_1_248 p)

@[reducible] noncomputable def ec59007_541_1_257 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_541_1_12) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_43 (ec59007_541_1_65 p) ec59007_541_1_143

@[reducible] noncomputable def ec59007_541_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_244

@[reducible] noncomputable def ec59007_541_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_246

@[reducible] noncomputable def ec59007_541_1_262 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec59007_541_1_250 p)

@[reducible] noncomputable def ec59007_541_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_541_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_541_1_23 ec59007_541_1_83 ec59007_541_1_152

@[reducible] noncomputable def ec59007_541_1_268 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_252 p)

@[reducible] noncomputable def ec59007_541_1_269 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_248 p)

@[reducible] noncomputable def ec59007_541_1_270 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_250 p)

@[reducible] noncomputable def ec59007_541_1_271 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_249 p)

@[reducible] noncomputable def ec59007_541_1_273 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_253 p)

@[reducible] noncomputable def ec59007_541_1_275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_261

@[reducible] noncomputable def ec59007_541_1_276 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_262 p)

@[reducible] noncomputable def ec59007_541_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_258

@[reducible] noncomputable def ec59007_541_1_282 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec59007_541_1_269 p)

@[reducible] noncomputable def ec59007_541_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_278

@[reducible] noncomputable def ec59007_541_1_286 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_68 (ec59007_541_1_241 p)

@[reducible] noncomputable def ec59007_541_1_287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_275

@[reducible] noncomputable def ec59007_541_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_283

@[reducible] noncomputable def ec59007_541_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_287

@[reducible] noncomputable def ec59007_541_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_296

@[reducible] noncomputable def ec59007_541_1_308 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_541_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242

@[reducible] noncomputable def ec59007_541_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_541_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240

@[reducible] noncomputable def ec59007_541_1_314 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_68 ec59007_541_1_236 (ec59007_541_1_64 p)

@[reducible] noncomputable def ec59007_541_1_323 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_286 p ec59007_541_1_52

@[reducible] noncomputable def ec59007_541_1_327 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_286 p (ec59007_541_1_64 p)

@[reducible] noncomputable def ec59007_541_1_336 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_327 p)

@[reducible] noncomputable def ec59007_541_1_340 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec59007_541_1_327 p)

@[reducible] noncomputable def ec59007_541_1_353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_5 ec59007_541_1_245 ec59007_541_1_168

@[reducible] noncomputable def ec59007_541_1_354 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec59007_541_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec59007_541_1_22 ec59007_541_1_245 ec59007_541_1_148

@[reducible] noncomputable def ec59007_541_1_358 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_541_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163

@[reducible] noncomputable def ec59007_541_1_359 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) ec59007_541_1_11 ec59007_541_1_245 ec59007_541_1_166

@[reducible] noncomputable def ec59007_541_1_361 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_541_1_348

@[reducible] noncomputable def ec59007_541_1_364 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_68 (ec59007_541_1_314 p)

@[reducible] noncomputable def ec59007_541_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

@[reducible] noncomputable def ec59007_541_1_371 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_541_1_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec59007_541_1_8 (ec59007_541_1_269 p) ec59007_541_1_164

@[reducible] noncomputable def ec59007_541_1_391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354

@[reducible] noncomputable def ec59007_541_1_394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_541_1_74) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308

@[reducible] noncomputable def ec59007_541_1_395 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_541_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_541_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec59007_541_1_50 ec59007_541_1_361

@[reducible] noncomputable def ec59007_541_1_402 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_364 p ec59007_541_1_52

@[reducible] noncomputable def ec59007_541_1_409 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_541_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239

@[reducible] noncomputable def ec59007_541_1_410 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_541_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358

@[reducible] noncomputable def ec59007_541_1_420 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec59007_541_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec59007_541_1_2 ec59007_541_1_348 ec59007_541_1_153

@[reducible] noncomputable def ec59007_541_1_421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_541_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_541_1_35 ec59007_541_1_245 ec59007_541_1_267

@[reducible] noncomputable def ec59007_541_1_429 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_541_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec59007_541_1_38 (ec59007_541_1_65 p) (ec59007_541_1_371 p)

@[reducible] noncomputable def ec59007_541_1_437 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

@[reducible] noncomputable def ec59007_541_1_460 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

@[reducible] noncomputable def ec59007_541_1_461 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

@[reducible] noncomputable def ec59007_541_1_467 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420

@[reducible] noncomputable def ec59007_541_1_473 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_364 p (ec59007_541_1_241 p)

@[reducible] noncomputable def ec59007_541_1_475 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec59007_541_1_473 p)

@[reducible] noncomputable def ec59007_541_1_478 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_475 p)

@[reducible] noncomputable def ec59007_541_1_482 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p)

@[reducible] noncomputable def ec59007_541_1_487 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_541_1_50) :=
  ec59007_541_1_395 ec59007_541_1_243

@[reducible] noncomputable def ec59007_541_1_488 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_541_1_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_395 (ec59007_541_1_257 p)

@[reducible] noncomputable def ec59007_541_1_492 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_364 p (ec59007_541_1_323 p)

@[reducible] noncomputable def ec59007_541_1_498 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec59007_541_1_106 ec59007_541_1_487

@[reducible] noncomputable def ec59007_541_1_504 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_31 (ec59007_541_1_327 p) ec59007_541_1_353

@[reducible] noncomputable def ec59007_541_1_507 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_106 (ec59007_541_1_488 p)

@[reducible] noncomputable def ec59007_541_1_512 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_33) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) ec59007_541_1_33 (ec59007_541_1_336 p) ec59007_541_1_359

@[reducible] noncomputable def ec59007_541_1_515 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_541_1_75) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_541_1_75 (ec59007_541_1_269 p) ec59007_541_1_421

@[reducible] noncomputable def ec59007_541_1_516 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_68 ec59007_541_1_235 (ec59007_541_1_475 p)

@[reducible] noncomputable def ec59007_541_1_521 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_516 p)

@[reducible] noncomputable def ec59007_541_1_538 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)

@[reducible] noncomputable def ec59007_541_1_568 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_78 (ec59007_541_1_270 p) (ec59007_541_1_504 p)

@[reducible] noncomputable def ec59007_541_1_570 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) ec59007_541_1_79 (ec59007_541_1_269 p) (ec59007_541_1_512 p)

@[reducible] noncomputable def ec59007_541_1_579 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_131 (ec59007_541_1_71 p) (ec59007_541_1_568 p)

@[reducible] noncomputable def ec59007_541_1_580 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) ec59007_541_1_117 (ec59007_541_1_65 p) (ec59007_541_1_570 p)

@[reducible] noncomputable def ec59007_541_1_588 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_139 (ec59007_541_1_92 p) (ec59007_541_1_579 p)

@[reducible] noncomputable def ec59007_541_1_595 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_141) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) ec59007_541_1_141 (ec59007_541_1_270 p) (ec59007_541_1_580 p)

@[reducible] noncomputable def ec59007_541_1_604 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_180) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) ec59007_541_1_180 (ec59007_541_1_271 p) (ec59007_541_1_595 p)

@[reducible] noncomputable def ec59007_541_1_612 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_201) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) ec59007_541_1_201 (ec59007_541_1_71 p) (ec59007_541_1_604 p)

@[reducible] noncomputable def ec59007_541_1_617 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_193 (ec59007_541_1_521 p) (ec59007_541_1_588 p)

@[reducible] noncomputable def ec59007_541_1_619 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_227) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) ec59007_541_1_227 (ec59007_541_1_268 p) (ec59007_541_1_612 p)

@[reducible] noncomputable def ec59007_541_1_626 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_233) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) ec59007_541_1_233 (ec59007_541_1_273 p) (ec59007_541_1_619 p)

@[reducible] noncomputable def ec59007_541_1_627 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_211 (ec59007_541_1_478 p) (ec59007_541_1_617 p)

@[reducible] noncomputable def ec59007_541_1_628 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_246) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) ec59007_541_1_246 (ec59007_541_1_251 p) (ec59007_541_1_626 p)

@[reducible] noncomputable def ec59007_541_1_633 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_226) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_226 (ec59007_541_1_473 p) (ec59007_541_1_627 p)

@[reducible] noncomputable def ec59007_541_1_634 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_261) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) ec59007_541_1_261 (ec59007_541_1_248 p) (ec59007_541_1_628 p)

@[reducible] noncomputable def ec59007_541_1_636 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_275) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) ec59007_541_1_275 (ec59007_541_1_44 p) (ec59007_541_1_634 p)

@[reducible] noncomputable def ec59007_541_1_639 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_238) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_238 (ec59007_541_1_273 p) (ec59007_541_1_633 p)

@[reducible] noncomputable def ec59007_541_1_640 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) ec59007_541_1_287) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) ec59007_541_1_287 (ec59007_541_1_93 p) (ec59007_541_1_636 p)

@[reducible] noncomputable def ec59007_541_1_642 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_244) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_244 (ec59007_541_1_248 p) (ec59007_541_1_639 p)

@[reducible] noncomputable def ec59007_541_1_646 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)

@[reducible] noncomputable def ec59007_541_1_659 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_258) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_258 (ec59007_541_1_276 p) (ec59007_541_1_642 p)

@[reducible] noncomputable def ec59007_541_1_661 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_278) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_278 (ec59007_541_1_250 p) (ec59007_541_1_659 p)

@[reducible] noncomputable def ec59007_541_1_663 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_283) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_283 (ec59007_541_1_29 p) (ec59007_541_1_661 p)

@[reducible] noncomputable def ec59007_541_1_665 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) ec59007_541_1_296) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) ec59007_541_1_296 ec59007_541_1_25 (ec59007_541_1_663 p)

@[reducible] noncomputable def ec59007_541_1_669 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)

@[reducible] noncomputable def ec59007_799_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_1 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.mstar (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec59007_799_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_16 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec59007_799_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933444) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933188) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_33 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec59007_799_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_35 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec59007_799_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 64) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec59007_799_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_799_1_9

@[reducible] noncomputable def ec59007_799_1_44 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_16 p)

@[reducible] noncomputable def ec59007_799_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec59007_799_1_0

@[reducible] noncomputable def ec59007_799_1_47 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_799_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec59007_799_1_13

@[reducible] noncomputable def ec59007_799_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_13

@[reducible] noncomputable def ec59007_799_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_799_1_25

@[reducible] noncomputable def ec59007_799_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec59007_799_1_2

@[reducible] noncomputable def ec59007_799_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_799_1_22

@[reducible] noncomputable def ec59007_799_1_53 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_24 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec59007_799_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_23

@[reducible] noncomputable def ec59007_799_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_799_1_14

@[reducible] noncomputable def ec59007_799_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_799_1_17

@[reducible] noncomputable def ec59007_799_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) ec59007_799_1_20

@[reducible] noncomputable def ec59007_799_1_58 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_24 (OAI.NumberTheory.ABC.Effective.Params.T p)

@[reducible] noncomputable def ec59007_799_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec59007_799_1_8

@[reducible] noncomputable def ec59007_799_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec59007_799_1_28

@[reducible] noncomputable def ec59007_799_1_64 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_24 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec59007_799_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec59007_799_1_3

@[reducible] noncomputable def ec59007_799_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_799_1_10

@[reducible] noncomputable def ec59007_799_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933444) ec59007_799_1_26

@[reducible] noncomputable def ec59007_799_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933188) ec59007_799_1_29

@[reducible] noncomputable def ec59007_799_1_72 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_24 (ec59007_799_1_1 p)

@[reducible] noncomputable def ec59007_799_1_74 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_21 (ec59007_799_1_16 p)

@[reducible] noncomputable def ec59007_799_1_82 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_44 p)

@[reducible] noncomputable def ec59007_799_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_54

@[reducible] noncomputable def ec59007_799_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec59007_799_1_45

@[reducible] noncomputable def ec59007_799_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933444) ec59007_799_1_69

@[reducible] noncomputable def ec59007_799_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) ec59007_799_1_57

@[reducible] noncomputable def ec59007_799_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_799_1_67

@[reducible] noncomputable def ec59007_799_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_799_1_52

@[reducible] noncomputable def ec59007_799_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_48

@[reducible] noncomputable def ec59007_799_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_799_1_49

@[reducible] noncomputable def ec59007_799_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_799_1_43

@[reducible] noncomputable def ec59007_799_1_106 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_64 p)

@[reducible] noncomputable def ec59007_799_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_799_1_56

@[reducible] noncomputable def ec59007_799_1_108 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_799_1_44 p)

@[reducible] noncomputable def ec59007_799_1_109 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_53 p)

@[reducible] noncomputable def ec59007_799_1_110 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_58 p)

@[reducible] noncomputable def ec59007_799_1_112 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_799_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec59007_799_1_48

@[reducible] noncomputable def ec59007_799_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec59007_799_1_62

@[reducible] noncomputable def ec59007_799_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_799_1_55

@[reducible] noncomputable def ec59007_799_1_128 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_110 p)

@[reducible] noncomputable def ec59007_799_1_132 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_72 p)

@[reducible] noncomputable def ec59007_799_1_138 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec59007_799_1_72 p)

@[reducible] noncomputable def ec59007_799_1_142 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_74 p)

@[reducible] noncomputable def ec59007_799_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_799_1_89

@[reducible] noncomputable def ec59007_799_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec59007_799_1_92

@[reducible] noncomputable def ec59007_799_1_153 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_799_1_106 p)

@[reducible] noncomputable def ec59007_799_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_799_1_100 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100

@[reducible] noncomputable def ec59007_799_1_164 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_799_1_106 p)

@[reducible] noncomputable def ec59007_799_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_799_1_104

@[reducible] noncomputable def ec59007_799_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_799_1_103

@[reducible] noncomputable def ec59007_799_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_91

@[reducible] noncomputable def ec59007_799_1_194 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_799_1_142 p)

@[reducible] noncomputable def ec59007_799_1_200 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec59007_799_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115933444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933444) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115933444) (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115933444))

@[reducible] noncomputable def ec59007_799_1_205 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) (nat_lit 1) (ec59007_799_1_72 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260))

@[reducible] noncomputable def ec59007_799_1_208 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec59007_799_1_213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1604584448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1604584448) (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1604584448))

@[reducible] noncomputable def ec59007_799_1_216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec59007_799_1_218 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3802951800684688131321629309388718080))

@[reducible] noncomputable def ec59007_799_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115933188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933188) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115933188) (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115933188))

@[reducible] noncomputable def ec59007_799_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec59007_799_1_227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26532))

@[reducible] noncomputable def ec59007_799_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec59007_799_1_235 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec59007_799_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_190

@[reducible] noncomputable def ec59007_799_1_241 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec59007_799_1_242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec59007_799_1_247 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_94 (ec59007_799_1_58 p)

@[reducible] noncomputable def ec59007_799_1_248 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_799_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_112 (ec59007_799_1_44 p)

@[reducible] noncomputable def ec59007_799_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_240

@[reducible] noncomputable def ec59007_799_1_288 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_247 p (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec59007_799_1_289 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_246 (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec59007_799_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_274

@[reducible] noncomputable def ec59007_799_1_312 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_288 p)

@[reducible] noncomputable def ec59007_799_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_293

@[reducible] noncomputable def ec59007_799_1_324 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_169 ec59007_799_1_89 (ec59007_799_1_16 p)

@[reducible] noncomputable def ec59007_799_1_325 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_94 ec59007_799_1_89 (ec59007_799_1_74 p)

@[reducible] noncomputable def ec59007_799_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_315

@[reducible] noncomputable def ec59007_799_1_331 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_289 p ec59007_799_1_68

@[reducible] noncomputable def ec59007_799_1_335 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_289 p ec59007_799_1_42

@[reducible] noncomputable def ec59007_799_1_337 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_799_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec59007_799_1_22 ec59007_799_1_41 ec59007_799_1_230

@[reducible] noncomputable def ec59007_799_1_338 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_799_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_799_1_9 ec59007_799_1_40 ec59007_799_1_200

@[reducible] noncomputable def ec59007_799_1_343 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_21 (ec59007_799_1_324 p)

@[reducible] noncomputable def ec59007_799_1_344 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_335 p)

@[reducible] noncomputable def ec59007_799_1_346 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_94 ec59007_799_1_119 (ec59007_799_1_72 p)

@[reducible] noncomputable def ec59007_799_1_347 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec59007_799_1_65))))

@[reducible] noncomputable def ec59007_799_1_349 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_325 p)

@[reducible] noncomputable def ec59007_799_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_327

@[reducible] noncomputable def ec59007_799_1_351 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_331 p)

@[reducible] noncomputable def ec59007_799_1_352 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_246 (ec59007_799_1_53 p) ec59007_799_1_61

@[reducible] noncomputable def ec59007_799_1_355 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_246 (ec59007_799_1_64 p) ec59007_799_1_60

@[reducible] noncomputable def ec59007_799_1_357 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_349 p)

@[reducible] noncomputable def ec59007_799_1_358 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_343 p)

@[reducible] noncomputable def ec59007_799_1_360 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_47 (ec59007_799_1_106 p) ec59007_799_1_222

@[reducible] noncomputable def ec59007_799_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_350

@[reducible] noncomputable def ec59007_799_1_363 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_346 p)

@[reducible] noncomputable def ec59007_799_1_364 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_799_1_349 p)

@[reducible] noncomputable def ec59007_799_1_365 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec59007_799_1_352 p)

@[reducible] noncomputable def ec59007_799_1_366 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec59007_799_1_355 p)

@[reducible] noncomputable def ec59007_799_1_372 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_47 (ec59007_799_1_142 p) ec59007_799_1_222

@[reducible] noncomputable def ec59007_799_1_373 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_352 p)

@[reducible] noncomputable def ec59007_799_1_374 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_355 p)

@[reducible] noncomputable def ec59007_799_1_381 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_365 p)

@[reducible] noncomputable def ec59007_799_1_387 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_799_1_358 p)

@[reducible] noncomputable def ec59007_799_1_388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_362

@[reducible] noncomputable def ec59007_799_1_390 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_366 p)

@[reducible] noncomputable def ec59007_799_1_392 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec59007_799_1_374 p)

@[reducible] noncomputable def ec59007_799_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_388

@[reducible] noncomputable def ec59007_799_1_403 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_94 (ec59007_799_1_343 p)

@[reducible] noncomputable def ec59007_799_1_409 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_94 (ec59007_799_1_346 p)

@[reducible] noncomputable def ec59007_799_1_414 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) (ec59007_799_1_374 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

@[reducible] noncomputable def ec59007_799_1_421 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) (nat_lit 1) (ec59007_799_1_374 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960))

@[reducible] noncomputable def ec59007_799_1_423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_396

@[reducible] noncomputable def ec59007_799_1_426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_799_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_799_1_43 ec59007_799_1_38 ec59007_799_1_338

@[reducible] noncomputable def ec59007_799_1_427 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_423

@[reducible] noncomputable def ec59007_799_1_428 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_247 p (ec59007_799_1_335 p)

@[reducible] noncomputable def ec59007_799_1_430 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_799_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec59007_799_1_52 ec59007_799_1_34 ec59007_799_1_337

@[reducible] noncomputable def ec59007_799_1_438 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_427

@[reducible] noncomputable def ec59007_799_1_439 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_428 p)

@[reducible] noncomputable def ec59007_799_1_440 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_403 p (ec59007_799_1_72 p)

@[reducible] noncomputable def ec59007_799_1_441 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_409 p ec59007_799_1_89

@[reducible] noncomputable def ec59007_799_1_442 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_403 p ec59007_799_1_89

@[reducible] noncomputable def ec59007_799_1_444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_438

@[reducible] noncomputable def ec59007_799_1_446 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_248 p (ec59007_799_1_360 p)

@[reducible] noncomputable def ec59007_799_1_447 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_440 p)

@[reducible] noncomputable def ec59007_799_1_450 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_248 p (ec59007_799_1_372 p)

@[reducible] noncomputable def ec59007_799_1_451 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec59007_799_1_440 p)

@[reducible] noncomputable def ec59007_799_1_452 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_799_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec59007_799_1_14 ec59007_799_1_347 ec59007_799_1_208

@[reducible] noncomputable def ec59007_799_1_453 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec59007_799_1_2) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) ec59007_799_1_2 (ec59007_799_1_346 p) (ec59007_799_1_205 p)

@[reducible] noncomputable def ec59007_799_1_454 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_799_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec59007_799_1_17 ec59007_799_1_347 ec59007_799_1_235

@[reducible] noncomputable def ec59007_799_1_455 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_47 (ec59007_799_1_349 p) ec59007_799_1_222

@[reducible] noncomputable def ec59007_799_1_456 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec59007_799_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec59007_799_1_28 ec59007_799_1_347 ec59007_799_1_242

@[reducible] noncomputable def ec59007_799_1_457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_444

@[reducible] noncomputable def ec59007_799_1_458 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_799_1_447 p)

@[reducible] noncomputable def ec59007_799_1_460 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_799_1_449

@[reducible] noncomputable def ec59007_799_1_461 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_23) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_23 (ec59007_799_1_363 p) ec59007_799_1_218

@[reducible] noncomputable def ec59007_799_1_462 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec59007_799_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) ec59007_799_1_0 (ec59007_799_1_358 p) ec59007_799_1_227

@[reducible] noncomputable def ec59007_799_1_464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_457

@[reducible] noncomputable def ec59007_799_1_465 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_47 (ec59007_799_1_358 p) ec59007_799_1_222

@[reducible] noncomputable def ec59007_799_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430

@[reducible] noncomputable def ec59007_799_1_468 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_799_1_25) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_799_1_25 ec59007_799_1_89 (ec59007_799_1_421 p)

@[reducible] noncomputable def ec59007_799_1_472 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_799_1_10) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec59007_799_1_10 ec59007_799_1_89 (ec59007_799_1_414 p)

@[reducible] noncomputable def ec59007_799_1_475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_464

@[reducible] noncomputable def ec59007_799_1_479 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_475

@[reducible] noncomputable def ec59007_799_1_480 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec59007_799_1_51 (ec59007_799_1_453 p)

@[reducible] noncomputable def ec59007_799_1_482 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_161 (ec59007_799_1_446 p)

@[reducible] noncomputable def ec59007_799_1_489 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_799_1_63 ec59007_799_1_456

@[reducible] noncomputable def ec59007_799_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_799_1_104) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_799_1_104 ec59007_799_1_41 ec59007_799_1_426

@[reducible] noncomputable def ec59007_799_1_495 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_161 (ec59007_799_1_450 p)

@[reducible] noncomputable def ec59007_799_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_479

@[reducible] noncomputable def ec59007_799_1_508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_496

@[reducible] noncomputable def ec59007_799_1_509 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_799_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec59007_799_1_56 ec59007_799_1_34 ec59007_799_1_454

@[reducible] noncomputable def ec59007_799_1_510 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_169 (ec59007_799_1_346 p) (ec59007_799_1_324 p)

@[reducible] noncomputable def ec59007_799_1_511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_799_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec59007_799_1_55 ec59007_799_1_40 ec59007_799_1_452

@[reducible] noncomputable def ec59007_799_1_512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_508

@[reducible] noncomputable def ec59007_799_1_513 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_409 p (ec59007_799_1_343 p)

@[reducible] noncomputable def ec59007_799_1_516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_512

@[reducible] noncomputable def ec59007_799_1_518 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_513 p)

@[reducible] noncomputable def ec59007_799_1_521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec59007_799_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec59007_799_1_3 ec59007_799_1_449 ec59007_799_1_241

@[reducible] noncomputable def ec59007_799_1_522 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_112 (ec59007_799_1_142 p) (ec59007_799_1_455 p)

@[reducible] noncomputable def ec59007_799_1_523 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1604584448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) ec59007_799_1_20) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1604584448) ec59007_799_1_20 (ec59007_799_1_447 p) ec59007_799_1_213

@[reducible] noncomputable def ec59007_799_1_524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_516

@[reducible] noncomputable def ec59007_799_1_525 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_13) :=
  ec59007_799_1_47 ec59007_799_1_460 ec59007_799_1_222

@[reducible] noncomputable def ec59007_799_1_526 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_799_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec59007_799_1_67 (ec59007_799_1_106 p) (ec59007_799_1_472 p)

@[reducible] noncomputable def ec59007_799_1_530 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_799_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_799_1_49 ec59007_799_1_144 (ec59007_799_1_468 p)

@[reducible] noncomputable def ec59007_799_1_533 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492

@[reducible] noncomputable def ec59007_799_1_534 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_524

@[reducible] noncomputable def ec59007_799_1_543 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509

@[reducible] noncomputable def ec59007_799_1_547 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_534

@[reducible] noncomputable def ec59007_799_1_550 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511

@[reducible] noncomputable def ec59007_799_1_561 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_799_1_66 ec59007_799_1_521

@[reducible] noncomputable def ec59007_799_1_571 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec59007_799_1_89 (ec59007_799_1_510 p)

@[reducible] noncomputable def ec59007_799_1_573 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_161 (ec59007_799_1_522 p)

@[reducible] noncomputable def ec59007_799_1_581 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_409 p (ec59007_799_1_442 p)

@[reducible] noncomputable def ec59007_799_1_585 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p)

@[reducible] noncomputable def ec59007_799_1_588 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_571 p)

@[reducible] noncomputable def ec59007_799_1_594 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_48) :=
  ec59007_799_1_112 ec59007_799_1_38 ec59007_799_1_525

@[reducible] noncomputable def ec59007_799_1_595 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115933444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933444) ec59007_799_1_26) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115933444) ec59007_799_1_26 (ec59007_799_1_513 p) ec59007_799_1_204

@[reducible] noncomputable def ec59007_799_1_597 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115933188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933188) ec59007_799_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115933188) ec59007_799_1_29 (ec59007_799_1_513 p) ec59007_799_1_221

@[reducible] noncomputable def ec59007_799_1_599 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec59007_799_1_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec59007_799_1_8 (ec59007_799_1_513 p) ec59007_799_1_216

@[reducible] noncomputable def ec59007_799_1_600 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_112 (ec59007_799_1_349 p) (ec59007_799_1_465 p)

@[reducible] noncomputable def ec59007_799_1_605 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_799_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_112 ec59007_799_1_460 (ec59007_799_1_360 p)

@[reducible] noncomputable def ec59007_799_1_608 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_54 (ec59007_799_1_358 p) (ec59007_799_1_461 p)

@[reducible] noncomputable def ec59007_799_1_612 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115933188) ec59007_799_1_70 (ec59007_799_1_597 p)

@[reducible] noncomputable def ec59007_799_1_623 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec59007_799_1_161 ec59007_799_1_594

@[reducible] noncomputable def ec59007_799_1_633 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_161 (ec59007_799_1_600 p)

@[reducible] noncomputable def ec59007_799_1_644 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_161 (ec59007_799_1_605 p)

@[reducible] noncomputable def ec59007_799_1_651 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec59007_799_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) ec59007_799_1_45 (ec59007_799_1_447 p) (ec59007_799_1_462 p)

@[reducible] noncomputable def ec59007_799_1_656 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_799_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_799_1_103 ec59007_799_1_347 (ec59007_799_1_530 p)

@[reducible] noncomputable def ec59007_799_1_666 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1604584448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) ec59007_799_1_57) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1604584448) ec59007_799_1_57 (ec59007_799_1_440 p) (ec59007_799_1_523 p)

@[reducible] noncomputable def ec59007_799_1_672 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p)

@[reducible] noncomputable def ec59007_799_1_685 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_91 ec59007_799_1_347 (ec59007_799_1_608 p)

@[reducible] noncomputable def ec59007_799_1_688 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec59007_799_1_92) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) ec59007_799_1_92 (ec59007_799_1_132 p) (ec59007_799_1_651 p)

@[reducible] noncomputable def ec59007_799_1_689 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_94 (ec59007_799_1_571 p) (ec59007_799_1_428 p)

@[reducible] noncomputable def ec59007_799_1_690 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_689 p)

@[reducible] noncomputable def ec59007_799_1_696 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p)

@[reducible] noncomputable def ec59007_799_1_708 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115933444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933444) ec59007_799_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115933444) ec59007_799_1_69 (ec59007_799_1_440 p) (ec59007_799_1_595 p)

@[reducible] noncomputable def ec59007_799_1_717 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p)

@[reducible] noncomputable def ec59007_799_1_730 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p)

@[reducible] noncomputable def ec59007_799_1_744 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_190) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_190 (ec59007_799_1_349 p) (ec59007_799_1_685 p)

@[reducible] noncomputable def ec59007_799_1_746 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec59007_799_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec59007_799_1_62 (ec59007_799_1_571 p) (ec59007_799_1_599 p)

@[reducible] noncomputable def ec59007_799_1_751 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p)

@[reducible] noncomputable def ec59007_799_1_765 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_240) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_240 (ec59007_799_1_132 p) (ec59007_799_1_744 p)

@[reducible] noncomputable def ec59007_799_1_777 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_274) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_274 ec59007_799_1_36 (ec59007_799_1_765 p)

@[reducible] noncomputable def ec59007_799_1_797 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_293) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_293 (ec59007_799_1_142 p) (ec59007_799_1_777 p)

@[reducible] noncomputable def ec59007_799_1_811 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_315) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_315 ec59007_799_1_40 (ec59007_799_1_797 p)

@[reducible] noncomputable def ec59007_799_1_817 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_327) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_327 (ec59007_799_1_44 p) (ec59007_799_1_811 p)

@[reducible] noncomputable def ec59007_799_1_831 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_350) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_350 (ec59007_799_1_390 p) (ec59007_799_1_817 p)

@[reducible] noncomputable def ec59007_799_1_846 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_362) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_362 (ec59007_799_1_355 p) (ec59007_799_1_831 p)

@[reducible] noncomputable def ec59007_799_1_851 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_388) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_388 (ec59007_799_1_381 p) (ec59007_799_1_846 p)

@[reducible] noncomputable def ec59007_799_1_857 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_396) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_396 (ec59007_799_1_352 p) (ec59007_799_1_851 p)

@[reducible] noncomputable def ec59007_799_1_862 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_423) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_423 (ec59007_799_1_351 p) (ec59007_799_1_857 p)

@[reducible] noncomputable def ec59007_799_1_865 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_427) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_427 (ec59007_799_1_35 p) (ec59007_799_1_862 p)

@[reducible] noncomputable def ec59007_799_1_870 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_438) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_438 (ec59007_799_1_33 p) (ec59007_799_1_865 p)

@[reducible] noncomputable def ec59007_799_1_874 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_444) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_444 (ec59007_799_1_312 p) (ec59007_799_1_870 p)

@[reducible] noncomputable def ec59007_799_1_877 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_457) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_457 (ec59007_799_1_110 p) (ec59007_799_1_874 p)

@[reducible] noncomputable def ec59007_799_1_879 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_464) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_464 (ec59007_799_1_690 p) (ec59007_799_1_877 p)

@[reducible] noncomputable def ec59007_799_1_883 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_475) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_475 (ec59007_799_1_588 p) (ec59007_799_1_879 p)

@[reducible] noncomputable def ec59007_799_1_884 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_479 (ec59007_799_1_439 p) (ec59007_799_1_883 p)

@[reducible] noncomputable def ec59007_799_1_885 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_496 (ec59007_799_1_374 p) (ec59007_799_1_884 p)

@[reducible] noncomputable def ec59007_799_1_887 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_508) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_508 (ec59007_799_1_106 p) (ec59007_799_1_885 p)

@[reducible] noncomputable def ec59007_799_1_888 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_512) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_512 (ec59007_799_1_373 p) (ec59007_799_1_887 p)

@[reducible] noncomputable def ec59007_799_1_889 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_516) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_516 (ec59007_799_1_109 p) (ec59007_799_1_888 p)

@[reducible] noncomputable def ec59007_799_1_891 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_524) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_524 (ec59007_799_1_344 p) (ec59007_799_1_889 p)

@[reducible] noncomputable def ec59007_799_1_893 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_534) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_534 (ec59007_799_1_518 p) (ec59007_799_1_891 p)

@[reducible] noncomputable def ec59007_799_1_896 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)

@[reducible] noncomputable def ec59007_951_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_1 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec59007_951_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84577878272) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_12 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec59007_951_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2514030604) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41314176) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 490704) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413638011224076) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 706819010068484) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_32 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.mstar (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec59007_951_1_34 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413640525254668) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_38 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3896) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202204) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8352) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_50 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec59007_951_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4008) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037284) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037256) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202188) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38445252736) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 7) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_89 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec59007_951_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_91 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.log (ec59007_951_1_1 p)

@[reducible] noncomputable def ec59007_951_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 143) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1001) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_102 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)

@[reducible] noncomputable def ec59007_951_1_104 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_53 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec59007_951_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38445252736) ec59007_951_1_82

@[reducible] noncomputable def ec59007_951_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3896) ec59007_951_1_42

@[reducible] noncomputable def ec59007_951_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec59007_951_1_75

@[reducible] noncomputable def ec59007_951_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_951_1_66

@[reducible] noncomputable def ec59007_951_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec59007_951_1_26

@[reducible] noncomputable def ec59007_951_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_951_1_27

@[reducible] noncomputable def ec59007_951_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_15

@[reducible] noncomputable def ec59007_951_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) ec59007_951_1_9

@[reducible] noncomputable def ec59007_951_1_114 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_53 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec59007_951_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037284) ec59007_951_1_64

@[reducible] noncomputable def ec59007_951_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) ec59007_951_1_71

@[reducible] noncomputable def ec59007_951_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec59007_951_1_61

@[reducible] noncomputable def ec59007_951_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_951_1_29

@[reducible] noncomputable def ec59007_951_1_120 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) ec59007_951_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) ec59007_951_1_71) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 586884) ec59007_951_1_71

@[reducible] noncomputable def ec59007_951_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_47

@[reducible] noncomputable def ec59007_951_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_0

@[reducible] noncomputable def ec59007_951_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) ec59007_951_1_21

@[reducible] noncomputable def ec59007_951_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_18

@[reducible] noncomputable def ec59007_951_1_127 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) ec59007_951_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) ec59007_951_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1291068) ec59007_951_1_10

@[reducible] noncomputable def ec59007_951_1_128 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) ec59007_951_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) ec59007_951_1_80) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413640525254668) ec59007_951_1_80

@[reducible] noncomputable def ec59007_951_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) ec59007_951_1_80

@[reducible] noncomputable def ec59007_951_1_130 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) ec59007_951_1_21 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) ec59007_951_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196957708) ec59007_951_1_21

@[reducible] noncomputable def ec59007_951_1_131 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_951_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec59007_951_1_11

@[reducible] noncomputable def ec59007_951_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8352) ec59007_951_1_44

@[reducible] noncomputable def ec59007_951_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec59007_951_1_28

@[reducible] noncomputable def ec59007_951_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_951_1_11

@[reducible] noncomputable def ec59007_951_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413638011224076) ec59007_951_1_23

@[reducible] noncomputable def ec59007_951_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) ec59007_951_1_10

@[reducible] noncomputable def ec59007_951_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 490704) ec59007_951_1_20

@[reducible] noncomputable def ec59007_951_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_7

@[reducible] noncomputable def ec59007_951_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_951_1_83

@[reducible] noncomputable def ec59007_951_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) ec59007_951_1_57

@[reducible] noncomputable def ec59007_951_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec59007_951_1_30

@[reducible] noncomputable def ec59007_951_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202188) ec59007_951_1_74

@[reducible] noncomputable def ec59007_951_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4008) ec59007_951_1_55

@[reducible] noncomputable def ec59007_951_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41314176) ec59007_951_1_16

@[reducible] noncomputable def ec59007_951_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec59007_951_1_45

@[reducible] noncomputable def ec59007_951_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2514030604) ec59007_951_1_13

@[reducible] noncomputable def ec59007_951_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec59007_951_1_68

@[reducible] noncomputable def ec59007_951_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_951_1_54

@[reducible] noncomputable def ec59007_951_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_35

@[reducible] noncomputable def ec59007_951_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84577878272) ec59007_951_1_4

@[reducible] noncomputable def ec59007_951_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_19

@[reducible] noncomputable def ec59007_951_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_63

@[reducible] noncomputable def ec59007_951_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 706819010068484) ec59007_951_1_25

@[reducible] noncomputable def ec59007_951_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec59007_951_1_85

@[reducible] noncomputable def ec59007_951_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037256) ec59007_951_1_67

@[reducible] noncomputable def ec59007_951_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_951_1_37

@[reducible] noncomputable def ec59007_951_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202204) ec59007_951_1_43

@[reducible] noncomputable def ec59007_951_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec59007_951_1_22

@[reducible] noncomputable def ec59007_951_1_164 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec59007_951_1_19

@[reducible] noncomputable def ec59007_951_1_167 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_53 (ec59007_951_1_32 p)

@[reducible] noncomputable def ec59007_951_1_169 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_52 (ec59007_951_1_1 p)

@[reducible] noncomputable def ec59007_951_1_175 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_102 p)

@[reducible] noncomputable def ec59007_951_1_178 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_53 (ec59007_951_1_50 p)

@[reducible] noncomputable def ec59007_951_1_194 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_53 (ec59007_951_1_12 p)

@[reducible] noncomputable def ec59007_951_1_198 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_951_1_89 p)

@[reducible] noncomputable def ec59007_951_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413638011224076) ec59007_951_1_135

@[reducible] noncomputable def ec59007_951_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) ec59007_951_1_116

@[reducible] noncomputable def ec59007_951_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 706819010068484) ec59007_951_1_158

@[reducible] noncomputable def ec59007_951_1_216 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_951_1_134) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec59007_951_1_134

@[reducible] noncomputable def ec59007_951_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) ec59007_951_1_112

@[reducible] noncomputable def ec59007_951_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) ec59007_951_1_141

@[reducible] noncomputable def ec59007_951_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_122

@[reducible] noncomputable def ec59007_951_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 490704) ec59007_951_1_137

@[reducible] noncomputable def ec59007_951_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037256) ec59007_951_1_160

@[reducible] noncomputable def ec59007_951_1_225 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec59007_951_1_102 p)

@[reducible] noncomputable def ec59007_951_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_951_1_110

@[reducible] noncomputable def ec59007_951_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_951_1_140

@[reducible] noncomputable def ec59007_951_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) ec59007_951_1_136

@[reducible] noncomputable def ec59007_951_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38445252736) ec59007_951_1_105

@[reducible] noncomputable def ec59007_951_1_231 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_951_1_102 p)

@[reducible] noncomputable def ec59007_951_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec59007_951_1_107

@[reducible] noncomputable def ec59007_951_1_236 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) ec59007_951_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) ec59007_951_1_129) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413640525254668) ec59007_951_1_129

@[reducible] noncomputable def ec59007_951_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2514030604) ec59007_951_1_149

@[reducible] noncomputable def ec59007_951_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41314176) ec59007_951_1_147

@[reducible] noncomputable def ec59007_951_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_951_1_118

@[reducible] noncomputable def ec59007_951_1_240 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.log (ec59007_951_1_178 p)

@[reducible] noncomputable def ec59007_951_1_241 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_156 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_156) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec59007_951_1_156

@[reducible] noncomputable def ec59007_951_1_242 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_114 p)

@[reducible] noncomputable def ec59007_951_1_243 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_104 p)

@[reducible] noncomputable def ec59007_951_1_244 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) ec59007_951_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) ec59007_951_1_116) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 586884) ec59007_951_1_116

@[reducible] noncomputable def ec59007_951_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_951_1_108

@[reducible] noncomputable def ec59007_951_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_951_1_134

@[reducible] noncomputable def ec59007_951_1_247 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) ec59007_951_1_123 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) ec59007_951_1_123) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196957708) ec59007_951_1_123

@[reducible] noncomputable def ec59007_951_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037284) ec59007_951_1_115

@[reducible] noncomputable def ec59007_951_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202204) ec59007_951_1_162

@[reducible] noncomputable def ec59007_951_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_154

@[reducible] noncomputable def ec59007_951_1_255 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec59007_951_1_102 p)

@[reducible] noncomputable def ec59007_951_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_156

@[reducible] noncomputable def ec59007_951_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84577878272) ec59007_951_1_155

@[reducible] noncomputable def ec59007_951_1_260 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_951_1_161

@[reducible] noncomputable def ec59007_951_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) ec59007_951_1_123

@[reducible] noncomputable def ec59007_951_1_262 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) ec59007_951_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) ec59007_951_1_136) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1291068) ec59007_951_1_136

@[reducible] noncomputable def ec59007_951_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_111

@[reducible] noncomputable def ec59007_951_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_125

@[reducible] noncomputable def ec59007_951_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) ec59007_951_1_129

@[reducible] noncomputable def ec59007_951_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202188) ec59007_951_1_145

@[reducible] noncomputable def ec59007_951_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_157

@[reducible] noncomputable def ec59007_951_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_138

@[reducible] noncomputable def ec59007_951_1_275 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.log (ec59007_951_1_167 p)

@[reducible] noncomputable def ec59007_951_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_951_1_151

@[reducible] noncomputable def ec59007_951_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_121

@[reducible] noncomputable def ec59007_951_1_281 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_102 p)

@[reducible] noncomputable def ec59007_951_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec59007_951_1_109

@[reducible] noncomputable def ec59007_951_1_284 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_288 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_178 p)

@[reducible] noncomputable def ec59007_951_1_292 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_951_1_194 p)

@[reducible] noncomputable def ec59007_951_1_310 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_315 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_169 p)

@[reducible] noncomputable def ec59007_951_1_330 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)

@[reducible] noncomputable def ec59007_951_1_351 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)

@[reducible] noncomputable def ec59007_951_1_361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2514030604) ec59007_951_1_237

@[reducible] noncomputable def ec59007_951_1_362 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_256 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256

@[reducible] noncomputable def ec59007_951_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_254

@[reducible] noncomputable def ec59007_951_1_365 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) ec59007_951_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) ec59007_951_1_265) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413640525254668) ec59007_951_1_265

@[reducible] noncomputable def ec59007_951_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_951_1_245

@[reducible] noncomputable def ec59007_951_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_264

@[reducible] noncomputable def ec59007_951_1_377 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec59007_951_1_38 ec59007_951_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec59007_951_1_381 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_951_1_243 p)

@[reducible] noncomputable def ec59007_951_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_270

@[reducible] noncomputable def ec59007_951_1_387 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) ec59007_951_1_261 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) ec59007_951_1_261) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196957708) ec59007_951_1_261

@[reducible] noncomputable def ec59007_951_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) ec59007_951_1_213

@[reducible] noncomputable def ec59007_951_1_397 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) ec59007_951_1_90 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

@[reducible] noncomputable def ec59007_951_1_398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec59007_951_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec59007_951_1_400 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_351 p)

@[reducible] noncomputable def ec59007_951_1_401 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_263

@[reducible] noncomputable def ec59007_951_1_402 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) ec59007_951_1_265

@[reducible] noncomputable def ec59007_951_1_404 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_221

@[reducible] noncomputable def ec59007_951_1_414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_274

@[reducible] noncomputable def ec59007_951_1_421 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_951_1_227

@[reducible] noncomputable def ec59007_951_1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) ec59007_951_1_261

@[reducible] noncomputable def ec59007_951_1_424 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p)

@[reducible] noncomputable def ec59007_951_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41314176) ec59007_951_1_238

@[reducible] noncomputable def ec59007_951_1_430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) ec59007_951_1_229

@[reducible] noncomputable def ec59007_951_1_431 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec59007_951_1_242 p)

@[reducible] noncomputable def ec59007_951_1_434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_280

@[reducible] noncomputable def ec59007_951_1_436 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246

@[reducible] noncomputable def ec59007_951_1_445 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_951_1_242 p)

@[reducible] noncomputable def ec59007_951_1_449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202188) ec59007_951_1_266

@[reducible] noncomputable def ec59007_951_1_455 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_951_1_243 p)

@[reducible] noncomputable def ec59007_951_1_457 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) ec59007_951_1_213 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) ec59007_951_1_213) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 586884) ec59007_951_1_213

@[reducible] noncomputable def ec59007_951_1_461 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) ec59007_951_1_229 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) ec59007_951_1_229) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1291068) ec59007_951_1_229

@[reducible] noncomputable def ec59007_951_1_485 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_288 p)

@[reducible] noncomputable def ec59007_951_1_488 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2514030604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2514030604) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2514030604) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2514030604))

@[reducible] noncomputable def ec59007_951_1_490 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115327369472))

@[reducible] noncomputable def ec59007_951_1_491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_372

@[reducible] noncomputable def ec59007_951_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec59007_951_1_496 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413638011224076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413638011224076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413638011224076) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1413638011224076))

@[reducible] noncomputable def ec59007_951_1_497 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) (nat_lit 1)) :=
  ec59007_951_1_34 ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1413640525254668))

@[reducible] noncomputable def ec59007_951_1_503 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) ec59007_951_1_389 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 586884) ec59007_951_1_389

@[reducible] noncomputable def ec59007_951_1_507 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec59007_951_1_509 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11309124202037256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037256) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11309124202037256) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11309124202037256))

@[reducible] noncomputable def ec59007_951_1_511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196957708) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1196957708))

@[reducible] noncomputable def ec59007_951_1_513 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 490704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 490704) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 490704) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 490704))

@[reducible] noncomputable def ec59007_951_1_521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec59007_951_1_533 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960))

@[reducible] noncomputable def ec59007_951_1_534 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec59007_951_1_538 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec59007_951_1_539 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 586884) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 586884))

@[reducible] noncomputable def ec59007_951_1_543 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84577878272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84577878272) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84577878272) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84577878272))

@[reducible] noncomputable def ec59007_951_1_545 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec59007_951_1_546 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_386

@[reducible] noncomputable def ec59007_951_1_550 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10785202188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202188) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10785202188) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10785202188))

@[reducible] noncomputable def ec59007_951_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_434

@[reducible] noncomputable def ec59007_951_1_556 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 285221356037131944558258240305009789280))

@[reducible] noncomputable def ec59007_951_1_561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_401

@[reducible] noncomputable def ec59007_951_1_565 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10785202204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202204) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10785202204) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10785202204))

@[reducible] noncomputable def ec59007_951_1_574 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1291068) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1291068))

@[reducible] noncomputable def ec59007_951_1_579 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

@[reducible] noncomputable def ec59007_951_1_581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_363

@[reducible] noncomputable def ec59007_951_1_582 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7427640235712282848893255564))

@[reducible] noncomputable def ec59007_951_1_583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38445252736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38445252736) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38445252736) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38445252736))

@[reducible] noncomputable def ec59007_951_1_584 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec59007_951_1_591 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) ec59007_951_1_422 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196957708) ec59007_951_1_422

@[reducible] noncomputable def ec59007_951_1_594 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4008) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4008) (nat_lit 1) (ec59007_951_1_194 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4008))

@[reducible] noncomputable def ec59007_951_1_596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_414

@[reducible] noncomputable def ec59007_951_1_601 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_38 (ec59007_951_1_194 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec59007_951_1_602 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11309124202037284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037284) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11309124202037284) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11309124202037284))

@[reducible] noncomputable def ec59007_951_1_603 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 417604))

@[reducible] noncomputable def ec59007_951_1_610 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 706819010068484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 706819010068484) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 706819010068484) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 706819010068484))

@[reducible] noncomputable def ec59007_951_1_617 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) ec59007_951_1_430 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1291068) ec59007_951_1_430

@[reducible] noncomputable def ec59007_951_1_621 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec59007_951_1_623 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) ec59007_951_1_402 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413640525254668) ec59007_951_1_402

@[reducible] noncomputable def ec59007_951_1_630 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_404

@[reducible] noncomputable def ec59007_951_1_636 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) (ec59007_951_1_242 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec59007_951_1_651 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_211 (ec59007_951_1_194 p)

@[reducible] noncomputable def ec59007_951_1_652 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_38 (ec59007_951_1_351 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec59007_951_1_660 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) (nat_lit 1) (ec59007_951_1_351 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 284270647092476161123721171702997319680))

@[reducible] noncomputable def ec59007_951_1_671 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) (nat_lit 1) (ec59007_951_1_351 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41712312))

@[reducible] noncomputable def ec59007_951_1_672 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) (nat_lit 1) (ec59007_951_1_351 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 284270647092476177356855956533213921280))

@[reducible] noncomputable def ec59007_951_1_674 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_551

@[reducible] noncomputable def ec59007_951_1_677 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_211 (ec59007_951_1_167 p)

@[reducible] noncomputable def ec59007_951_1_683 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_546

@[reducible] noncomputable def ec59007_951_1_688 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_630

@[reducible] noncomputable def ec59007_951_1_692 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_581

@[reducible] noncomputable def ec59007_951_1_694 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_400 p ec59007_951_1_98

@[reducible] noncomputable def ec59007_951_1_711 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_491

@[reducible] noncomputable def ec59007_951_1_728 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_596

@[reducible] noncomputable def ec59007_951_1_735 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) (nat_lit 1) (ec59007_951_1_351 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 725355491768777505309097984))

@[reducible] noncomputable def ec59007_951_1_743 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_561

@[reducible] noncomputable def ec59007_951_1_761 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_688

@[reducible] noncomputable def ec59007_951_1_774 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_743

@[reducible] noncomputable def ec59007_951_1_775 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_692

@[reducible] noncomputable def ec59007_951_1_786 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_674

@[reducible] noncomputable def ec59007_951_1_797 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_728

@[reducible] noncomputable def ec59007_951_1_799 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_711

@[reducible] noncomputable def ec59007_951_1_801 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_634 (ec59007_951_1_1 p)

@[reducible] noncomputable def ec59007_951_1_808 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_683

@[reducible] noncomputable def ec59007_951_1_820 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_799

@[reducible] noncomputable def ec59007_951_1_822 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_786

@[reducible] noncomputable def ec59007_951_1_828 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_808

@[reducible] noncomputable def ec59007_951_1_831 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_774

@[reducible] noncomputable def ec59007_951_1_839 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_634 (ec59007_951_1_114 p)

@[reducible] noncomputable def ec59007_951_1_842 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_424 p (ec59007_951_1_351 p)

@[reducible] noncomputable def ec59007_951_1_848 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_797

@[reducible] noncomputable def ec59007_951_1_849 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_775

@[reducible] noncomputable def ec59007_951_1_850 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_761

@[reducible] noncomputable def ec59007_951_1_853 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec59007_951_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec59007_951_1_68 ec59007_951_1_92 ec59007_951_1_398

@[reducible] noncomputable def ec59007_951_1_854 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_677 p (ec59007_951_1_102 p)

@[reducible] noncomputable def ec59007_951_1_856 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_19) :=
  ec59007_951_1_164 ec59007_951_1_87 ec59007_951_1_377

@[reducible] noncomputable def ec59007_951_1_858 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec59007_951_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec59007_951_1_75 ec59007_951_1_94 ec59007_951_1_397

@[reducible] noncomputable def ec59007_951_1_859 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_450 ec59007_951_1_168 (ec59007_951_1_1 p)

@[reducible] noncomputable def ec59007_951_1_864 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec59007_951_1_139

@[reducible] noncomputable def ec59007_951_1_866 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_849

@[reducible] noncomputable def ec59007_951_1_867 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_848

@[reducible] noncomputable def ec59007_951_1_869 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_850

@[reducible] noncomputable def ec59007_951_1_870 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_820

@[reducible] noncomputable def ec59007_951_1_872 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_211 ec59007_951_1_168 (ec59007_951_1_169 p)

@[reducible] noncomputable def ec59007_951_1_874 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_634 (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103

@[reducible] noncomputable def ec59007_951_1_880 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_822

@[reducible] noncomputable def ec59007_951_1_882 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_677 p (ec59007_951_1_194 p)

@[reducible] noncomputable def ec59007_951_1_884 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_828

@[reducible] noncomputable def ec59007_951_1_886 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_831

@[reducible] noncomputable def ec59007_951_1_891 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_951_1_66) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_951_1_66 ec59007_951_1_90 ec59007_951_1_584

@[reducible] noncomputable def ec59007_951_1_892 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_854 p)

@[reducible] noncomputable def ec59007_951_1_894 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_951_1_11) :=
  ec59007_951_1_131 ec59007_951_1_90 ec59007_951_1_538

@[reducible] noncomputable def ec59007_951_1_895 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_801 p ec59007_951_1_152

@[reducible] noncomputable def ec59007_951_1_897 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_801 p ec59007_951_1_119

@[reducible] noncomputable def ec59007_951_1_898 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_951_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec59007_951_1_37 ec59007_951_1_94 ec59007_951_1_507

@[reducible] noncomputable def ec59007_951_1_902 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_52 (ec59007_951_1_859 p)

@[reducible] noncomputable def ec59007_951_1_903 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_951_1_882 p)

@[reducible] noncomputable def ec59007_951_1_904 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_882 p)

@[reducible] noncomputable def ec59007_951_1_905 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_872 p)

@[reducible] noncomputable def ec59007_951_1_906 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_874 p)

@[reducible] noncomputable def ec59007_951_1_907 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_867

@[reducible] noncomputable def ec59007_951_1_908 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_884

@[reducible] noncomputable def ec59007_951_1_910 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@ec59007_951_1_3 (@ec59007_951_1_93 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec59007_951_1_142))))

@[reducible] noncomputable def ec59007_951_1_911 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_869

@[reducible] noncomputable def ec59007_951_1_912 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_677 p (ec59007_951_1_288 p)

@[reducible] noncomputable def ec59007_951_1_913 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_880

@[reducible] noncomputable def ec59007_951_1_915 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_886

@[reducible] noncomputable def ec59007_951_1_917 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec59007_951_1_882 p)

@[reducible] noncomputable def ec59007_951_1_918 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_211 ec59007_951_1_317 (ec59007_951_1_194 p)

@[reducible] noncomputable def ec59007_951_1_919 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_866

@[reducible] noncomputable def ec59007_951_1_920 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_870

@[reducible] noncomputable def ec59007_951_1_921 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_839 p ec59007_951_1_153

@[reducible] noncomputable def ec59007_951_1_922 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_634 (ec59007_951_1_104 p) ec59007_951_1_103

@[reducible] noncomputable def ec59007_951_1_924 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_164 ec59007_951_1_98 (ec59007_951_1_652 p)

@[reducible] noncomputable def ec59007_951_1_925 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_905 p)

@[reducible] noncomputable def ec59007_951_1_926 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)

@[reducible] noncomputable def ec59007_951_1_927 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)

@[reducible] noncomputable def ec59007_951_1_929 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_839 p ec59007_951_1_139

@[reducible] noncomputable def ec59007_951_1_930 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_53 (ec59007_951_1_864 p)

@[reducible] noncomputable def ec59007_951_1_932 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_902 p)

@[reducible] noncomputable def ec59007_951_1_937 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_908

@[reducible] noncomputable def ec59007_951_1_938 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_919

@[reducible] noncomputable def ec59007_951_1_939 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_920

@[reducible] noncomputable def ec59007_951_1_941 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec59007_951_1_922 p)

@[reducible] noncomputable def ec59007_951_1_942 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_918 p)

@[reducible] noncomputable def ec59007_951_1_943 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10785202204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202204) ec59007_951_1_43) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10785202204) ec59007_951_1_43 (ec59007_951_1_242 p) ec59007_951_1_565

@[reducible] noncomputable def ec59007_951_1_944 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_912 p)

@[reducible] noncomputable def ec59007_951_1_945 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_913

@[reducible] noncomputable def ec59007_951_1_947 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_951_1_910

@[reducible] noncomputable def ec59007_951_1_948 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_915

@[reducible] noncomputable def ec59007_951_1_949 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_951_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_131 (ec59007_951_1_243 p) ec59007_951_1_538

@[reducible] noncomputable def ec59007_951_1_951 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_907

@[reducible] noncomputable def ec59007_951_1_953 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec59007_951_1_910

@[reducible] noncomputable def ec59007_951_1_954 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec59007_951_1_910

@[reducible] noncomputable def ec59007_951_1_957 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_911

@[reducible] noncomputable def ec59007_951_1_958 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec59007_951_1_921 p)

@[reducible] noncomputable def ec59007_951_1_963 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_7 (ec59007_951_1_351 p) ec59007_951_1_603

@[reducible] noncomputable def ec59007_951_1_964 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_921 p)

@[reducible] noncomputable def ec59007_951_1_965 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11309124202037256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037256) ec59007_951_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11309124202037256) ec59007_951_1_67 ec59007_951_1_302 ec59007_951_1_509

@[reducible] noncomputable def ec59007_951_1_966 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_63 ec59007_951_1_168 (ec59007_951_1_671 p)

@[reducible] noncomputable def ec59007_951_1_967 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_0 ec59007_951_1_168 (ec59007_951_1_660 p)

@[reducible] noncomputable def ec59007_951_1_968 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_18) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_18 ec59007_951_1_168 (ec59007_951_1_672 p)

@[reducible] noncomputable def ec59007_951_1_969 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_930 p)

@[reducible] noncomputable def ec59007_951_1_970 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec59007_951_1_927 p)

@[reducible] noncomputable def ec59007_951_1_971 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_922 p)

@[reducible] noncomputable def ec59007_951_1_972 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_15) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_15 ec59007_951_1_168 (ec59007_951_1_735 p)

@[reducible] noncomputable def ec59007_951_1_973 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_35 (ec59007_951_1_351 p) ec59007_951_1_582

@[reducible] noncomputable def ec59007_951_1_974 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_951_1_83) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_951_1_83 ec59007_951_1_310 ec59007_951_1_533

@[reducible] noncomputable def ec59007_951_1_975 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_929 p)

@[reducible] noncomputable def ec59007_951_1_976 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10785202188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202188) ec59007_951_1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10785202188) ec59007_951_1_74 (ec59007_951_1_351 p) ec59007_951_1_550

@[reducible] noncomputable def ec59007_951_1_977 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec59007_951_1_926 p)

@[reducible] noncomputable def ec59007_951_1_978 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) ec59007_951_1_10) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_127 (ec59007_951_1_351 p) ec59007_951_1_574

@[reducible] noncomputable def ec59007_951_1_980 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_948

@[reducible] noncomputable def ec59007_951_1_981 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_957

@[reducible] noncomputable def ec59007_951_1_984 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_941 p)

@[reducible] noncomputable def ec59007_951_1_985 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_939

@[reducible] noncomputable def ec59007_951_1_986 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_937

@[reducible] noncomputable def ec59007_951_1_987 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_938

@[reducible] noncomputable def ec59007_951_1_991 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_958 p)

@[reducible] noncomputable def ec59007_951_1_1004 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_945

@[reducible] noncomputable def ec59007_951_1_1009 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853

@[reducible] noncomputable def ec59007_951_1_1010 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_951

@[reducible] noncomputable def ec59007_951_1_1011 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8352) (nat_lit 1) ec59007_951_1_910 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8352))

@[reducible] noncomputable def ec59007_951_1_1012 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3896) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3896) (nat_lit 1) ec59007_951_1_910 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3896))

@[reducible] noncomputable def ec59007_951_1_1013 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec59007_951_1_971 p)

@[reducible] noncomputable def ec59007_951_1_1014 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec59007_951_1_910 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec59007_951_1_1016 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_964 p)

@[reducible] noncomputable def ec59007_951_1_1017 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_971 p)

@[reducible] noncomputable def ec59007_951_1_1018 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1004

@[reducible] noncomputable def ec59007_951_1_1019 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_980

@[reducible] noncomputable def ec59007_951_1_1022 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) (nat_lit 1) (ec59007_951_1_926 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4897824))

@[reducible] noncomputable def ec59007_951_1_1023 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_38 (ec59007_951_1_926 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec59007_951_1_1026 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_987

@[reducible] noncomputable def ec59007_951_1_1029 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41314176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41314176) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41314176) (nat_lit 1) (ec59007_951_1_926 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41314176))

@[reducible] noncomputable def ec59007_951_1_1030 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_1010

@[reducible] noncomputable def ec59007_951_1_1033 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_986

@[reducible] noncomputable def ec59007_951_1_1034 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_985

@[reducible] noncomputable def ec59007_951_1_1035 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) (nat_lit 1) (ec59007_951_1_926 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804))

@[reducible] noncomputable def ec59007_951_1_1036 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_981

@[reducible] noncomputable def ec59007_951_1_1057 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1026

@[reducible] noncomputable def ec59007_951_1_1060 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1019

@[reducible] noncomputable def ec59007_951_1_1061 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1036

@[reducible] noncomputable def ec59007_951_1_1063 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1033

@[reducible] noncomputable def ec59007_951_1_1065 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec59007_951_1_107) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec59007_951_1_107 ec59007_951_1_97 ec59007_951_1_858

@[reducible] noncomputable def ec59007_951_1_1067 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_1030

@[reducible] noncomputable def ec59007_951_1_1069 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_156) :=
  ec59007_951_1_241 ec59007_951_1_95 ec59007_951_1_856

@[reducible] noncomputable def ec59007_951_1_1070 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1018

@[reducible] noncomputable def ec59007_951_1_1073 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1034

@[reducible] noncomputable def ec59007_951_1_1087 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1073

@[reducible] noncomputable def ec59007_951_1_1088 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1057

@[reducible] noncomputable def ec59007_951_1_1089 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_921 p) ec59007_951_1_284

@[reducible] noncomputable def ec59007_951_1_1090 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_951_1_161) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec59007_951_1_161 ec59007_951_1_92 ec59007_951_1_898

@[reducible] noncomputable def ec59007_951_1_1091 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_1067

@[reducible] noncomputable def ec59007_951_1_1096 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_400 p (ec59007_951_1_926 p)

@[reducible] noncomputable def ec59007_951_1_1098 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_922 p) ec59007_951_1_284

@[reducible] noncomputable def ec59007_951_1_1102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1060

@[reducible] noncomputable def ec59007_951_1_1103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_951_1_108) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_951_1_108 ec59007_951_1_94 ec59007_951_1_891

@[reducible] noncomputable def ec59007_951_1_1105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1061

@[reducible] noncomputable def ec59007_951_1_1106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1070

@[reducible] noncomputable def ec59007_951_1_1107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1063

@[reducible] noncomputable def ec59007_951_1_1112 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_211 ec59007_951_1_887 (ec59007_951_1_194 p)

@[reducible] noncomputable def ec59007_951_1_1115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_1091

@[reducible] noncomputable def ec59007_951_1_1116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1087

@[reducible] noncomputable def ec59007_951_1_1121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1106

@[reducible] noncomputable def ec59007_951_1_1125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1105

@[reducible] noncomputable def ec59007_951_1_1128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1107

@[reducible] noncomputable def ec59007_951_1_1129 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_651 p (ec59007_951_1_895 p)

@[reducible] noncomputable def ec59007_951_1_1130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1102

@[reducible] noncomputable def ec59007_951_1_1131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1088

@[reducible] noncomputable def ec59007_951_1_1133 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1112 p)

@[reducible] noncomputable def ec59007_951_1_1134 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_677 p (ec59007_951_1_918 p)

@[reducible] noncomputable def ec59007_951_1_1136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3896) ec59007_951_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3896) ec59007_951_1_42 ec59007_951_1_87 ec59007_951_1_1012

@[reducible] noncomputable def ec59007_951_1_1137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1128

@[reducible] noncomputable def ec59007_951_1_1138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1125

@[reducible] noncomputable def ec59007_951_1_1139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_1115

@[reducible] noncomputable def ec59007_951_1_1140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1130

@[reducible] noncomputable def ec59007_951_1_1141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8352) ec59007_951_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8352) ec59007_951_1_44 ec59007_951_1_95 ec59007_951_1_1011

@[reducible] noncomputable def ec59007_951_1_1142 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 706819010068484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 706819010068484) ec59007_951_1_25) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 706819010068484) ec59007_951_1_25 (ec59007_951_1_882 p) ec59007_951_1_610

@[reducible] noncomputable def ec59007_951_1_1144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1131

@[reducible] noncomputable def ec59007_951_1_1145 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1129 p)

@[reducible] noncomputable def ec59007_951_1_1148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1116

@[reducible] noncomputable def ec59007_951_1_1150 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_951_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_216 (ec59007_951_1_102 p) (ec59007_951_1_949 p)

@[reducible] noncomputable def ec59007_951_1_1151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec59007_951_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec59007_951_1_45 ec59007_951_1_92 ec59007_951_1_1014

@[reducible] noncomputable def ec59007_951_1_1155 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_157) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_157 ec59007_951_1_98 (ec59007_951_1_966 p)

@[reducible] noncomputable def ec59007_951_1_1156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1121

@[reducible] noncomputable def ec59007_951_1_1159 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1134 p)

@[reducible] noncomputable def ec59007_951_1_1162 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_164 (ec59007_951_1_918 p) (ec59007_951_1_601 p)

@[reducible] noncomputable def ec59007_951_1_1163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_47 ec59007_951_1_910 ec59007_951_1_556

@[reducible] noncomputable def ec59007_951_1_1164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1138

@[reducible] noncomputable def ec59007_951_1_1165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1148

@[reducible] noncomputable def ec59007_951_1_1167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_951_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec59007_951_1_29 ec59007_951_1_910 ec59007_951_1_492

@[reducible] noncomputable def ec59007_951_1_1168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1144

@[reducible] noncomputable def ec59007_951_1_1169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1156

@[reducible] noncomputable def ec59007_951_1_1170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_951_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec59007_951_1_54 ec59007_951_1_910 ec59007_951_1_621

@[reducible] noncomputable def ec59007_951_1_1171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1137

@[reducible] noncomputable def ec59007_951_1_1172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1140

@[reducible] noncomputable def ec59007_951_1_1173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec59007_951_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec59007_951_1_61 ec59007_951_1_910 ec59007_951_1_521

@[reducible] noncomputable def ec59007_951_1_1174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec59007_951_1_85) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec59007_951_1_85 ec59007_951_1_910 ec59007_951_1_545

@[reducible] noncomputable def ec59007_951_1_1175 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec59007_951_1_1145 p)

@[reducible] noncomputable def ec59007_951_1_1176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_1139

@[reducible] noncomputable def ec59007_951_1_1178 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec59007_951_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec59007_951_1_28 (ec59007_951_1_102 p) (ec59007_951_1_1035 p)

@[reducible] noncomputable def ec59007_951_1_1179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065

@[reducible] noncomputable def ec59007_951_1_1181 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_951_1_1158

@[reducible] noncomputable def ec59007_951_1_1182 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) ec59007_951_1_9) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) ec59007_951_1_9 ec59007_951_1_168 (ec59007_951_1_1022 p)

@[reducible] noncomputable def ec59007_951_1_1185 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 490704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 490704) ec59007_951_1_20) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 490704) ec59007_951_1_20 (ec59007_951_1_927 p) ec59007_951_1_513

@[reducible] noncomputable def ec59007_951_1_1187 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) ec59007_951_1_71) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_120 (ec59007_951_1_926 p) ec59007_951_1_539

@[reducible] noncomputable def ec59007_951_1_1188 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41314176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41314176) ec59007_951_1_16) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41314176) ec59007_951_1_16 ec59007_951_1_168 (ec59007_951_1_1029 p)

@[reducible] noncomputable def ec59007_951_1_1193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec59007_951_1_362 ec59007_951_1_1069

@[reducible] noncomputable def ec59007_951_1_1199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1171

@[reducible] noncomputable def ec59007_951_1_1200 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_111 ec59007_951_1_302 (ec59007_951_1_972 p)

@[reducible] noncomputable def ec59007_951_1_1203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1165

@[reducible] noncomputable def ec59007_951_1_1204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1169

@[reducible] noncomputable def ec59007_951_1_1211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1164

@[reducible] noncomputable def ec59007_951_1_1212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1168

@[reducible] noncomputable def ec59007_951_1_1213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1172

@[reducible] noncomputable def ec59007_951_1_1216 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_951_1_27) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec59007_951_1_27 (ec59007_951_1_971 p) ec59007_951_1_579

@[reducible] noncomputable def ec59007_951_1_1223 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) ec59007_951_1_57) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) ec59007_951_1_57 (ec59007_951_1_971 p) ec59007_951_1_490

@[reducible] noncomputable def ec59007_951_1_1224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090

@[reducible] noncomputable def ec59007_951_1_1229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1204

@[reducible] noncomputable def ec59007_951_1_1230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1212

@[reducible] noncomputable def ec59007_951_1_1233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1199

@[reducible] noncomputable def ec59007_951_1_1234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1213

@[reducible] noncomputable def ec59007_951_1_1236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1203

@[reducible] noncomputable def ec59007_951_1_1239 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec59007_951_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec59007_951_1_30 (ec59007_951_1_975 p) (ec59007_951_1_636 p)

@[reducible] noncomputable def ec59007_951_1_1240 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_156 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_241 (ec59007_951_1_1133 p)

@[reducible] noncomputable def ec59007_951_1_1241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1211

@[reducible] noncomputable def ec59007_951_1_1242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8352) ec59007_951_1_132 ec59007_951_1_1141

@[reducible] noncomputable def ec59007_951_1_1249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3896) ec59007_951_1_106 ec59007_951_1_1136

@[reducible] noncomputable def ec59007_951_1_1252 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1129 p) (ec59007_951_1_288 p)

@[reducible] noncomputable def ec59007_951_1_1253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151

@[reducible] noncomputable def ec59007_951_1_1260 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1236

@[reducible] noncomputable def ec59007_951_1_1262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1229

@[reducible] noncomputable def ec59007_951_1_1263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1234

@[reducible] noncomputable def ec59007_951_1_1265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1233

@[reducible] noncomputable def ec59007_951_1_1266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1230

@[reducible] noncomputable def ec59007_951_1_1267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1241

@[reducible] noncomputable def ec59007_951_1_1269 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec59007_951_1_133 (ec59007_951_1_1178 p)

@[reducible] noncomputable def ec59007_951_1_1270 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p)

@[reducible] noncomputable def ec59007_951_1_1272 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_436 (ec59007_951_1_1150 p)

@[reducible] noncomputable def ec59007_951_1_1273 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_424 p (ec59007_951_1_1145 p)

@[reducible] noncomputable def ec59007_951_1_1274 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174

@[reducible] noncomputable def ec59007_951_1_1283 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_951_1_245) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_951_1_245 ec59007_951_1_97 ec59007_951_1_1103

@[reducible] noncomputable def ec59007_951_1_1289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173

@[reducible] noncomputable def ec59007_951_1_1293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1266

@[reducible] noncomputable def ec59007_951_1_1294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1262

@[reducible] noncomputable def ec59007_951_1_1295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1260

@[reducible] noncomputable def ec59007_951_1_1300 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_904 p) ec59007_951_1_953

@[reducible] noncomputable def ec59007_951_1_1301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_951_1_134) :=
  ec59007_951_1_216 ec59007_951_1_1181

@[reducible] noncomputable def ec59007_951_1_1302 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_927 p) (ec59007_951_1_926 p)

@[reducible] noncomputable def ec59007_951_1_1303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1267

@[reducible] noncomputable def ec59007_951_1_1309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1265

@[reducible] noncomputable def ec59007_951_1_1312 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1263

@[reducible] noncomputable def ec59007_951_1_1314 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_677 p (ec59007_951_1_1129 p)

@[reducible] noncomputable def ec59007_951_1_1316 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_269 (ec59007_951_1_1129 p) (ec59007_951_1_240 p)

@[reducible] noncomputable def ec59007_951_1_1317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1293

@[reducible] noncomputable def ec59007_951_1_1321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1294

@[reducible] noncomputable def ec59007_951_1_1323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1312

@[reducible] noncomputable def ec59007_951_1_1326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1295

@[reducible] noncomputable def ec59007_951_1_1328 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1303

@[reducible] noncomputable def ec59007_951_1_1329 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1314 p)

@[reducible] noncomputable def ec59007_951_1_1333 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_211 (ec59007_951_1_897 p) (ec59007_951_1_895 p)

@[reducible] noncomputable def ec59007_951_1_1334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1309

@[reducible] noncomputable def ec59007_951_1_1336 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1314 p)

@[reducible] noncomputable def ec59007_951_1_1337 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4008) ec59007_951_1_55) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4008) ec59007_951_1_55 (ec59007_951_1_1112 p) (ec59007_951_1_594 p)

@[reducible] noncomputable def ec59007_951_1_1338 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_951_1_118) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec59007_951_1_118 ec59007_951_1_97 ec59007_951_1_1167

@[reducible] noncomputable def ec59007_951_1_1342 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)

@[reducible] noncomputable def ec59007_951_1_1346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_951_1_151) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec59007_951_1_151 ec59007_951_1_92 ec59007_951_1_1170

@[reducible] noncomputable def ec59007_951_1_1352 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p)

@[reducible] noncomputable def ec59007_951_1_1354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1323

@[reducible] noncomputable def ec59007_951_1_1356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1326

@[reducible] noncomputable def ec59007_951_1_1360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1328

@[reducible] noncomputable def ec59007_951_1_1365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1321

@[reducible] noncomputable def ec59007_951_1_1366 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec59007_951_1_1336 p)

@[reducible] noncomputable def ec59007_951_1_1369 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) ec59007_951_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) ec59007_951_1_112 (ec59007_951_1_102 p) (ec59007_951_1_1182 p)

@[reducible] noncomputable def ec59007_951_1_1370 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 490704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 490704) ec59007_951_1_137) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 490704) ec59007_951_1_137 (ec59007_951_1_102 p) (ec59007_951_1_1185 p)

@[reducible] noncomputable def ec59007_951_1_1371 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413638011224076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413638011224076) ec59007_951_1_23) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413638011224076) ec59007_951_1_23 (ec59007_951_1_1134 p) ec59007_951_1_496

@[reducible] noncomputable def ec59007_951_1_1374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1356

@[reducible] noncomputable def ec59007_951_1_1375 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec59007_951_1_1352 p)

@[reducible] noncomputable def ec59007_951_1_1377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1365

@[reducible] noncomputable def ec59007_951_1_1383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1354

@[reducible] noncomputable def ec59007_951_1_1391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1360

@[reducible] noncomputable def ec59007_951_1_1392 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_125 ec59007_951_1_910 (ec59007_951_1_968 p)

@[reducible] noncomputable def ec59007_951_1_1393 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_38 (ec59007_951_1_1316 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec59007_951_1_1395 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_951_1_140) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_951_1_140 ec59007_951_1_910 ec59007_951_1_974

@[reducible] noncomputable def ec59007_951_1_1396 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_154 ec59007_951_1_910 (ec59007_951_1_973 p)

@[reducible] noncomputable def ec59007_951_1_1397 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10785202188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202188) ec59007_951_1_145) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10785202188) ec59007_951_1_145 (ec59007_951_1_904 p) (ec59007_951_1_976 p)

@[reducible] noncomputable def ec59007_951_1_1399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec59007_951_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec59007_951_1_22 ec59007_951_1_1158 ec59007_951_1_534

@[reducible] noncomputable def ec59007_951_1_1400 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_138 ec59007_951_1_910 (ec59007_951_1_963 p)

@[reducible] noncomputable def ec59007_951_1_1403 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_122) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_122 ec59007_951_1_910 (ec59007_951_1_967 p)

@[reducible] noncomputable def ec59007_951_1_1404 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1374

@[reducible] noncomputable def ec59007_951_1_1406 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) ec59007_951_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_244 (ec59007_951_1_351 p) (ec59007_951_1_1187 p)

@[reducible] noncomputable def ec59007_951_1_1408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1383

@[reducible] noncomputable def ec59007_951_1_1409 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1316 p) (ec59007_951_1_102 p)

@[reducible] noncomputable def ec59007_951_1_1421 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1391

@[reducible] noncomputable def ec59007_951_1_1422 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_951_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec59007_951_1_110 (ec59007_951_1_243 p) (ec59007_951_1_1216 p)

@[reducible] noncomputable def ec59007_951_1_1429 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10785202204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202204) ec59007_951_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10785202204) ec59007_951_1_162 (ec59007_951_1_975 p) (ec59007_951_1_943 p)

@[reducible] noncomputable def ec59007_951_1_1442 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283

@[reducible] noncomputable def ec59007_951_1_1444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1404

@[reducible] noncomputable def ec59007_951_1_1447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1421

@[reducible] noncomputable def ec59007_951_1_1457 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4008) ec59007_951_1_146 (ec59007_951_1_1337 p)

@[reducible] noncomputable def ec59007_951_1_1469 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338

@[reducible] noncomputable def ec59007_951_1_1476 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1444

@[reducible] noncomputable def ec59007_951_1_1487 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1133 p) (ec59007_951_1_926 p)

@[reducible] noncomputable def ec59007_951_1_1488 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346

@[reducible] noncomputable def ec59007_951_1_1501 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_269 (ec59007_951_1_1316 p) (ec59007_951_1_91 p)

@[reducible] noncomputable def ec59007_951_1_1503 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_400 p (ec59007_951_1_1352 p)

@[reducible] noncomputable def ec59007_951_1_1516 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p)

@[reducible] noncomputable def ec59007_951_1_1523 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399

@[reducible] noncomputable def ec59007_951_1_1526 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p)

@[reducible] noncomputable def ec59007_951_1_1528 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_211 (ec59007_951_1_1112 p) (ec59007_951_1_895 p)

@[reducible] noncomputable def ec59007_951_1_1547 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_677 p (ec59007_951_1_1316 p)

@[reducible] noncomputable def ec59007_951_1_1551 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_651 p (ec59007_951_1_1333 p)

@[reducible] noncomputable def ec59007_951_1_1570 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1528 p)

@[reducible] noncomputable def ec59007_951_1_1578 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p)

@[reducible] noncomputable def ec59007_951_1_1585 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_38 (ec59007_951_1_1501 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec59007_951_1_1587 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1240 p (ec59007_951_1_924 p)

@[reducible] noncomputable def ec59007_951_1_1601 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p)

@[reducible] noncomputable def ec59007_951_1_1604 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)

@[reducible] noncomputable def ec59007_951_1_1610 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 706819010068484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 706819010068484) ec59007_951_1_158) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 706819010068484) ec59007_951_1_158 (ec59007_951_1_904 p) (ec59007_951_1_1142 p)

@[reducible] noncomputable def ec59007_951_1_1616 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38445252736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38445252736) ec59007_951_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38445252736) ec59007_951_1_82 (ec59007_951_1_1336 p) ec59007_951_1_583

@[reducible] noncomputable def ec59007_951_1_1619 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec59007_951_1_1578 p)

@[reducible] noncomputable def ec59007_951_1_1620 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) ec59007_951_1_71) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_120 (ec59007_951_1_1336 p) ec59007_951_1_539

@[reducible] noncomputable def ec59007_951_1_1624 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_951_1_134) :=
  ec59007_951_1_1301 ec59007_951_1_894

@[reducible] noncomputable def ec59007_951_1_1630 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_270) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_270 ec59007_951_1_910 (ec59007_951_1_1155 p)

@[reducible] noncomputable def ec59007_951_1_1634 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_164 (ec59007_951_1_288 p) (ec59007_951_1_1393 p)

@[reducible] noncomputable def ec59007_951_1_1641 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_121 (ec59007_951_1_905 p) ec59007_951_1_1163

@[reducible] noncomputable def ec59007_951_1_1668 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1329 p (ec59007_951_1_912 p)

@[reducible] noncomputable def ec59007_951_1_1669 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_951_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1301 (ec59007_951_1_949 p)

@[reducible] noncomputable def ec59007_951_1_1670 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) ec59007_951_1_141) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) ec59007_951_1_141 (ec59007_951_1_922 p) (ec59007_951_1_1223 p)

@[reducible] noncomputable def ec59007_951_1_1675 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10785202188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202188) ec59007_951_1_266) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10785202188) ec59007_951_1_266 (ec59007_951_1_330 p) (ec59007_951_1_1397 p)

@[reducible] noncomputable def ec59007_951_1_1694 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_677 p (ec59007_951_1_1501 p)

@[reducible] noncomputable def ec59007_951_1_1697 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_424 p (ec59007_951_1_1578 p)

@[reducible] noncomputable def ec59007_951_1_1707 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_362 (ec59007_951_1_1587 p)

@[reducible] noncomputable def ec59007_951_1_1713 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p)

@[reducible] noncomputable def ec59007_951_1_1726 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_677 p (ec59007_951_1_1551 p)

@[reducible] noncomputable def ec59007_951_1_1744 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Prop :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_951_1_1726 p)

@[reducible] noncomputable def ec59007_951_1_1745 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec59007_951_1_436 ec59007_951_1_1624

@[reducible] noncomputable def ec59007_951_1_1751 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec59007_951_1_1726 p)

@[reducible] noncomputable def ec59007_951_1_1755 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1726 p)

@[reducible] noncomputable def ec59007_951_1_1766 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413638011224076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413638011224076) ec59007_951_1_135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413638011224076) ec59007_951_1_135 (ec59007_951_1_882 p) (ec59007_951_1_1371 p)

@[reducible] noncomputable def ec59007_951_1_1767 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) ec59007_951_1_21) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_130 (ec59007_951_1_1547 p) ec59007_951_1_511

@[reducible] noncomputable def ec59007_951_1_1776 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec59007_951_1_1755 p)

@[reducible] noncomputable def ec59007_951_1_1780 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_436 (ec59007_951_1_1669 p)

@[reducible] noncomputable def ec59007_951_1_1786 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) ec59007_951_1_10) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_127 (ec59007_951_1_1578 p) ec59007_951_1_574

@[reducible] noncomputable def ec59007_951_1_1787 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p)

@[reducible] noncomputable def ec59007_951_1_1804 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1547 p) (ec59007_951_1_854 p)

@[reducible] noncomputable def ec59007_951_1_1818 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p)

@[reducible] noncomputable def ec59007_951_1_1836 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_254) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_254 (ec59007_951_1_892 p) (ec59007_951_1_1396 p)

@[reducible] noncomputable def ec59007_951_1_1838 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_264) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_264 (ec59007_951_1_905 p) (ec59007_951_1_1392 p)

@[reducible] noncomputable def ec59007_951_1_1839 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_221) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_221 (ec59007_951_1_905 p) (ec59007_951_1_1403 p)

@[reducible] noncomputable def ec59007_951_1_1860 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_951_1_227) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_951_1_227 (ec59007_951_1_971 p) ec59007_951_1_1395

@[reducible] noncomputable def ec59007_951_1_1871 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p)

@[reducible] noncomputable def ec59007_951_1_1879 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) ec59007_951_1_21) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_130 (ec59007_951_1_1694 p) ec59007_951_1_511

@[reducible] noncomputable def ec59007_951_1_1898 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84577878272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84577878272) ec59007_951_1_4) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84577878272) ec59007_951_1_4 (ec59007_951_1_1726 p) ec59007_951_1_543

@[reducible] noncomputable def ec59007_951_1_1926 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_164 (ec59007_951_1_1570 p) (ec59007_951_1_1023 p)

@[reducible] noncomputable def ec59007_951_1_1939 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) ec59007_951_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_262 (ec59007_951_1_1578 p) (ec59007_951_1_978 p)

@[reducible] noncomputable def ec59007_951_1_1940 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41314176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41314176) ec59007_951_1_147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41314176) ec59007_951_1_147 (ec59007_951_1_1352 p) (ec59007_951_1_1188 p)

@[reducible] noncomputable def ec59007_951_1_1957 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)

@[reducible] noncomputable def ec59007_951_1_1972 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_372) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_372 ec59007_951_1_99 (ec59007_951_1_1838 p)

@[reducible] noncomputable def ec59007_951_1_1975 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) ec59007_951_1_213) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_457 (ec59007_951_1_1145 p) (ec59007_951_1_1406 p)

@[reducible] noncomputable def ec59007_951_1_1981 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_386) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_386 (ec59007_951_1_944 p) (ec59007_951_1_1630 p)

@[reducible] noncomputable def ec59007_951_1_1985 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1755 p) ec59007_951_1_954

@[reducible] noncomputable def ec59007_951_1_1990 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_363) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_363 (ec59007_951_1_281 p) (ec59007_951_1_1836 p)

@[reducible] noncomputable def ec59007_951_1_1997 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_404) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_404 (ec59007_951_1_315 p) (ec59007_951_1_1839 p)

@[reducible] noncomputable def ec59007_951_1_2016 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_241 (ec59007_951_1_1129 p) (ec59007_951_1_1634 p)

@[reducible] noncomputable def ec59007_951_1_2029 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) ec59007_951_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_244 (ec59007_951_1_1145 p) (ec59007_951_1_1620 p)

@[reducible] noncomputable def ec59007_951_1_2039 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_503 (ec59007_951_1_1975 p)

@[reducible] noncomputable def ec59007_951_1_2047 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_274) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_274 (ec59007_951_1_1336 p) (ec59007_951_1_1400 p)

@[reducible] noncomputable def ec59007_951_1_2074 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_362 (ec59007_951_1_2016 p)

@[reducible] noncomputable def ec59007_951_1_2076 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_491) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_491 ec59007_951_1_97 (ec59007_951_1_1972 p)

@[reducible] noncomputable def ec59007_951_1_2077 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_164 (ec59007_951_1_1316 p) (ec59007_951_1_1585 p)

@[reducible] noncomputable def ec59007_951_1_2083 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_546) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_546 ec59007_951_1_87 (ec59007_951_1_1981 p)

@[reducible] noncomputable def ec59007_951_1_2087 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_581) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_581 ec59007_951_1_97 (ec59007_951_1_1990 p)

@[reducible] noncomputable def ec59007_951_1_2091 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38445252736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38445252736) ec59007_951_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38445252736) ec59007_951_1_105 (ec59007_951_1_1314 p) (ec59007_951_1_1616 p)

@[reducible] noncomputable def ec59007_951_1_2095 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1501 p) (ec59007_951_1_1551 p)

@[reducible] noncomputable def ec59007_951_1_2105 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) ec59007_951_1_213) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_457 (ec59007_951_1_330 p) (ec59007_951_1_2029 p)

@[reducible] noncomputable def ec59007_951_1_2116 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_414) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_414 ec59007_951_1_97 (ec59007_951_1_2047 p)

@[reducible] noncomputable def ec59007_951_1_2119 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41314176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41314176) ec59007_951_1_238) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41314176) ec59007_951_1_238 (ec59007_951_1_927 p) (ec59007_951_1_1940 p)

@[reducible] noncomputable def ec59007_951_1_2121 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_269 (ec59007_951_1_1501 p) (ec59007_951_1_1551 p)

@[reducible] noncomputable def ec59007_951_1_2128 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p)

@[reducible] noncomputable def ec59007_951_1_2133 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_241 (ec59007_951_1_102 p) (ec59007_951_1_2077 p)

@[reducible] noncomputable def ec59007_951_1_2142 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) ec59007_951_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_247 (ec59007_951_1_1314 p) (ec59007_951_1_1767 p)

@[reducible] noncomputable def ec59007_951_1_2152 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_38 (ec59007_951_1_2121 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec59007_951_1_2172 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1240 p (ec59007_951_1_1926 p)

@[reducible] noncomputable def ec59007_951_1_2177 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_503 (ec59007_951_1_2105 p)

@[reducible] noncomputable def ec59007_951_1_2188 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p)

@[reducible] noncomputable def ec59007_951_1_2199 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_362 (ec59007_951_1_2133 p)

@[reducible] noncomputable def ec59007_951_1_2200 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_711) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_711 (ec59007_951_1_315 p) (ec59007_951_1_2076 p)

@[reducible] noncomputable def ec59007_951_1_2211 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_630) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_630 (ec59007_951_1_969 p) (ec59007_951_1_1997 p)

@[reducible] noncomputable def ec59007_951_1_2212 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_677 p (ec59007_951_1_2121 p)

@[reducible] noncomputable def ec59007_951_1_2225 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_683 (ec59007_951_1_485 p) (ec59007_951_1_2083 p)

@[reducible] noncomputable def ec59007_951_1_2234 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_362 (ec59007_951_1_2172 p)

@[reducible] noncomputable def ec59007_951_1_2248 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1694 p) (ec59007_951_1_1726 p)

@[reducible] noncomputable def ec59007_951_1_2252 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2121 p) (ec59007_951_1_918 p)

@[reducible] noncomputable def ec59007_951_1_2266 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) ec59007_951_1_229) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_461 (ec59007_951_1_1352 p) (ec59007_951_1_1939 p)

@[reducible] noncomputable def ec59007_951_1_2273 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_269 (ec59007_951_1_2121 p) (ec59007_951_1_918 p)

@[reducible] noncomputable def ec59007_951_1_2275 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) ec59007_951_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_247 (ec59007_951_1_1547 p) (ec59007_951_1_1879 p)

@[reducible] noncomputable def ec59007_951_1_2276 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2514030604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2514030604) ec59007_951_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2514030604) ec59007_951_1_13 (ec59007_951_1_2212 p) ec59007_951_1_488

@[reducible] noncomputable def ec59007_951_1_2289 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_38 (ec59007_951_1_2273 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec59007_951_1_2293 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) ec59007_951_1_261) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_387 (ec59007_951_1_912 p) (ec59007_951_1_2142 p)

@[reducible] noncomputable def ec59007_951_1_2294 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) ec59007_951_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_262 (ec59007_951_1_1755 p) (ec59007_951_1_1786 p)

@[reducible] noncomputable def ec59007_951_1_2299 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_688) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_688 (ec59007_951_1_330 p) (ec59007_951_1_2211 p)

@[reducible] noncomputable def ec59007_951_1_2301 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_617 (ec59007_951_1_2266 p)

@[reducible] noncomputable def ec59007_951_1_2308 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_808) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_808 ec59007_951_1_95 (ec59007_951_1_2225 p)

@[reducible] noncomputable def ec59007_951_1_2335 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_677 p (ec59007_951_1_2273 p)

@[reducible] noncomputable def ec59007_951_1_2346 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_2335 p)

@[reducible] noncomputable def ec59007_951_1_2348 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_692) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_692 ec59007_951_1_1181 (ec59007_951_1_2087 p)

@[reducible] noncomputable def ec59007_951_1_2360 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_591 (ec59007_951_1_2293 p)

@[reducible] noncomputable def ec59007_951_1_2364 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_38 (ec59007_951_1_2335 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec59007_951_1_2366 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_34 (ec59007_951_1_2335 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1413640525254668))

@[reducible] noncomputable def ec59007_951_1_2367 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84577878272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84577878272) ec59007_951_1_155) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84577878272) ec59007_951_1_155 (ec59007_951_1_1755 p) (ec59007_951_1_1898 p)

@[reducible] noncomputable def ec59007_951_1_2374 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2212 p) (ec59007_951_1_1134 p)

@[reducible] noncomputable def ec59007_951_1_2385 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_424 p (ec59007_951_1_2335 p)

@[reducible] noncomputable def ec59007_951_1_2386 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_596) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_596 ec59007_951_1_1181 (ec59007_951_1_2116 p)

@[reducible] noncomputable def ec59007_951_1_2392 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) ec59007_951_1_229) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_461 (ec59007_951_1_330 p) (ec59007_951_1_2294 p)

@[reducible] noncomputable def ec59007_951_1_2396 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_799) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_799 (ec59007_951_1_969 p) (ec59007_951_1_2200 p)

@[reducible] noncomputable def ec59007_951_1_2409 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p)

@[reducible] noncomputable def ec59007_951_1_2417 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_269 (ec59007_951_1_275 p) (ec59007_951_1_2335 p)

@[reducible] noncomputable def ec59007_951_1_2423 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) ec59007_951_1_261) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_387 (ec59007_951_1_854 p) (ec59007_951_1_2275 p)

@[reducible] noncomputable def ec59007_951_1_2426 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_2417 p)

@[reducible] noncomputable def ec59007_951_1_2427 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) ec59007_951_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_128 (ec59007_951_1_2335 p) ec59007_951_1_497

@[reducible] noncomputable def ec59007_951_1_2434 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) ec59007_951_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_128 ec59007_951_1_168 (ec59007_951_1_2366 p)

@[reducible] noncomputable def ec59007_951_1_2435 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec59007_951_1_2417 p)

@[reducible] noncomputable def ec59007_951_1_2444 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_828) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_828 ec59007_951_1_97 (ec59007_951_1_2308 p)

@[reducible] noncomputable def ec59007_951_1_2449 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2426 p) ec59007_951_1_99

@[reducible] noncomputable def ec59007_951_1_2454 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_617 (ec59007_951_1_2392 p)

@[reducible] noncomputable def ec59007_951_1_2477 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_591 (ec59007_951_1_2423 p)

@[reducible] noncomputable def ec59007_951_1_2483 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_164 (ec59007_951_1_1501 p) (ec59007_951_1_2152 p)

@[reducible] noncomputable def ec59007_951_1_2489 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_211 ec59007_951_1_311 (ec59007_951_1_2417 p)

@[reducible] noncomputable def ec59007_951_1_2492 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_2489 p)

@[reducible] noncomputable def ec59007_951_1_2496 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_728) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_728 (ec59007_951_1_330 p) (ec59007_951_1_2386 p)

@[reducible] noncomputable def ec59007_951_1_2506 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_302 (ec59007_951_1_2489 p)

@[reducible] noncomputable def ec59007_951_1_2512 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_820) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_820 (ec59007_951_1_330 p) (ec59007_951_1_2396 p)

@[reducible] noncomputable def ec59007_951_1_2520 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_775) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_775 (ec59007_951_1_969 p) (ec59007_951_1_2348 p)

@[reducible] noncomputable def ec59007_951_1_2522 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_269 ec59007_951_1_302 (ec59007_951_1_2489 p)

@[reducible] noncomputable def ec59007_951_1_2525 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11309124202037284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037284) ec59007_951_1_64) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11309124202037284) ec59007_951_1_64 (ec59007_951_1_2489 p) ec59007_951_1_602

@[reducible] noncomputable def ec59007_951_1_2526 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Prop :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_951_1_2522 p)

@[reducible] noncomputable def ec59007_951_1_2531 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_2522 p)

@[reducible] noncomputable def ec59007_951_1_2539 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec59007_951_1_2522 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec59007_951_1_2551 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2492 p) ec59007_951_1_947

@[reducible] noncomputable def ec59007_951_1_2557 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11309124202037256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037256) ec59007_951_1_160) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11309124202037256) ec59007_951_1_160 (ec59007_951_1_2489 p) ec59007_951_1_965

@[reducible] noncomputable def ec59007_951_1_2560 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec59007_951_1_26) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec59007_951_1_26 ec59007_951_1_302 (ec59007_951_1_2539 p)

@[reducible] noncomputable def ec59007_951_1_2566 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2514030604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2514030604) ec59007_951_1_149) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2514030604) ec59007_951_1_149 (ec59007_951_1_1694 p) (ec59007_951_1_2276 p)

@[reducible] noncomputable def ec59007_951_1_2571 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p)

@[reducible] noncomputable def ec59007_951_1_2577 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2531 p) (ec59007_951_1_932 p)

@[reducible] noncomputable def ec59007_951_1_2582 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_797) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_797 (ec59007_951_1_926 p) (ec59007_951_1_2496 p)

@[reducible] noncomputable def ec59007_951_1_2583 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_849) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_849 (ec59007_951_1_330 p) (ec59007_951_1_2520 p)

@[reducible] noncomputable def ec59007_951_1_2584 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_450 (ec59007_951_1_2522 p) (ec59007_951_1_859 p)

@[reducible] noncomputable def ec59007_951_1_2586 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_211 (ec59007_951_1_2522 p) (ec59007_951_1_902 p)

@[reducible] noncomputable def ec59007_951_1_2589 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_2586 p)

@[reducible] noncomputable def ec59007_951_1_2590 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_761) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_761 (ec59007_951_1_1578 p) (ec59007_951_1_2299 p)

@[reducible] noncomputable def ec59007_951_1_2595 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_263) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_263 (ec59007_951_1_2489 p) (ec59007_951_1_1200 p)

@[reducible] noncomputable def ec59007_951_1_2599 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_884) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_884 ec59007_951_1_1181 (ec59007_951_1_2444 p)

@[reducible] noncomputable def ec59007_951_1_2621 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_280) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_280 (ec59007_951_1_2417 p) (ec59007_951_1_1641 p)

@[reducible] noncomputable def ec59007_951_1_2627 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_241 (ec59007_951_1_1551 p) (ec59007_951_1_2483 p)

@[reducible] noncomputable def ec59007_951_1_2633 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_848) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_848 (ec59007_951_1_243 p) (ec59007_951_1_2582 p)

@[reducible] noncomputable def ec59007_951_1_2642 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_434) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_434 ec59007_951_1_99 (ec59007_951_1_2621 p)

@[reducible] noncomputable def ec59007_951_1_2644 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_362 (ec59007_951_1_2627 p)

@[reducible] noncomputable def ec59007_951_1_2649 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_401) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_401 ec59007_951_1_910 (ec59007_951_1_2595 p)

@[reducible] noncomputable def ec59007_951_1_2658 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_866) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_866 (ec59007_951_1_926 p) (ec59007_951_1_2583 p)

@[reducible] noncomputable def ec59007_951_1_2665 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_551) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_551 ec59007_951_1_97 (ec59007_951_1_2642 p)

@[reducible] noncomputable def ec59007_951_1_2667 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_867) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_867 ec59007_951_1_90 (ec59007_951_1_2633 p)

@[reducible] noncomputable def ec59007_951_1_2668 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_164 (ec59007_951_1_2121 p) (ec59007_951_1_2289 p)

@[reducible] noncomputable def ec59007_951_1_2677 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_850) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_850 (ec59007_951_1_1352 p) (ec59007_951_1_2590 p)

@[reducible] noncomputable def ec59007_951_1_2679 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_674) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_674 (ec59007_951_1_315 p) (ec59007_951_1_2665 p)

@[reducible] noncomputable def ec59007_951_1_2680 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_919) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_919 (ec59007_951_1_243 p) (ec59007_951_1_2658 p)

@[reducible] noncomputable def ec59007_951_1_2684 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2514030604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2514030604) ec59007_951_1_237) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2514030604) ec59007_951_1_237 (ec59007_951_1_1726 p) (ec59007_951_1_2566 p)

@[reducible] noncomputable def ec59007_951_1_2685 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_241 (ec59007_951_1_918 p) (ec59007_951_1_2668 p)

@[reducible] noncomputable def ec59007_951_1_2690 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_362 (ec59007_951_1_2685 p)

@[reducible] noncomputable def ec59007_951_1_2693 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p)

@[reducible] noncomputable def ec59007_951_1_2704 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) ec59007_951_1_129) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_236 (ec59007_951_1_2212 p) (ec59007_951_1_2434 p)

@[reducible] noncomputable def ec59007_951_1_2706 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_908) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_908 (ec59007_951_1_1570 p) (ec59007_951_1_2599 p)

@[reducible] noncomputable def ec59007_951_1_2710 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_786) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_786 (ec59007_951_1_330 p) (ec59007_951_1_2679 p)

@[reducible] noncomputable def ec59007_951_1_2714 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_938) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_938 ec59007_951_1_90 (ec59007_951_1_2680 p)

@[reducible] noncomputable def ec59007_951_1_2724 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_869) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_869 (ec59007_951_1_984 p) (ec59007_951_1_2677 p)

@[reducible] noncomputable def ec59007_951_1_2727 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_164 (ec59007_951_1_2417 p) (ec59007_951_1_2364 p)

@[reducible] noncomputable def ec59007_951_1_2731 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_937) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_937 (ec59007_951_1_330 p) (ec59007_951_1_2706 p)

@[reducible] noncomputable def ec59007_951_1_2737 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) ec59007_951_1_129) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_236 (ec59007_951_1_2417 p) (ec59007_951_1_2427 p)

@[reducible] noncomputable def ec59007_951_1_2738 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) ec59007_951_1_265) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_365 (ec59007_951_1_1134 p) (ec59007_951_1_2704 p)

@[reducible] noncomputable def ec59007_951_1_2739 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_951_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_241 (ec59007_951_1_330 p) (ec59007_951_1_2727 p)

@[reducible] noncomputable def ec59007_951_1_2740 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_907) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_907 (ec59007_951_1_1578 p) (ec59007_951_1_2667 p)

@[reducible] noncomputable def ec59007_951_1_2748 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_362 (ec59007_951_1_2739 p)

@[reducible] noncomputable def ec59007_951_1_2754 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_623 (ec59007_951_1_2738 p)

@[reducible] noncomputable def ec59007_951_1_2760 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) ec59007_951_1_265) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_365 (ec59007_951_1_330 p) (ec59007_951_1_2737 p)

@[reducible] noncomputable def ec59007_951_1_2765 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_870) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_870 (ec59007_951_1_2346 p) (ec59007_951_1_2512 p)

@[reducible] noncomputable def ec59007_951_1_2769 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_623 (ec59007_951_1_2760 p)

@[reducible] noncomputable def ec59007_951_1_2775 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11309124202037284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037284) ec59007_951_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11309124202037284) ec59007_951_1_115 (ec59007_951_1_2417 p) (ec59007_951_1_2525 p)

@[reducible] noncomputable def ec59007_951_1_2777 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_911) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_911 (ec59007_951_1_922 p) (ec59007_951_1_2724 p)

@[reducible] noncomputable def ec59007_951_1_2779 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_951) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_951 ec59007_951_1_94 (ec59007_951_1_2740 p)

@[reducible] noncomputable def ec59007_951_1_2781 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p)

@[reducible] noncomputable def ec59007_951_1_2793 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_986) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_986 (ec59007_951_1_1133 p) (ec59007_951_1_2731 p)

@[reducible] noncomputable def ec59007_951_1_2796 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_987) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_987 (ec59007_951_1_1578 p) (ec59007_951_1_2714 p)

@[reducible] noncomputable def ec59007_951_1_2797 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec59007_951_1_109) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec59007_951_1_109 (ec59007_951_1_2489 p) (ec59007_951_1_2560 p)

@[reducible] noncomputable def ec59007_951_1_2803 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p)

@[reducible] noncomputable def ec59007_951_1_2808 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_920) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_920 (ec59007_951_1_984 p) (ec59007_951_1_2765 p)

@[reducible] noncomputable def ec59007_951_1_2810 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_957) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_957 (ec59007_951_1_927 p) (ec59007_951_1_2777 p)

@[reducible] noncomputable def ec59007_951_1_2814 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1026) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_1026 (ec59007_951_1_242 p) (ec59007_951_1_2796 p)

@[reducible] noncomputable def ec59007_951_1_2818 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_561) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_561 (ec59007_951_1_2417 p) (ec59007_951_1_2649 p)

@[reducible] noncomputable def ec59007_951_1_2823 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1033) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_1033 (ec59007_951_1_926 p) (ec59007_951_1_2793 p)

@[reducible] noncomputable def ec59007_951_1_2828 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_1010) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_1010 (ec59007_951_1_1352 p) (ec59007_951_1_2779 p)

@[reducible] noncomputable def ec59007_951_1_2830 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_743) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_743 ec59007_951_1_97 (ec59007_951_1_2818 p)

@[reducible] noncomputable def ec59007_951_1_2832 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_939) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_939 (ec59007_951_1_922 p) (ec59007_951_1_2808 p)

@[reducible] noncomputable def ec59007_951_1_2837 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_981) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_981 (ec59007_951_1_991 p) (ec59007_951_1_2810 p)

@[reducible] noncomputable def ec59007_951_1_2844 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1063) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_1063 (ec59007_951_1_243 p) (ec59007_951_1_2823 p)

@[reducible] noncomputable def ec59007_951_1_2846 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_1030) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_1030 ec59007_951_1_92 (ec59007_951_1_2828 p)

@[reducible] noncomputable def ec59007_951_1_2847 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_822) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_822 (ec59007_951_1_2335 p) (ec59007_951_1_2710 p)

@[reducible] noncomputable def ec59007_951_1_2849 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_774) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_774 (ec59007_951_1_969 p) (ec59007_951_1_2830 p)

@[reducible] noncomputable def ec59007_951_1_2852 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_985) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_985 (ec59007_951_1_991 p) (ec59007_951_1_2832 p)

@[reducible] noncomputable def ec59007_951_1_2853 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1057) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_1057 (ec59007_951_1_1352 p) (ec59007_951_1_2814 p)

@[reducible] noncomputable def ec59007_951_1_2854 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_1107 ec59007_951_1_90 (ec59007_951_1_2844 p)

@[reducible] noncomputable def ec59007_951_1_2855 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1036) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1036 (ec59007_951_1_921 p) (ec59007_951_1_2837 p)

@[reducible] noncomputable def ec59007_951_1_2860 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_831) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_831 (ec59007_951_1_330 p) (ec59007_951_1_2849 p)

@[reducible] noncomputable def ec59007_951_1_2865 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_880) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_880 (ec59007_951_1_984 p) (ec59007_951_1_2847 p)

@[reducible] noncomputable def ec59007_951_1_2869 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1088) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_1088 ec59007_951_1_94 (ec59007_951_1_2853 p)

@[reducible] noncomputable def ec59007_951_1_2870 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1061) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1061 (ec59007_951_1_89 p) (ec59007_951_1_2855 p)

@[reducible] noncomputable def ec59007_951_1_2872 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1034) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1034 (ec59007_951_1_921 p) (ec59007_951_1_2852 p)

@[reducible] noncomputable def ec59007_951_1_2876 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_913) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_913 (ec59007_951_1_922 p) (ec59007_951_1_2865 p)

@[reducible] noncomputable def ec59007_951_1_2879 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_1067) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_1067 (ec59007_951_1_1755 p) (ec59007_951_1_2846 p)

@[reducible] noncomputable def ec59007_951_1_2880 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_1131 ec59007_951_1_92 (ec59007_951_1_2869 p)

@[reducible] noncomputable def ec59007_951_1_2882 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1073) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1073 (ec59007_951_1_89 p) (ec59007_951_1_2872 p)

@[reducible] noncomputable def ec59007_951_1_2884 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1105 (ec59007_951_1_926 p) (ec59007_951_1_2870 p)

@[reducible] noncomputable def ec59007_951_1_2886 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_1128 (ec59007_951_1_1578 p) (ec59007_951_1_2854 p)

@[reducible] noncomputable def ec59007_951_1_2889 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_945) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_945 (ec59007_951_1_991 p) (ec59007_951_1_2876 p)

@[reducible] noncomputable def ec59007_951_1_2892 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_1091) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_1091 (ec59007_951_1_927 p) (ec59007_951_1_2879 p)

@[reducible] noncomputable def ec59007_951_1_2894 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1087) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1087 (ec59007_951_1_906 p) (ec59007_951_1_2882 p)

@[reducible] noncomputable def ec59007_951_1_2895 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_1144 (ec59007_951_1_984 p) (ec59007_951_1_2880 p)

@[reducible] noncomputable def ec59007_951_1_2900 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1125 (ec59007_951_1_906 p) (ec59007_951_1_2884 p)

@[reducible] noncomputable def ec59007_951_1_2901 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1004) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1004 (ec59007_951_1_921 p) (ec59007_951_1_2889 p)

@[reducible] noncomputable def ec59007_951_1_2908 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1137) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_1137 (ec59007_951_1_1352 p) (ec59007_951_1_2886 p)

@[reducible] noncomputable def ec59007_951_1_2910 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_1115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_1115 (ec59007_951_1_1145 p) (ec59007_951_1_2892 p)

@[reducible] noncomputable def ec59007_951_1_2911 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_886) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_886 (ec59007_951_1_2335 p) (ec59007_951_1_2860 p)

@[reducible] noncomputable def ec59007_951_1_2912 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1018) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1018 (ec59007_951_1_89 p) (ec59007_951_1_2901 p)

@[reducible] noncomputable def ec59007_951_1_2915 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_1168 (ec59007_951_1_975 p) (ec59007_951_1_2895 p)

@[reducible] noncomputable def ec59007_951_1_2916 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1171) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_1171 ec59007_951_1_94 (ec59007_951_1_2908 p)

@[reducible] noncomputable def ec59007_951_1_2917 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 417604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 417604) ec59007_951_1_1139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 417604) ec59007_951_1_1139 (ec59007_951_1_102 p) (ec59007_951_1_2910 p)

@[reducible] noncomputable def ec59007_951_1_2918 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_915) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_915 (ec59007_951_1_984 p) (ec59007_951_1_2911 p)

@[reducible] noncomputable def ec59007_951_1_2922 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1070) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1070 (ec59007_951_1_906 p) (ec59007_951_1_2912 p)

@[reducible] noncomputable def ec59007_951_1_2928 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1199) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_1199 ec59007_951_1_92 (ec59007_951_1_2916 p)

@[reducible] noncomputable def ec59007_951_1_2933 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 417604) ec59007_951_1_1176 (ec59007_951_1_2917 p)

@[reducible] noncomputable def ec59007_951_1_2947 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_948) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_948 (ec59007_951_1_922 p) (ec59007_951_1_2918 p)

@[reducible] noncomputable def ec59007_951_1_2952 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1212) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_1212 (ec59007_951_1_1755 p) (ec59007_951_1_2915 p)

@[reducible] noncomputable def ec59007_951_1_2957 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1116 (ec59007_951_1_2492 p) (ec59007_951_1_2894 p)

@[reducible] noncomputable def ec59007_951_1_2958 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1230) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_1230 (ec59007_951_1_922 p) (ec59007_951_1_2952 p)

@[reducible] noncomputable def ec59007_951_1_2960 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1233) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_1233 (ec59007_951_1_1755 p) (ec59007_951_1_2928 p)

@[reducible] noncomputable def ec59007_951_1_2965 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1138 (ec59007_951_1_2589 p) (ec59007_951_1_2900 p)

@[reducible] noncomputable def ec59007_951_1_2968 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1266) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_1266 (ec59007_951_1_927 p) (ec59007_951_1_2958 p)

@[reducible] noncomputable def ec59007_951_1_2970 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_980) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_980 (ec59007_951_1_2212 p) (ec59007_951_1_2947 p)

@[reducible] noncomputable def ec59007_951_1_2971 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1265) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_1265 (ec59007_951_1_927 p) (ec59007_951_1_2960 p)

@[reducible] noncomputable def ec59007_951_1_2975 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) ec59007_951_1_1293) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) ec59007_951_1_1293 (ec59007_951_1_102 p) (ec59007_951_1_2968 p)

@[reducible] noncomputable def ec59007_951_1_2976 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) ec59007_951_1_1309) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) ec59007_951_1_1309 (ec59007_951_1_102 p) (ec59007_951_1_2971 p)

@[reducible] noncomputable def ec59007_951_1_2978 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1019) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_1019 (ec59007_951_1_1134 p) (ec59007_951_1_2970 p)

@[reducible] noncomputable def ec59007_951_1_2979 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1106 (ec59007_951_1_2589 p) (ec59007_951_1_2922 p)

@[reducible] noncomputable def ec59007_951_1_2984 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)

@[reducible] noncomputable def ec59007_951_1_2998 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)

@[reducible] noncomputable def ec59007_951_1_3013 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1060) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_1060 (ec59007_951_1_1694 p) (ec59007_951_1_2978 p)

@[reducible] noncomputable def ec59007_951_1_3018 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1148) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1148 (ec59007_951_1_2589 p) (ec59007_951_1_2957 p)

@[reducible] noncomputable def ec59007_951_1_3024 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1164 (ec59007_951_1_2531 p) (ec59007_951_1_2965 p)

@[reducible] noncomputable def ec59007_951_1_3029 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_1102 (ec59007_951_1_1726 p) (ec59007_951_1_3013 p)

@[reducible] noncomputable def ec59007_951_1_3030 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1211 (ec59007_951_1_932 p) (ec59007_951_1_3024 p)

@[reducible] noncomputable def ec59007_951_1_3031 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1121 (ec59007_951_1_2492 p) (ec59007_951_1_2979 p)

@[reducible] noncomputable def ec59007_951_1_3037 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1130) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_1130 (ec59007_951_1_882 p) (ec59007_951_1_3029 p)

@[reducible] noncomputable def ec59007_951_1_3039 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1241) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1241 (ec59007_951_1_971 p) (ec59007_951_1_3030 p)

@[reducible] noncomputable def ec59007_951_1_3043 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1267) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1267 (ec59007_951_1_243 p) (ec59007_951_1_3039 p)

@[reducible] noncomputable def ec59007_951_1_3044 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_1140 (ec59007_951_1_1547 p) (ec59007_951_1_3037 p)

@[reducible] noncomputable def ec59007_951_1_3045 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1165 (ec59007_951_1_2531 p) (ec59007_951_1_3018 p)

@[reducible] noncomputable def ec59007_951_1_3047 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1303) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1303 (ec59007_951_1_964 p) (ec59007_951_1_3043 p)

@[reducible] noncomputable def ec59007_951_1_3048 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1172) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_1172 (ec59007_951_1_854 p) (ec59007_951_1_3044 p)

@[reducible] noncomputable def ec59007_951_1_3049 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1203) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1203 (ec59007_951_1_932 p) (ec59007_951_1_3045 p)

@[reducible] noncomputable def ec59007_951_1_3053 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1328) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1328 (ec59007_951_1_242 p) (ec59007_951_1_3047 p)

@[reducible] noncomputable def ec59007_951_1_3054 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1156 (ec59007_951_1_2531 p) (ec59007_951_1_3031 p)

@[reducible] noncomputable def ec59007_951_1_3055 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1213) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_1213 (ec59007_951_1_1314 p) (ec59007_951_1_3048 p)

@[reducible] noncomputable def ec59007_951_1_3057 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1236 (ec59007_951_1_971 p) (ec59007_951_1_3049 p)

@[reducible] noncomputable def ec59007_951_1_3060 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1360) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1360 (ec59007_951_1_975 p) (ec59007_951_1_3053 p)

@[reducible] noncomputable def ec59007_951_1_3061 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1169) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1169 (ec59007_951_1_932 p) (ec59007_951_1_3054 p)

@[reducible] noncomputable def ec59007_951_1_3062 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1260) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1260 (ec59007_951_1_243 p) (ec59007_951_1_3057 p)

@[reducible] noncomputable def ec59007_951_1_3066 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1234) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_1234 (ec59007_951_1_912 p) (ec59007_951_1_3055 p)

@[reducible] noncomputable def ec59007_951_1_3071 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1204) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1204 (ec59007_951_1_971 p) (ec59007_951_1_3061 p)

@[reducible] noncomputable def ec59007_951_1_3072 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1295) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1295 (ec59007_951_1_964 p) (ec59007_951_1_3062 p)

@[reducible] noncomputable def ec59007_951_1_3073 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1229) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1229 (ec59007_951_1_243 p) (ec59007_951_1_3071 p)

@[reducible] noncomputable def ec59007_951_1_3074 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1391) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1391 (ec59007_951_1_1755 p) (ec59007_951_1_3060 p)

@[reducible] noncomputable def ec59007_951_1_3075 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1326) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1326 (ec59007_951_1_242 p) (ec59007_951_1_3072 p)

@[reducible] noncomputable def ec59007_951_1_3077 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1262) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1262 (ec59007_951_1_964 p) (ec59007_951_1_3073 p)

@[reducible] noncomputable def ec59007_951_1_3078 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1421) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1421 (ec59007_951_1_102 p) (ec59007_951_1_3074 p)

@[reducible] noncomputable def ec59007_951_1_3081 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1294) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1294 (ec59007_951_1_242 p) (ec59007_951_1_3077 p)

@[reducible] noncomputable def ec59007_951_1_3085 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)

@[reducible] noncomputable def ec59007_951_1_3098 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1263) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_1263 (ec59007_951_1_2522 p) (ec59007_951_1_3066 p)

@[reducible] noncomputable def ec59007_951_1_3104 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_1312 (ec59007_951_1_1159 p) (ec59007_951_1_3098 p)

@[reducible] noncomputable def ec59007_951_1_3106 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1356) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1356 (ec59007_951_1_2426 p) (ec59007_951_1_3075 p)

@[reducible] noncomputable def ec59007_951_1_3110 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1323) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_1323 (ec59007_951_1_942 p) (ec59007_951_1_3104 p)

@[reducible] noncomputable def ec59007_951_1_3111 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1374 (ec59007_951_1_975 p) (ec59007_951_1_3106 p)

@[reducible] noncomputable def ec59007_951_1_3112 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1321) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1321 (ec59007_951_1_2426 p) (ec59007_951_1_3081 p)

@[reducible] noncomputable def ec59007_951_1_3113 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1354) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_1354 (ec59007_951_1_242 p) (ec59007_951_1_3110 p)

@[reducible] noncomputable def ec59007_951_1_3115 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1404) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1404 (ec59007_951_1_102 p) (ec59007_951_1_3111 p)

@[reducible] noncomputable def ec59007_951_1_3116 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1365) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1365 (ec59007_951_1_102 p) (ec59007_951_1_3112 p)

@[reducible] noncomputable def ec59007_951_1_3118 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) ec59007_951_1_1383) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) ec59007_951_1_1383 (ec59007_951_1_975 p) (ec59007_951_1_3113 p)

@[reducible] noncomputable def ec59007_951_1_3120 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)

@[reducible] noncomputable def ec59007_951_1_3133 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1444) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1444 (ec59007_951_1_904 p) (ec59007_951_1_3115 p)

@[reducible] noncomputable def ec59007_951_1_3137 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)

@[reducible] noncomputable def ec59007_951_1_3156 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)

@[reducible] noncomputable def ec59007_1470_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) (nat_lit 1)

@[reducible] noncomputable def ec59007_1470_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec59007_1470_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec59007_1470_1_10 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec59007_1470_1_11 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec59007_1470_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec59007_1470_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec59007_1470_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec59007_1470_1_16 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_4 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec59007_1470_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec59007_1470_1_2

@[reducible] noncomputable def ec59007_1470_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_0

@[reducible] noncomputable def ec59007_1470_1_21 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_4 (OAI.NumberTheory.ABC.Effective.Params.T p)

@[reducible] noncomputable def ec59007_1470_1_22 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_4 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec59007_1470_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_17

@[reducible] noncomputable def ec59007_1470_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1470_1_14

@[reducible] noncomputable def ec59007_1470_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_17

@[reducible] noncomputable def ec59007_1470_1_30 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_16 p)

@[reducible] noncomputable def ec59007_1470_1_31 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_21 p)

@[reducible] noncomputable def ec59007_1470_1_33 :
    Nat :=
  ec59007_1470_1_29 (nat_lit 1)

@[reducible] noncomputable def ec59007_1470_1_34 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_22 p)

@[reducible] noncomputable def ec59007_1470_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_19

@[reducible] noncomputable def ec59007_1470_1_36 :
    Nat :=
  ec59007_1470_1_26 (nat_lit 1)

@[reducible] noncomputable def ec59007_1470_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_1470_1_27

@[reducible] noncomputable def ec59007_1470_1_38 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_31 p)

@[reducible] noncomputable def ec59007_1470_1_39 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec59007_1470_1_33

@[reducible] noncomputable def ec59007_1470_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_35

@[reducible] noncomputable def ec59007_1470_1_41 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1470_1_36

@[reducible] noncomputable def ec59007_1470_1_42 :
    Nat :=
  ec59007_1470_1_26 ec59007_1470_1_2

@[reducible] noncomputable def ec59007_1470_1_45 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec59007_1470_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec59007_1470_1_46 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) (nat_lit 1) ec59007_1470_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20645894409422114784))

@[reducible] noncomputable def ec59007_1470_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_40

@[reducible] noncomputable def ec59007_1470_1_49 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p)

@[reducible] noncomputable def ec59007_1470_1_51 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec59007_1470_1_41

@[reducible] noncomputable def ec59007_1470_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_47

@[reducible] noncomputable def ec59007_1470_1_54 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_48 (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec59007_1470_1_55 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_49 p (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec59007_1470_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_53

@[reducible] noncomputable def ec59007_1470_1_57 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_55 p)

@[reducible] noncomputable def ec59007_1470_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_56

@[reducible] noncomputable def ec59007_1470_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_58

@[reducible] noncomputable def ec59007_1470_1_61 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_54 p ec59007_1470_1_25

@[reducible] noncomputable def ec59007_1470_1_62 :
    Nat :=
  Nat.add ec59007_1470_1_39 ec59007_1470_1_42

@[reducible] noncomputable def ec59007_1470_1_63 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_54 p ec59007_1470_1_18

@[reducible] noncomputable def ec59007_1470_1_64 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_63 p)

@[reducible] noncomputable def ec59007_1470_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_60

@[reducible] noncomputable def ec59007_1470_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec59007_1470_1_67 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_61 p)

@[reducible] noncomputable def ec59007_1470_1_68 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_48 (ec59007_1470_1_16 p) ec59007_1470_1_24

@[reducible] noncomputable def ec59007_1470_1_69 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_48 (ec59007_1470_1_22 p) ec59007_1470_1_23

@[reducible] noncomputable def ec59007_1470_1_70 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec59007_1470_1_69 p)

@[reducible] noncomputable def ec59007_1470_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_65

@[reducible] noncomputable def ec59007_1470_1_74 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec59007_1470_1_68 p)

@[reducible] noncomputable def ec59007_1470_1_76 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_68 p)

@[reducible] noncomputable def ec59007_1470_1_77 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_69 p)

@[reducible] noncomputable def ec59007_1470_1_78 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_70 p)

@[reducible] noncomputable def ec59007_1470_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_72

@[reducible] noncomputable def ec59007_1470_1_80 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_74 p)

@[reducible] noncomputable def ec59007_1470_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_79

@[reducible] noncomputable def ec59007_1470_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_82

@[reducible] noncomputable def ec59007_1470_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_85

@[reducible] noncomputable def ec59007_1470_1_87 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_49 p (ec59007_1470_1_61 p)

@[reducible] noncomputable def ec59007_1470_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_86

@[reducible] noncomputable def ec59007_1470_1_89 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_87 p)

@[reducible] noncomputable def ec59007_1470_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_88

@[reducible] noncomputable def ec59007_1470_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_0 ec59007_1470_1_66 ec59007_1470_1_46

@[reducible] noncomputable def ec59007_1470_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_90

@[reducible] noncomputable def ec59007_1470_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_1470_1_91

@[reducible] noncomputable def ec59007_1470_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_93

@[reducible] noncomputable def ec59007_1470_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_95

@[reducible] noncomputable def ec59007_1470_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_96

@[reducible] noncomputable def ec59007_1470_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_97

@[reducible] noncomputable def ec59007_1470_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98

@[reducible] noncomputable def ec59007_1470_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98

@[reducible] noncomputable def ec59007_1470_1_101 :
    Nat :=
  ec59007_1470_1_99 (nat_lit 1)

@[reducible] noncomputable def ec59007_1470_1_102 :
    Nat :=
  ec59007_1470_1_100 (nat_lit 1)

@[reducible] noncomputable def ec59007_1470_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_19 ec59007_1470_1_12 ec59007_1470_1_92

@[reducible] noncomputable def ec59007_1470_1_104 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_0

@[reducible] noncomputable def ec59007_1470_1_105 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_0

@[reducible] noncomputable def ec59007_1470_1_106 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1470_1_102

@[reducible] noncomputable def ec59007_1470_1_107 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_1470_1_102

@[reducible] noncomputable def ec59007_1470_1_108 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_1470_1_101

@[reducible] noncomputable def ec59007_1470_1_109 :
    Nat :=
  Nat.mul (nat_lit 594) ec59007_1470_1_105

@[reducible] noncomputable def ec59007_1470_1_110 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1470_1_104

@[reducible] noncomputable def ec59007_1470_1_111 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_19

@[reducible] noncomputable def ec59007_1470_1_112 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_19

@[reducible] noncomputable def ec59007_1470_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec59007_1470_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec59007_1470_1_2 ec59007_1470_1_91 ec59007_1470_1_45

@[reducible] noncomputable def ec59007_1470_1_114 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1472539603757957119)) ec59007_1470_1_106

@[reducible] noncomputable def ec59007_1470_1_115 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_35

@[reducible] noncomputable def ec59007_1470_1_116 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_35

@[reducible] noncomputable def ec59007_1470_1_118 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_40

@[reducible] noncomputable def ec59007_1470_1_119 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_40

@[reducible] noncomputable def ec59007_1470_1_120 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_1470_1_116

@[reducible] noncomputable def ec59007_1470_1_121 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_47

@[reducible] noncomputable def ec59007_1470_1_122 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_47

@[reducible] noncomputable def ec59007_1470_1_123 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_1470_1_122

@[reducible] noncomputable def ec59007_1470_1_124 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_53

@[reducible] noncomputable def ec59007_1470_1_125 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_1470_1_121

@[reducible] noncomputable def ec59007_1470_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1470_1_17 ec59007_1470_1_113

@[reducible] noncomputable def ec59007_1470_1_129 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_53

@[reducible] noncomputable def ec59007_1470_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_35 ec59007_1470_1_14 ec59007_1470_1_103

@[reducible] noncomputable def ec59007_1470_1_132 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_56

@[reducible] noncomputable def ec59007_1470_1_133 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_56

@[reducible] noncomputable def ec59007_1470_1_134 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_58

@[reducible] noncomputable def ec59007_1470_1_135 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_58

@[reducible] noncomputable def ec59007_1470_1_136 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_60

@[reducible] noncomputable def ec59007_1470_1_137 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_60

@[reducible] noncomputable def ec59007_1470_1_138 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_65

@[reducible] noncomputable def ec59007_1470_1_139 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_65

@[reducible] noncomputable def ec59007_1470_1_140 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_72

@[reducible] noncomputable def ec59007_1470_1_141 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1470_1_139

@[reducible] noncomputable def ec59007_1470_1_142 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_72

@[reducible] noncomputable def ec59007_1470_1_143 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_79

@[reducible] noncomputable def ec59007_1470_1_144 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1470_1_140

@[reducible] noncomputable def ec59007_1470_1_145 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_79

@[reducible] noncomputable def ec59007_1470_1_146 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_82

@[reducible] noncomputable def ec59007_1470_1_147 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_82

@[reducible] noncomputable def ec59007_1470_1_148 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1470_1_143

@[reducible] noncomputable def ec59007_1470_1_149 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_85

@[reducible] noncomputable def ec59007_1470_1_150 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_85

@[reducible] noncomputable def ec59007_1470_1_151 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_1470_1_146

@[reducible] noncomputable def ec59007_1470_1_152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_40 ec59007_1470_1_15 ec59007_1470_1_131

@[reducible] noncomputable def ec59007_1470_1_153 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_86

@[reducible] noncomputable def ec59007_1470_1_154 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_86

@[reducible] noncomputable def ec59007_1470_1_155 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_88

@[reducible] noncomputable def ec59007_1470_1_156 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_88

@[reducible] noncomputable def ec59007_1470_1_157 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_90

@[reducible] noncomputable def ec59007_1470_1_158 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_90

@[reducible] noncomputable def ec59007_1470_1_159 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_93

@[reducible] noncomputable def ec59007_1470_1_160 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_93

@[reducible] noncomputable def ec59007_1470_1_161 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_95

@[reducible] noncomputable def ec59007_1470_1_162 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_95

@[reducible] noncomputable def ec59007_1470_1_163 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_96

@[reducible] noncomputable def ec59007_1470_1_164 :
    Nat :=
  Nat.mul (nat_lit 995) ec59007_1470_1_161

@[reducible] noncomputable def ec59007_1470_1_165 :
    Nat :=
  Nat.mul (nat_lit 1000) ec59007_1470_1_162

@[reducible] noncomputable def ec59007_1470_1_166 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_96

@[reducible] noncomputable def ec59007_1470_1_167 :
    Nat :=
  ec59007_1470_1_99 ec59007_1470_1_97

@[reducible] noncomputable def ec59007_1470_1_168 :
    Nat :=
  ec59007_1470_1_100 ec59007_1470_1_97

@[reducible] noncomputable def ec59007_1470_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_47 ec59007_1470_1_8 ec59007_1470_1_152

@[reducible] noncomputable def ec59007_1470_1_170 :
    Nat :=
  Nat.add ec59007_1470_1_108 ec59007_1470_1_110

@[reducible] noncomputable def ec59007_1470_1_171 :
    Nat :=
  Nat.add ec59007_1470_1_105 ec59007_1470_1_115

@[reducible] noncomputable def ec59007_1470_1_172 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 21390950399999999)) ec59007_1470_1_170

@[reducible] noncomputable def ec59007_1470_1_173 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 644245094399999999)) ec59007_1470_1_171

@[reducible] noncomputable def ec59007_1470_1_174 :
    Nat :=
  Nat.add ec59007_1470_1_109 ec59007_1470_1_125

@[reducible] noncomputable def ec59007_1470_1_175 :
    Nat :=
  Nat.add ec59007_1470_1_120 ec59007_1470_1_118

@[reducible] noncomputable def ec59007_1470_1_176 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2516582399999999)) ec59007_1470_1_174

@[reducible] noncomputable def ec59007_1470_1_177 :
    Nat :=
  Nat.add ec59007_1470_1_123 ec59007_1470_1_119

@[reducible] noncomputable def ec59007_1470_1_178 :
    Nat :=
  ec59007_1470_1_1 ec59007_1470_1_177

@[reducible] noncomputable def ec59007_1470_1_179 :
    Nat :=
  Nat.add ec59007_1470_1_129 ec59007_1470_1_134

@[reducible] noncomputable def ec59007_1470_1_180 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_53 (ec59007_1470_1_57 p) ec59007_1470_1_169

@[reducible] noncomputable def ec59007_1470_1_181 :
    Nat :=
  Nat.add ec59007_1470_1_154 ec59007_1470_1_107

@[reducible] noncomputable def ec59007_1470_1_182 :
    Nat :=
  Nat.add ec59007_1470_1_133 ec59007_1470_1_136

@[reducible] noncomputable def ec59007_1470_1_183 :
    Nat :=
  Nat.add ec59007_1470_1_158 ec59007_1470_1_107

@[reducible] noncomputable def ec59007_1470_1_184 :
    Nat :=
  Nat.add ec59007_1470_1_111 ec59007_1470_1_163

@[reducible] noncomputable def ec59007_1470_1_185 :
    Nat :=
  Nat.add ec59007_1470_1_144 ec59007_1470_1_138

@[reducible] noncomputable def ec59007_1470_1_186 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 214748364799999)) ec59007_1470_1_185

@[reducible] noncomputable def ec59007_1470_1_187 :
    Nat :=
  ec59007_1470_1_1 ec59007_1470_1_184

@[reducible] noncomputable def ec59007_1470_1_188 :
    Nat :=
  Nat.add ec59007_1470_1_151 ec59007_1470_1_145

@[reducible] noncomputable def ec59007_1470_1_189 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_56 (ec59007_1470_1_31 p) (ec59007_1470_1_180 p)

@[reducible] noncomputable def ec59007_1470_1_190 :
    Nat :=
  Nat.add ec59007_1470_1_150 ec59007_1470_1_147

@[reducible] noncomputable def ec59007_1470_1_191 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 327679)) ec59007_1470_1_188

@[reducible] noncomputable def ec59007_1470_1_192 :
    Nat :=
  Nat.add ec59007_1470_1_132 ec59007_1470_1_167

@[reducible] noncomputable def ec59007_1470_1_193 :
    Nat :=
  ec59007_1470_1_6 ec59007_1470_1_190

@[reducible] noncomputable def ec59007_1470_1_194 :
    Nat :=
  Nat.add ec59007_1470_1_153 ec59007_1470_1_149

@[reducible] noncomputable def ec59007_1470_1_195 :
    Nat :=
  Nat.add ec59007_1470_1_137 ec59007_1470_1_164

@[reducible] noncomputable def ec59007_1470_1_196 :
    Nat :=
  ec59007_1470_1_6 ec59007_1470_1_194

@[reducible] noncomputable def ec59007_1470_1_197 :
    Nat :=
  Nat.add ec59007_1470_1_166 ec59007_1470_1_142

@[reducible] noncomputable def ec59007_1470_1_198 :
    Nat :=
  ec59007_1470_1_1 ec59007_1470_1_197

@[reducible] noncomputable def ec59007_1470_1_199 :
    Nat :=
  Nat.add ec59007_1470_1_157 ec59007_1470_1_156

@[reducible] noncomputable def ec59007_1470_1_200 :
    Nat :=
  Nat.add ec59007_1470_1_175 ec59007_1470_1_112

@[reducible] noncomputable def ec59007_1470_1_201 :
    Nat :=
  ec59007_1470_1_3 ec59007_1470_1_199

@[reducible] noncomputable def ec59007_1470_1_202 :
    Nat :=
  Nat.add ec59007_1470_1_155 ec59007_1470_1_161

@[reducible] noncomputable def ec59007_1470_1_203 :
    Nat :=
  ec59007_1470_1_1 ec59007_1470_1_200

@[reducible] noncomputable def ec59007_1470_1_204 :
    Nat :=
  ec59007_1470_1_3 ec59007_1470_1_202

@[reducible] noncomputable def ec59007_1470_1_206 :
    Nat :=
  Nat.add ec59007_1470_1_165 ec59007_1470_1_159

@[reducible] noncomputable def ec59007_1470_1_207 :
    Nat :=
  Nat.add ec59007_1470_1_160 ec59007_1470_1_168

@[reducible] noncomputable def ec59007_1470_1_208 :
    Nat :=
  Nat.add ec59007_1470_1_179 ec59007_1470_1_114

@[reducible] noncomputable def ec59007_1470_1_209 :
    Nat :=
  Nat.add ec59007_1470_1_135 ec59007_1470_1_182

@[reducible] noncomputable def ec59007_1470_1_210 :
    Nat :=
  Nat.add ec59007_1470_1_141 ec59007_1470_1_181

@[reducible] noncomputable def ec59007_1470_1_211 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_58 (ec59007_1470_1_89 p) (ec59007_1470_1_189 p)

@[reducible] noncomputable def ec59007_1470_1_212 :
    Nat :=
  ec59007_1470_1_6 ec59007_1470_1_210

@[reducible] noncomputable def ec59007_1470_1_213 :
    Nat :=
  Nat.add ec59007_1470_1_148 ec59007_1470_1_183

@[reducible] noncomputable def ec59007_1470_1_214 :
    Nat :=
  ec59007_1470_1_3 ec59007_1470_1_213

@[reducible] noncomputable def ec59007_1470_1_215 :
    Nat :=
  Nat.add ec59007_1470_1_192 ec59007_1470_1_124

@[reducible] noncomputable def ec59007_1470_1_216 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_60 (ec59007_1470_1_67 p) (ec59007_1470_1_211 p)

@[reducible] noncomputable def ec59007_1470_1_217 :
    Nat :=
  Nat.add ec59007_1470_1_203 ec59007_1470_1_173

@[reducible] noncomputable def ec59007_1470_1_218 :
    Nat :=
  Nat.add ec59007_1470_1_176 ec59007_1470_1_198

@[reducible] noncomputable def ec59007_1470_1_219 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_65 (ec59007_1470_1_77 p) (ec59007_1470_1_216 p)

@[reducible] noncomputable def ec59007_1470_1_220 :
    Nat :=
  Nat.add ec59007_1470_1_195 ec59007_1470_1_187

@[reducible] noncomputable def ec59007_1470_1_221 :
    Nat :=
  Nat.add ec59007_1470_1_206 ec59007_1470_1_186

@[reducible] noncomputable def ec59007_1470_1_222 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_72 (ec59007_1470_1_34 p) (ec59007_1470_1_219 p)

@[reducible] noncomputable def ec59007_1470_1_223 :
    Nat :=
  Nat.add ec59007_1470_1_207 ec59007_1470_1_196

@[reducible] noncomputable def ec59007_1470_1_224 :
    Nat :=
  Nat.add ec59007_1470_1_204 ec59007_1470_1_212

@[reducible] noncomputable def ec59007_1470_1_225 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_79 (ec59007_1470_1_76 p) (ec59007_1470_1_222 p)

@[reducible] noncomputable def ec59007_1470_1_226 :
    Nat :=
  Nat.add ec59007_1470_1_178 ec59007_1470_1_218

@[reducible] noncomputable def ec59007_1470_1_227 :
    Nat :=
  Nat.add ec59007_1470_1_209 ec59007_1470_1_215

@[reducible] noncomputable def ec59007_1470_1_228 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_82 (ec59007_1470_1_30 p) (ec59007_1470_1_225 p)

@[reducible] noncomputable def ec59007_1470_1_229 :
    Nat :=
  Nat.add ec59007_1470_1_172 ec59007_1470_1_223

@[reducible] noncomputable def ec59007_1470_1_230 :
    Nat :=
  Nat.add ec59007_1470_1_191 ec59007_1470_1_220

@[reducible] noncomputable def ec59007_1470_1_231 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_85 (ec59007_1470_1_78 p) (ec59007_1470_1_228 p)

@[reducible] noncomputable def ec59007_1470_1_232 :
    Nat :=
  Nat.add ec59007_1470_1_201 ec59007_1470_1_221

@[reducible] noncomputable def ec59007_1470_1_233 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_86 (ec59007_1470_1_69 p) (ec59007_1470_1_231 p)

@[reducible] noncomputable def ec59007_1470_1_234 :
    Nat :=
  Nat.add ec59007_1470_1_193 ec59007_1470_1_224

@[reducible] noncomputable def ec59007_1470_1_235 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_88 (ec59007_1470_1_80 p) (ec59007_1470_1_233 p)

@[reducible] noncomputable def ec59007_1470_1_236 :
    Nat :=
  Nat.add ec59007_1470_1_208 ec59007_1470_1_229

@[reducible] noncomputable def ec59007_1470_1_237 :
    Nat :=
  Nat.add ec59007_1470_1_214 ec59007_1470_1_227

@[reducible] noncomputable def ec59007_1470_1_238 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_90) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_90 (ec59007_1470_1_68 p) (ec59007_1470_1_235 p)

@[reducible] noncomputable def ec59007_1470_1_239 :
    Nat :=
  Nat.add ec59007_1470_1_217 ec59007_1470_1_226

@[reducible] noncomputable def ec59007_1470_1_240 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_93) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_93 (ec59007_1470_1_64 p) (ec59007_1470_1_238 p)

@[reducible] noncomputable def ec59007_1470_1_241 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_95) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_95 (ec59007_1470_1_10 p) (ec59007_1470_1_240 p)

@[reducible] noncomputable def ec59007_1470_1_242 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_96 ec59007_1470_1_94 (ec59007_1470_1_241 p)

@[reducible] noncomputable def ec59007_1470_1_243 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) ec59007_1470_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) ec59007_1470_1_97 (ec59007_1470_1_11 p) (ec59007_1470_1_242 p)

@[reducible] noncomputable def ec59007_1470_1_247 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)

@[reducible] noncomputable def ec59007_1470_1_259 :
    Nat :=
  Nat.add ec59007_1470_1_232 ec59007_1470_1_230

@[reducible] noncomputable def ec59007_1470_1_260 :
    Nat :=
  Nat.add ec59007_1470_1_234 ec59007_1470_1_237

@[reducible] noncomputable def ec59007_1470_1_261 :
    Nat :=
  Nat.add ec59007_1470_1_236 ec59007_1470_1_259

@[reducible] noncomputable def ec59007_1470_1_262 :
    Nat :=
  Nat.add ec59007_1470_1_239 ec59007_1470_1_260

@[reducible] noncomputable def ec59007_1512_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_11 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_16 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.ABC.Effective.Params.height p i

@[reducible] noncomputable def ec59007_1512_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_27 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_40 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Cost.threshold (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec59007_1512_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_51 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec59007_1512_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_59 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec59007_1512_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_67 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → Real → Prop :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_16 p i)

@[reducible] noncomputable def ec59007_1512_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1512_1_5

@[reducible] noncomputable def ec59007_1512_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_1512_1_47

@[reducible] noncomputable def ec59007_1512_1_73 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec59007_1512_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec59007_1512_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec59007_1512_1_34

@[reducible] noncomputable def ec59007_1512_1_77 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_1512_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_1512_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec59007_1512_1_9

@[reducible] noncomputable def ec59007_1512_1_78 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_36 (OAI.NumberTheory.ABC.Effective.Params.q p)

@[reducible] noncomputable def ec59007_1512_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_7

@[reducible] noncomputable def ec59007_1512_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_1512_1_19

@[reducible] noncomputable def ec59007_1512_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec59007_1512_1_45

@[reducible] noncomputable def ec59007_1512_1_83 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)

@[reducible] noncomputable def ec59007_1512_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_6

@[reducible] noncomputable def ec59007_1512_1_85 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_36 (OAI.NumberTheory.ABC.Effective.Params.T p)

@[reducible] noncomputable def ec59007_1512_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1512_1_20

@[reducible] noncomputable def ec59007_1512_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_1512_1_37

@[reducible] noncomputable def ec59007_1512_1_90 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec59007_1512_1_0 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec59007_1512_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec59007_1512_1_0

@[reducible] noncomputable def ec59007_1512_1_91 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_36 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec59007_1512_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec59007_1512_1_0

@[reducible] noncomputable def ec59007_1512_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_1512_1_9

@[reducible] noncomputable def ec59007_1512_1_94 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1512_1_5 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1512_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec59007_1512_1_5

@[reducible] noncomputable def ec59007_1512_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_1512_1_42

@[reducible] noncomputable def ec59007_1512_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec59007_1512_1_18

@[reducible] noncomputable def ec59007_1512_1_99 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_16 p i)

@[reducible] noncomputable def ec59007_1512_1_103 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_36 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec59007_1512_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_14

@[reducible] noncomputable def ec59007_1512_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_2

@[reducible] noncomputable def ec59007_1512_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec59007_1512_1_34

@[reducible] noncomputable def ec59007_1512_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_10

@[reducible] noncomputable def ec59007_1512_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_1512_1_25

@[reducible] noncomputable def ec59007_1512_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec59007_1512_1_29

@[reducible] noncomputable def ec59007_1512_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec59007_1512_1_48

@[reducible] noncomputable def ec59007_1512_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_35

@[reducible] noncomputable def ec59007_1512_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec59007_1512_1_15

@[reducible] noncomputable def ec59007_1512_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_81

@[reducible] noncomputable def ec59007_1512_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_113

@[reducible] noncomputable def ec59007_1512_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec59007_1512_1_52

@[reducible] noncomputable def ec59007_1512_1_121 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_106

@[reducible] noncomputable def ec59007_1512_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1512_1_61

@[reducible] noncomputable def ec59007_1512_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_92

@[reducible] noncomputable def ec59007_1512_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1512_1_54

@[reducible] noncomputable def ec59007_1512_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1512_1_61

@[reducible] noncomputable def ec59007_1512_1_126 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_83 p)

@[reducible] noncomputable def ec59007_1512_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec59007_1512_1_66

@[reducible] noncomputable def ec59007_1512_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_98

@[reducible] noncomputable def ec59007_1512_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_98

@[reducible] noncomputable def ec59007_1512_1_130 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1512_1_59 p)

@[reducible] noncomputable def ec59007_1512_1_131 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec59007_1512_1_59 p)

@[reducible] noncomputable def ec59007_1512_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_111

@[reducible] noncomputable def ec59007_1512_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_81

@[reducible] noncomputable def ec59007_1512_1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_111

@[reducible] noncomputable def ec59007_1512_1_136 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_92

@[reducible] noncomputable def ec59007_1512_1_137 :
    Nat → Real :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_57 c)

@[reducible] noncomputable def ec59007_1512_1_138 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec59007_1512_1_59 p)

@[reducible] noncomputable def ec59007_1512_1_139 :
    Nat → Real :=
  fun (r : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_56 r)

@[reducible] noncomputable def ec59007_1512_1_140 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1512_1_51 p)

@[reducible] noncomputable def ec59007_1512_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_106

@[reducible] noncomputable def ec59007_1512_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_113

@[reducible] noncomputable def ec59007_1512_1_143 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_1512_1_59 p)

@[reducible] noncomputable def ec59007_1512_1_144 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_68 d)

@[reducible] noncomputable def ec59007_1512_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_1512_1_88

@[reducible] noncomputable def ec59007_1512_1_148 :
    Nat :=
  ec59007_1512_1_123 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_150 :
    Nat :=
  ec59007_1512_1_135 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_84

@[reducible] noncomputable def ec59007_1512_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_1512_1_97

@[reducible] noncomputable def ec59007_1512_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_1512_1_93

@[reducible] noncomputable def ec59007_1512_1_155 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)

@[reducible] noncomputable def ec59007_1512_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1512_1_70

@[reducible] noncomputable def ec59007_1512_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_107

@[reducible] noncomputable def ec59007_1512_1_158 :
    Nat :=
  ec59007_1512_1_118 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_79

@[reducible] noncomputable def ec59007_1512_1_160 :
    Nat :=
  ec59007_1512_1_129 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_161 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_85 p)

@[reducible] noncomputable def ec59007_1512_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_112

@[reducible] noncomputable def ec59007_1512_1_163 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)

@[reducible] noncomputable def ec59007_1512_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_1512_1_80

@[reducible] noncomputable def ec59007_1512_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec59007_1512_1_92 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92

@[reducible] noncomputable def ec59007_1512_1_168 :
    Nat :=
  ec59007_1512_1_136 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec59007_1512_1_110

@[reducible] noncomputable def ec59007_1512_1_170 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_1512_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_1512_1_93) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec59007_1512_1_93

@[reducible] noncomputable def ec59007_1512_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_104

@[reducible] noncomputable def ec59007_1512_1_172 :
    Nat :=
  ec59007_1512_1_141 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_173 :
    Nat :=
  ec59007_1512_1_134 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_1512_1_108

@[reducible] noncomputable def ec59007_1512_1_176 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_78 p)

@[reducible] noncomputable def ec59007_1512_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1512_1_86

@[reducible] noncomputable def ec59007_1512_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_1512_1_71

@[reducible] noncomputable def ec59007_1512_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_105

@[reducible] noncomputable def ec59007_1512_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec59007_1512_1_106

@[reducible] noncomputable def ec59007_1512_1_185 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_144 d)

@[reducible] noncomputable def ec59007_1512_1_190 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_1512_1_133

@[reducible] noncomputable def ec59007_1512_1_191 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_1512_1_133

@[reducible] noncomputable def ec59007_1512_1_198 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec59007_1512_1_16 p i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec59007_1512_1_214 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec59007_1512_1_163 p)

@[reducible] noncomputable def ec59007_1512_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_183

@[reducible] noncomputable def ec59007_1512_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_159

@[reducible] noncomputable def ec59007_1512_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_162

@[reducible] noncomputable def ec59007_1512_1_220 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1512_1_155 p)

@[reducible] noncomputable def ec59007_1512_1_223 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1512_1_155 p)

@[reducible] noncomputable def ec59007_1512_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_1512_1_152

@[reducible] noncomputable def ec59007_1512_1_240 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_1512_1_155 p)

@[reducible] noncomputable def ec59007_1512_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_151

@[reducible] noncomputable def ec59007_1512_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_1512_1_153 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1512_1_153

@[reducible] noncomputable def ec59007_1512_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_157

@[reducible] noncomputable def ec59007_1512_1_250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_1512_1_182

@[reducible] noncomputable def ec59007_1512_1_257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1512_1_156 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1512_1_156

@[reducible] noncomputable def ec59007_1512_1_262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_171

@[reducible] noncomputable def ec59007_1512_1_263 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_1512_1_163 p)

@[reducible] noncomputable def ec59007_1512_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec59007_1512_1_169

@[reducible] noncomputable def ec59007_1512_1_269 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_236

@[reducible] noncomputable def ec59007_1512_1_270 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_236

@[reducible] noncomputable def ec59007_1512_1_272 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_149 (ec59007_1512_1_40 p)

@[reducible] noncomputable def ec59007_1512_1_273 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_268

@[reducible] noncomputable def ec59007_1512_1_274 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_268

@[reducible] noncomputable def ec59007_1512_1_276 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (d : Nat) ↦ ec59007_1512_1_27 (ec59007_1512_1_144 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec59007_1512_1_281 :
    Nat :=
  ec59007_1512_1_273 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_283 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec59007_1512_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec59007_1512_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1170992241963728331716312917856523388480))

@[reducible] noncomputable def ec59007_1512_1_293 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec59007_1512_1_294 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 220254291792556280439161536971628871680))

@[reducible] noncomputable def ec59007_1512_1_299 :
    Nat :=
  ec59007_1512_1_270 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_300 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec59007_1512_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec59007_1512_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_243

@[reducible] noncomputable def ec59007_1512_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec59007_1512_1_27 ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec59007_1512_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_262

@[reducible] noncomputable def ec59007_1512_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1169407678713443044964184332221820436480))

@[reducible] noncomputable def ec59007_1512_1_312 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_217

@[reducible] noncomputable def ec59007_1512_1_315 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960))

@[reducible] noncomputable def ec59007_1512_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_215

@[reducible] noncomputable def ec59007_1512_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_219

@[reducible] noncomputable def ec59007_1512_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1169407678713443044964184332221925294080))

@[reducible] noncomputable def ec59007_1512_1_323 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (d : Nat) ↦ ec59007_1512_1_11 (ec59007_1512_1_144 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec59007_1512_1_324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec59007_1512_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_247

@[reducible] noncomputable def ec59007_1512_1_327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec59007_1512_1_331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

@[reducible] noncomputable def ec59007_1512_1_332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1170992241963728331716312917856470963480))

@[reducible] noncomputable def ec59007_1512_1_335 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_303

@[reducible] noncomputable def ec59007_1512_1_339 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_303

@[reducible] noncomputable def ec59007_1512_1_347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_325

@[reducible] noncomputable def ec59007_1512_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_312

@[reducible] noncomputable def ec59007_1512_1_359 :
    Nat :=
  Nat.mul (nat_lit 20493) ec59007_1512_1_299

@[reducible] noncomputable def ec59007_1512_1_370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_319

@[reducible] noncomputable def ec59007_1512_1_371 :
    Nat :=
  ec59007_1512_1_269 ec59007_1512_1_42

@[reducible] noncomputable def ec59007_1512_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_318

@[reducible] noncomputable def ec59007_1512_1_380 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_308

@[reducible] noncomputable def ec59007_1512_1_382 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_312 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_312) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_312

@[reducible] noncomputable def ec59007_1512_1_385 :
    Nat :=
  ec59007_1512_1_274 ec59007_1512_1_29

@[reducible] noncomputable def ec59007_1512_1_393 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_341 (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec59007_1512_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_351

@[reducible] noncomputable def ec59007_1512_1_405 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_380

@[reducible] noncomputable def ec59007_1512_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_378

@[reducible] noncomputable def ec59007_1512_1_407 :
    Nat :=
  ec59007_1512_1_270 ec59007_1512_1_97

@[reducible] noncomputable def ec59007_1512_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_370

@[reducible] noncomputable def ec59007_1512_1_409 :
    Nat :=
  ec59007_1512_1_339 ec59007_1512_1_6

@[reducible] noncomputable def ec59007_1512_1_410 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_351 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_351) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_351

@[reducible] noncomputable def ec59007_1512_1_414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_347

@[reducible] noncomputable def ec59007_1512_1_416 :
    Nat :=
  ec59007_1512_1_274 ec59007_1512_1_110

@[reducible] noncomputable def ec59007_1512_1_423 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) ↦ ec59007_1512_1_272 p (ec59007_1512_1_137 c)

@[reducible] noncomputable def ec59007_1512_1_424 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_272 p (ec59007_1512_1_144 d)

@[reducible] noncomputable def ec59007_1512_1_431 :
    Nat :=
  ec59007_1512_1_274 ec59007_1512_1_169

@[reducible] noncomputable def ec59007_1512_1_433 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_406

@[reducible] noncomputable def ec59007_1512_1_434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_397

@[reducible] noncomputable def ec59007_1512_1_435 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_341 (ec59007_1512_1_103 p)

@[reducible] noncomputable def ec59007_1512_1_437 :
    Nat :=
  ec59007_1512_1_269 ec59007_1512_1_152

@[reducible] noncomputable def ec59007_1512_1_439 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_397 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_397) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_397

@[reducible] noncomputable def ec59007_1512_1_440 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_1512_1_407

@[reducible] noncomputable def ec59007_1512_1_442 :
    Nat :=
  ec59007_1512_1_273 ec59007_1512_1_169

@[reducible] noncomputable def ec59007_1512_1_443 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_341 (ec59007_1512_1_91 p)

@[reducible] noncomputable def ec59007_1512_1_444 :
    Nat :=
  ec59007_1512_1_270 ec59007_1512_1_152

@[reducible] noncomputable def ec59007_1512_1_445 :
    Nat :=
  ec59007_1512_1_335 ec59007_1512_1_84

@[reducible] noncomputable def ec59007_1512_1_446 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_405

@[reducible] noncomputable def ec59007_1512_1_447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_408

@[reducible] noncomputable def ec59007_1512_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_414

@[reducible] noncomputable def ec59007_1512_1_449 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec59007_1512_1_423 p c)

@[reducible] noncomputable def ec59007_1512_1_452 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_423 p c)

@[reducible] noncomputable def ec59007_1512_1_453 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_424 p d)

@[reducible] noncomputable def ec59007_1512_1_454 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec59007_1512_1_424 p d)

@[reducible] noncomputable def ec59007_1512_1_457 :
    Nat :=
  Nat.mul (nat_lit 4) ec59007_1512_1_442

@[reducible] noncomputable def ec59007_1512_1_459 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_341 (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114

@[reducible] noncomputable def ec59007_1512_1_461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_433

@[reducible] noncomputable def ec59007_1512_1_462 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_393 p ec59007_1512_1_72

@[reducible] noncomputable def ec59007_1512_1_463 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_434 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_434) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_434

@[reducible] noncomputable def ec59007_1512_1_464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_447

@[reducible] noncomputable def ec59007_1512_1_465 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_434

@[reducible] noncomputable def ec59007_1512_1_467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_446

@[reducible] noncomputable def ec59007_1512_1_469 :
    Nat :=
  ec59007_1512_1_339 ec59007_1512_1_151

@[reducible] noncomputable def ec59007_1512_1_471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_448

@[reducible] noncomputable def ec59007_1512_1_472 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_393 p ec59007_1512_1_102

@[reducible] noncomputable def ec59007_1512_1_473 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_393 p ec59007_1512_1_109

@[reducible] noncomputable def ec59007_1512_1_475 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_393 p ec59007_1512_1_100

@[reducible] noncomputable def ec59007_1512_1_477 :
    Nat :=
  Nat.mul (nat_lit 1280) ec59007_1512_1_437

@[reducible] noncomputable def ec59007_1512_1_478 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_1512_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_1512_1_42 ec59007_1512_1_54 ec59007_1512_1_284

@[reducible] noncomputable def ec59007_1512_1_481 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1512_1_5) :=
  ec59007_1512_1_94 ec59007_1512_1_54 ec59007_1512_1_324

@[reducible] noncomputable def ec59007_1512_1_482 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_1512_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec59007_1512_1_25 ec59007_1512_1_52 ec59007_1512_1_283

@[reducible] noncomputable def ec59007_1512_1_483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_471

@[reducible] noncomputable def ec59007_1512_1_484 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_472 p)

@[reducible] noncomputable def ec59007_1512_1_486 :
    Nat :=
  ec59007_1512_1_335 ec59007_1512_1_243

@[reducible] noncomputable def ec59007_1512_1_487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_464

@[reducible] noncomputable def ec59007_1512_1_488 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec59007_1512_1_489 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_465

@[reducible] noncomputable def ec59007_1512_1_490 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_475 p)

@[reducible] noncomputable def ec59007_1512_1_492 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_465 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_465) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_465

@[reducible] noncomputable def ec59007_1512_1_493 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_459 p)

@[reducible] noncomputable def ec59007_1512_1_494 :
    Nat :=
  ec59007_1512_1_339 ec59007_1512_1_243

@[reducible] noncomputable def ec59007_1512_1_495 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_462 p)

@[reducible] noncomputable def ec59007_1512_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_467

@[reducible] noncomputable def ec59007_1512_1_497 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_473 p)

@[reducible] noncomputable def ec59007_1512_1_498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_461

@[reducible] noncomputable def ec59007_1512_1_500 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_435 p ec59007_1512_1_114

@[reducible] noncomputable def ec59007_1512_1_501 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_443 p ec59007_1512_1_96

@[reducible] noncomputable def ec59007_1512_1_502 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_435 p ec59007_1512_1_102

@[reducible] noncomputable def ec59007_1512_1_503 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_443 p ec59007_1512_1_115

@[reducible] noncomputable def ec59007_1512_1_504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_489

@[reducible] noncomputable def ec59007_1512_1_507 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1512_1_5) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_94 (ec59007_1512_1_155 p) ec59007_1512_1_324

@[reducible] noncomputable def ec59007_1512_1_510 :
    Nat :=
  Nat.mul (nat_lit 4) ec59007_1512_1_486

@[reducible] noncomputable def ec59007_1512_1_511 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_1512_1_488

@[reducible] noncomputable def ec59007_1512_1_512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_487

@[reducible] noncomputable def ec59007_1512_1_515 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec59007_1512_1_501 p)

@[reducible] noncomputable def ec59007_1512_1_516 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_1512_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_1512_1_9) :=
  fun (r : Nat) ↦ ec59007_1512_1_77 (ec59007_1512_1_451 r)

@[reducible] noncomputable def ec59007_1512_1_518 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_496

@[reducible] noncomputable def ec59007_1512_1_520 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_483

@[reducible] noncomputable def ec59007_1512_1_521 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec59007_1512_1_502 p)

@[reducible] noncomputable def ec59007_1512_1_522 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_498

@[reducible] noncomputable def ec59007_1512_1_528 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_1512_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_1512_1_47 ec59007_1512_1_191 ec59007_1512_1_315

@[reducible] noncomputable def ec59007_1512_1_529 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_502 p)

@[reducible] noncomputable def ec59007_1512_1_531 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_501 p)

@[reducible] noncomputable def ec59007_1512_1_532 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_503 p)

@[reducible] noncomputable def ec59007_1512_1_533 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_500 p)

@[reducible] noncomputable def ec59007_1512_1_535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_504

@[reducible] noncomputable def ec59007_1512_1_537 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_504 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_504) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_504

@[reducible] noncomputable def ec59007_1512_1_538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_522

@[reducible] noncomputable def ec59007_1512_1_540 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_533 p)

@[reducible] noncomputable def ec59007_1512_1_543 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_515 p)

@[reducible] noncomputable def ec59007_1512_1_544 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_512

@[reducible] noncomputable def ec59007_1512_1_545 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Inv.inv Real Real.instInv (ec59007_1512_1_500 p)

@[reducible] noncomputable def ec59007_1512_1_547 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_521 p)

@[reducible] noncomputable def ec59007_1512_1_553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_518

@[reducible] noncomputable def ec59007_1512_1_554 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_520

@[reducible] noncomputable def ec59007_1512_1_555 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec59007_1512_1_493 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec59007_1512_1_556 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_11 (ec59007_1512_1_497 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec59007_1512_1_557 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1512_1_529 p)

@[reducible] noncomputable def ec59007_1512_1_560 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec59007_1512_1_529 p)

@[reducible] noncomputable def ec59007_1512_1_561 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (ec59007_1512_1_495 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec59007_1512_1_562 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1512_1_531 p)

@[reducible] noncomputable def ec59007_1512_1_564 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_553

@[reducible] noncomputable def ec59007_1512_1_569 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_538

@[reducible] noncomputable def ec59007_1512_1_570 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_544

@[reducible] noncomputable def ec59007_1512_1_571 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_535

@[reducible] noncomputable def ec59007_1512_1_572 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_554

@[reducible] noncomputable def ec59007_1512_1_573 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_535 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_535) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_535

@[reducible] noncomputable def ec59007_1512_1_574 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_545 p)

@[reducible] noncomputable def ec59007_1512_1_581 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ ec59007_1512_1_272 p (ec59007_1512_1_451 r)

@[reducible] noncomputable def ec59007_1512_1_582 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_161 p) (ec59007_1512_1_490 p)

@[reducible] noncomputable def ec59007_1512_1_583 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_564

@[reducible] noncomputable def ec59007_1512_1_586 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_570

@[reducible] noncomputable def ec59007_1512_1_587 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_149 (ec59007_1512_1_503 p)

@[reducible] noncomputable def ec59007_1512_1_588 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_569

@[reducible] noncomputable def ec59007_1512_1_589 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_572

@[reducible] noncomputable def ec59007_1512_1_590 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_571 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_571) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_571

@[reducible] noncomputable def ec59007_1512_1_591 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec59007_1512_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_90 (ec59007_1512_1_424 p d) (ec59007_1512_1_198 p i)

@[reducible] noncomputable def ec59007_1512_1_595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_571

@[reducible] noncomputable def ec59007_1512_1_596 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec59007_1512_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_90 (ec59007_1512_1_423 p c) (ec59007_1512_1_198 p i)

@[reducible] noncomputable def ec59007_1512_1_601 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec59007_1512_1_581 p r)

@[reducible] noncomputable def ec59007_1512_1_603 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_589

@[reducible] noncomputable def ec59007_1512_1_604 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_586

@[reducible] noncomputable def ec59007_1512_1_605 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_595 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_595) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_595

@[reducible] noncomputable def ec59007_1512_1_606 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_583

@[reducible] noncomputable def ec59007_1512_1_607 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_501 p) ec59007_1512_1_190

@[reducible] noncomputable def ec59007_1512_1_608 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_502 p) ec59007_1512_1_190

@[reducible] noncomputable def ec59007_1512_1_610 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_1512_1_97) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_1512_1_97 ec59007_1512_1_61 ec59007_1512_1_478

@[reducible] noncomputable def ec59007_1512_1_611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec59007_1512_1_108) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec59007_1512_1_108 ec59007_1512_1_66 ec59007_1512_1_482

@[reducible] noncomputable def ec59007_1512_1_613 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_588

@[reducible] noncomputable def ec59007_1512_1_615 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_595

@[reducible] noncomputable def ec59007_1512_1_616 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_149 (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)

@[reducible] noncomputable def ec59007_1512_1_620 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_602 r c)

@[reducible] noncomputable def ec59007_1512_1_623 :
    Nat :=
  Nat.add ec59007_1512_1_457 ec59007_1512_1_385

@[reducible] noncomputable def ec59007_1512_1_624 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_615

@[reducible] noncomputable def ec59007_1512_1_625 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_603

@[reducible] noncomputable def ec59007_1512_1_626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_606

@[reducible] noncomputable def ec59007_1512_1_627 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_616 p)

@[reducible] noncomputable def ec59007_1512_1_628 :
    Nat :=
  Nat.add ec59007_1512_1_359 ec59007_1512_1_477

@[reducible] noncomputable def ec59007_1512_1_629 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_604

@[reducible] noncomputable def ec59007_1512_1_630 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_613

@[reducible] noncomputable def ec59007_1512_1_632 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_615 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_615) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_615

@[reducible] noncomputable def ec59007_1512_1_633 :
    Nat :=
  Nat.add ec59007_1512_1_416 ec59007_1512_1_431

@[reducible] noncomputable def ec59007_1512_1_636 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_1512_1_9) :=
  fun (r : Nat) ↦ ec59007_1512_1_516 r ec59007_1512_1_306

@[reducible] noncomputable def ec59007_1512_1_638 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_630

@[reducible] noncomputable def ec59007_1512_1_639 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec59007_1512_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_73 (ec59007_1512_1_59 p) (ec59007_1512_1_556 p)

@[reducible] noncomputable def ec59007_1512_1_640 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec59007_1512_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec59007_1512_1_45 (ec59007_1512_1_59 p) (ec59007_1512_1_561 p)

@[reducible] noncomputable def ec59007_1512_1_641 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_626

@[reducible] noncomputable def ec59007_1512_1_642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_629

@[reducible] noncomputable def ec59007_1512_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_625

@[reducible] noncomputable def ec59007_1512_1_644 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (r c : Nat) ↦ ec59007_1512_1_27 (ec59007_1512_1_602 r c) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec59007_1512_1_647 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec59007_1512_1_18) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec59007_1512_1_18 (ec59007_1512_1_51 p) (ec59007_1512_1_555 p)

@[reducible] noncomputable def ec59007_1512_1_649 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_587 p ec59007_1512_1_133

@[reducible] noncomputable def ec59007_1512_1_650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_624

@[reducible] noncomputable def ec59007_1512_1_651 :
    Nat :=
  Nat.add ec59007_1512_1_440 ec59007_1512_1_444

@[reducible] noncomputable def ec59007_1512_1_653 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_624 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_624) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_624

@[reducible] noncomputable def ec59007_1512_1_658 :
    Nat :=
  ec59007_1512_1_3 ec59007_1512_1_628

@[reducible] noncomputable def ec59007_1512_1_661 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_166 (ec59007_1512_1_591 p d i)

@[reducible] noncomputable def ec59007_1512_1_662 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_166 (ec59007_1512_1_596 p c i)

@[reducible] noncomputable def ec59007_1512_1_666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_638

@[reducible] noncomputable def ec59007_1512_1_667 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec59007_1512_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec59007_1512_1_48 ec59007_1512_1_488 ec59007_1512_1_301

@[reducible] noncomputable def ec59007_1512_1_668 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_643

@[reducible] noncomputable def ec59007_1512_1_669 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_650

@[reducible] noncomputable def ec59007_1512_1_670 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_641

@[reducible] noncomputable def ec59007_1512_1_672 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_1512_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec59007_1512_1_37 ec59007_1512_1_488 ec59007_1512_1_293

@[reducible] noncomputable def ec59007_1512_1_673 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_650 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_650) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_650

@[reducible] noncomputable def ec59007_1512_1_674 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_642

@[reducible] noncomputable def ec59007_1512_1_675 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1512_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec59007_1512_1_20 ec59007_1512_1_488 ec59007_1512_1_300

@[reducible] noncomputable def ec59007_1512_1_677 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_126 p (ec59007_1512_1_620 r c)

@[reducible] noncomputable def ec59007_1512_1_678 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_149 ec59007_1512_1_133 (ec59007_1512_1_545 p)

@[reducible] noncomputable def ec59007_1512_1_679 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_1512_1_665

@[reducible] noncomputable def ec59007_1512_1_682 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_666

@[reducible] noncomputable def ec59007_1512_1_683 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_670

@[reducible] noncomputable def ec59007_1512_1_684 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_674

@[reducible] noncomputable def ec59007_1512_1_685 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_668

@[reducible] noncomputable def ec59007_1512_1_686 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_669

@[reducible] noncomputable def ec59007_1512_1_687 :
    Nat :=
  Nat.add ec59007_1512_1_510 ec59007_1512_1_409

@[reducible] noncomputable def ec59007_1512_1_688 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_669 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_669) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_669

@[reducible] noncomputable def ec59007_1512_1_690 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_10) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_10 (ec59007_1512_1_532 p) ec59007_1512_1_311

@[reducible] noncomputable def ec59007_1512_1_695 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611

@[reducible] noncomputable def ec59007_1512_1_696 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_14 (ec59007_1512_1_532 p) ec59007_1512_1_332

@[reducible] noncomputable def ec59007_1512_1_697 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_1512_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec59007_1512_1_19 (ec59007_1512_1_529 p) ec59007_1512_1_331

@[reducible] noncomputable def ec59007_1512_1_698 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_35 (ec59007_1512_1_532 p) ec59007_1512_1_320

@[reducible] noncomputable def ec59007_1512_1_700 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_272 p (ec59007_1512_1_602 r c)

@[reducible] noncomputable def ec59007_1512_1_701 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_7 (ec59007_1512_1_532 p) ec59007_1512_1_294

@[reducible] noncomputable def ec59007_1512_1_702 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_2) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_2 (ec59007_1512_1_532 p) ec59007_1512_1_286

@[reducible] noncomputable def ec59007_1512_1_703 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_686

@[reducible] noncomputable def ec59007_1512_1_704 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_684

@[reducible] noncomputable def ec59007_1512_1_705 :
    Nat :=
  Nat.add ec59007_1512_1_469 ec59007_1512_1_494

@[reducible] noncomputable def ec59007_1512_1_706 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_682

@[reducible] noncomputable def ec59007_1512_1_707 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_686 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_686) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_686

@[reducible] noncomputable def ec59007_1512_1_708 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_683

@[reducible] noncomputable def ec59007_1512_1_710 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_685

@[reducible] noncomputable def ec59007_1512_1_715 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec59007_1512_1_700 p r c)

@[reducible] noncomputable def ec59007_1512_1_719 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec59007_1512_1_98 (ec59007_1512_1_647 p)

@[reducible] noncomputable def ec59007_1512_1_720 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p)

@[reducible] noncomputable def ec59007_1512_1_721 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_700 p r c)

@[reducible] noncomputable def ec59007_1512_1_727 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec59007_1512_1_81 (ec59007_1512_1_640 p)

@[reducible] noncomputable def ec59007_1512_1_729 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_706

@[reducible] noncomputable def ec59007_1512_1_730 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_710

@[reducible] noncomputable def ec59007_1512_1_731 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_703 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_703) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_703

@[reducible] noncomputable def ec59007_1512_1_732 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_708

@[reducible] noncomputable def ec59007_1512_1_733 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_703

@[reducible] noncomputable def ec59007_1512_1_734 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_704

@[reducible] noncomputable def ec59007_1512_1_735 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec59007_1512_1_152) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec59007_1512_1_152 ec59007_1512_1_52 ec59007_1512_1_610

@[reducible] noncomputable def ec59007_1512_1_740 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_1512_1_111 ec59007_1512_1_667

@[reducible] noncomputable def ec59007_1512_1_743 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_581 p r) (ec59007_1512_1_423 p c)

@[reducible] noncomputable def ec59007_1512_1_744 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_734

@[reducible] noncomputable def ec59007_1512_1_745 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1512_1_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1512_1_70) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec59007_1512_1_70 ec59007_1512_1_679

@[reducible] noncomputable def ec59007_1512_1_747 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_730

@[reducible] noncomputable def ec59007_1512_1_748 :
    Nat :=
  Nat.add ec59007_1512_1_281 ec59007_1512_1_633

@[reducible] noncomputable def ec59007_1512_1_749 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_729

@[reducible] noncomputable def ec59007_1512_1_750 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_733 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_733) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_733

@[reducible] noncomputable def ec59007_1512_1_752 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_732

@[reducible] noncomputable def ec59007_1512_1_753 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_733

@[reducible] noncomputable def ec59007_1512_1_754 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec59007_1512_1_34) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_73 (ec59007_1512_1_602 r c) (ec59007_1512_1_323 d)

@[reducible] noncomputable def ec59007_1512_1_755 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_1512_1_9) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_77 (ec59007_1512_1_602 r c) (ec59007_1512_1_276 d)

@[reducible] noncomputable def ec59007_1512_1_756 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_1512_1_93) :=
  fun (r : Nat) ↦ ec59007_1512_1_170 (ec59007_1512_1_139 r) (ec59007_1512_1_636 r)

@[reducible] noncomputable def ec59007_1512_1_758 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_749

@[reducible] noncomputable def ec59007_1512_1_759 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_747

@[reducible] noncomputable def ec59007_1512_1_760 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_752

@[reducible] noncomputable def ec59007_1512_1_761 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_753

@[reducible] noncomputable def ec59007_1512_1_762 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_744

@[reducible] noncomputable def ec59007_1512_1_763 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec59007_1512_1_88) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec59007_1512_1_88 ec59007_1512_1_66 ec59007_1512_1_672

@[reducible] noncomputable def ec59007_1512_1_764 :
    Nat :=
  ec59007_1512_1_46 ec59007_1512_1_748

@[reducible] noncomputable def ec59007_1512_1_765 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec59007_1512_1_86) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec59007_1512_1_86 ec59007_1512_1_61 ec59007_1512_1_675

@[reducible] noncomputable def ec59007_1512_1_766 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_489 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_489) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_489 (ec59007_1512_1_543 p)

@[reducible] noncomputable def ec59007_1512_1_767 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_761

@[reducible] noncomputable def ec59007_1512_1_768 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_759

@[reducible] noncomputable def ec59007_1512_1_769 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_760

@[reducible] noncomputable def ec59007_1512_1_770 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_761 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_761) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_761

@[reducible] noncomputable def ec59007_1512_1_771 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_762

@[reducible] noncomputable def ec59007_1512_1_772 :
    Nat :=
  Nat.add ec59007_1512_1_651 ec59007_1512_1_371

@[reducible] noncomputable def ec59007_1512_1_773 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_758

@[reducible] noncomputable def ec59007_1512_1_776 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_767

@[reducible] noncomputable def ec59007_1512_1_777 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_767 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_767) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_767

@[reducible] noncomputable def ec59007_1512_1_778 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_149 (ec59007_1512_1_678 p) ec59007_1512_1_133

@[reducible] noncomputable def ec59007_1512_1_779 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_771

@[reducible] noncomputable def ec59007_1512_1_782 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_768

@[reducible] noncomputable def ec59007_1512_1_783 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_773

@[reducible] noncomputable def ec59007_1512_1_784 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_769

@[reducible] noncomputable def ec59007_1512_1_785 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_753 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_753) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_753 (ec59007_1512_1_83 p)

@[reducible] noncomputable def ec59007_1512_1_786 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_1512_1_71) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_1512_1_71 ec59007_1512_1_488 ec59007_1512_1_528

@[reducible] noncomputable def ec59007_1512_1_787 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_532 p) (ec59007_1512_1_574 p)

@[reducible] noncomputable def ec59007_1512_1_788 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec59007_1512_1_772

@[reducible] noncomputable def ec59007_1512_1_789 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec59007_1512_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec59007_1512_1_15 ec59007_1512_1_665 ec59007_1512_1_327

@[reducible] noncomputable def ec59007_1512_1_790 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_272 p (ec59007_1512_1_725 r c d)

@[reducible] noncomputable def ec59007_1512_1_793 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_779

@[reducible] noncomputable def ec59007_1512_1_794 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_783

@[reducible] noncomputable def ec59007_1512_1_795 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_782

@[reducible] noncomputable def ec59007_1512_1_796 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_776 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_776) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_776

@[reducible] noncomputable def ec59007_1512_1_797 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_776

@[reducible] noncomputable def ec59007_1512_1_799 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_784

@[reducible] noncomputable def ec59007_1512_1_802 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_790 p r c d)

@[reducible] noncomputable def ec59007_1512_1_803 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec59007_1512_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec59007_1512_1_80 (ec59007_1512_1_155 p) (ec59007_1512_1_697 p)

@[reducible] noncomputable def ec59007_1512_1_804 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1512_1_790 p r c d)

@[reducible] noncomputable def ec59007_1512_1_805 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_587 p (ec59007_1512_1_545 p)

@[reducible] noncomputable def ec59007_1512_1_807 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_795

@[reducible] noncomputable def ec59007_1512_1_808 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735

@[reducible] noncomputable def ec59007_1512_1_810 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_793

@[reducible] noncomputable def ec59007_1512_1_811 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_797

@[reducible] noncomputable def ec59007_1512_1_813 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_799

@[reducible] noncomputable def ec59007_1512_1_815 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_794

@[reducible] noncomputable def ec59007_1512_1_816 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_797 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_797) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_797

@[reducible] noncomputable def ec59007_1512_1_818 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811

@[reducible] noncomputable def ec59007_1512_1_819 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811

@[reducible] noncomputable def ec59007_1512_1_820 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r : Nat) ↦ ec59007_1512_1_246 (ec59007_1512_1_756 r)

@[reducible] noncomputable def ec59007_1512_1_822 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_805 p)

@[reducible] noncomputable def ec59007_1512_1_833 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) (nat_lit 1) (ec59007_1512_1_790 p r c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56))

@[reducible] noncomputable def ec59007_1512_1_835 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) (ec59007_1512_1_790 p r c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

@[reducible] noncomputable def ec59007_1512_1_837 :
    Nat :=
  ec59007_1512_1_818 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_838 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763

@[reducible] noncomputable def ec59007_1512_1_840 :
    Nat :=
  ec59007_1512_1_819 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_841 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_807

@[reducible] noncomputable def ec59007_1512_1_842 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_700 p r c) (ec59007_1512_1_424 p d)

@[reducible] noncomputable def ec59007_1512_1_843 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_815

@[reducible] noncomputable def ec59007_1512_1_847 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_810

@[reducible] noncomputable def ec59007_1512_1_849 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811

@[reducible] noncomputable def ec59007_1512_1_850 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765

@[reducible] noncomputable def ec59007_1512_1_852 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_813

@[reducible] noncomputable def ec59007_1512_1_855 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849

@[reducible] noncomputable def ec59007_1512_1_856 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849

@[reducible] noncomputable def ec59007_1512_1_860 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_1512_1_9) :=
  fun (r c : Nat) ↦ ec59007_1512_1_516 r (ec59007_1512_1_644 r c)

@[reducible] noncomputable def ec59007_1512_1_862 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_7

@[reducible] noncomputable def ec59007_1512_1_864 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789

@[reducible] noncomputable def ec59007_1512_1_865 :
    Nat :=
  ec59007_1512_1_856 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_866 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_841

@[reducible] noncomputable def ec59007_1512_1_867 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_1512_1_840

@[reducible] noncomputable def ec59007_1512_1_868 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_1512_1_840

@[reducible] noncomputable def ec59007_1512_1_869 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_1512_1_837

@[reducible] noncomputable def ec59007_1512_1_870 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_7

@[reducible] noncomputable def ec59007_1512_1_872 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_843

@[reducible] noncomputable def ec59007_1512_1_874 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_852

@[reducible] noncomputable def ec59007_1512_1_875 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_840

@[reducible] noncomputable def ec59007_1512_1_876 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_847

@[reducible] noncomputable def ec59007_1512_1_877 :
    Nat :=
  ec59007_1512_1_855 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_878 :
    Nat :=
  Nat.add ec59007_1512_1_445 ec59007_1512_1_705

@[reducible] noncomputable def ec59007_1512_1_879 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_866

@[reducible] noncomputable def ec59007_1512_1_880 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_7

@[reducible] noncomputable def ec59007_1512_1_881 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_1512_1_877

@[reducible] noncomputable def ec59007_1512_1_882 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_876

@[reducible] noncomputable def ec59007_1512_1_883 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_1512_1_865

@[reducible] noncomputable def ec59007_1512_1_884 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_1512_1_865

@[reducible] noncomputable def ec59007_1512_1_885 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_79

@[reducible] noncomputable def ec59007_1512_1_886 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_7

@[reducible] noncomputable def ec59007_1512_1_887 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_874

@[reducible] noncomputable def ec59007_1512_1_888 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_865

@[reducible] noncomputable def ec59007_1512_1_889 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_79

@[reducible] noncomputable def ec59007_1512_1_890 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_872

@[reducible] noncomputable def ec59007_1512_1_891 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879

@[reducible] noncomputable def ec59007_1512_1_892 :
    Nat :=
  ec59007_1512_1_46 ec59007_1512_1_878

@[reducible] noncomputable def ec59007_1512_1_893 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879

@[reducible] noncomputable def ec59007_1512_1_894 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 55063572948139070100830302910990778367)) ec59007_1512_1_875

@[reducible] noncomputable def ec59007_1512_1_895 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_887

@[reducible] noncomputable def ec59007_1512_1_897 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_79

@[reducible] noncomputable def ec59007_1512_1_898 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_159

@[reducible] noncomputable def ec59007_1512_1_899 :
    Nat :=
  Nat.mul (nat_lit 2) ec59007_1512_1_885

@[reducible] noncomputable def ec59007_1512_1_901 :
    Nat :=
  ec59007_1512_1_893 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_903 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1512_1_889

@[reducible] noncomputable def ec59007_1512_1_904 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_890

@[reducible] noncomputable def ec59007_1512_1_907 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p)

@[reducible] noncomputable def ec59007_1512_1_908 :
    Nat :=
  ec59007_1512_1_891 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_910 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_159

@[reducible] noncomputable def ec59007_1512_1_911 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_882

@[reducible] noncomputable def ec59007_1512_1_915 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 55063572948139070100830302910995365887)) ec59007_1512_1_888

@[reducible] noncomputable def ec59007_1512_1_916 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec59007_1512_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec59007_1512_1_29 (ec59007_1512_1_16 p i) (ec59007_1512_1_835 p r c d)

@[reducible] noncomputable def ec59007_1512_1_917 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_217

@[reducible] noncomputable def ec59007_1512_1_918 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_1512_1_901

@[reducible] noncomputable def ec59007_1512_1_919 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_1512_1_908

@[reducible] noncomputable def ec59007_1512_1_920 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_1512_1_908

@[reducible] noncomputable def ec59007_1512_1_921 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1512_1_70) :=
  ec59007_1512_1_745 ec59007_1512_1_481

@[reducible] noncomputable def ec59007_1512_1_922 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_895

@[reducible] noncomputable def ec59007_1512_1_923 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_904

@[reducible] noncomputable def ec59007_1512_1_925 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_217

@[reducible] noncomputable def ec59007_1512_1_926 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_159

@[reducible] noncomputable def ec59007_1512_1_927 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec59007_1512_1_6 (ec59007_1512_1_16 p i) (ec59007_1512_1_833 p r c d)

@[reducible] noncomputable def ec59007_1512_1_928 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_10

@[reducible] noncomputable def ec59007_1512_1_929 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_911

@[reducible] noncomputable def ec59007_1512_1_930 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_908

@[reducible] noncomputable def ec59007_1512_1_931 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1512_1_897

@[reducible] noncomputable def ec59007_1512_1_932 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_10

@[reducible] noncomputable def ec59007_1512_1_933 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_159

@[reducible] noncomputable def ec59007_1512_1_934 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_149 (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec59007_1512_1_133 (ec59007_1512_1_500 p)) (ec59007_1512_1_503 p)

@[reducible] noncomputable def ec59007_1512_1_935 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_721 p r c) ec59007_1512_1_511

@[reducible] noncomputable def ec59007_1512_1_936 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_922

@[reducible] noncomputable def ec59007_1512_1_937 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_107

@[reducible] noncomputable def ec59007_1512_1_938 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_923

@[reducible] noncomputable def ec59007_1512_1_940 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_217

@[reducible] noncomputable def ec59007_1512_1_941 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_107

@[reducible] noncomputable def ec59007_1512_1_942 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_929

@[reducible] noncomputable def ec59007_1512_1_943 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_217

@[reducible] noncomputable def ec59007_1512_1_944 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_312

@[reducible] noncomputable def ec59007_1512_1_945 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_79 ec59007_1512_1_488 (ec59007_1512_1_701 p)

@[reducible] noncomputable def ec59007_1512_1_946 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_934 p)

@[reducible] noncomputable def ec59007_1512_1_947 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942

@[reducible] noncomputable def ec59007_1512_1_948 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_105 ec59007_1512_1_488 (ec59007_1512_1_702 p)

@[reducible] noncomputable def ec59007_1512_1_949 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_104 ec59007_1512_1_488 (ec59007_1512_1_696 p)

@[reducible] noncomputable def ec59007_1512_1_950 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 292351919678360761193473852684028346367)) ec59007_1512_1_930

@[reducible] noncomputable def ec59007_1512_1_951 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_107 ec59007_1512_1_488 (ec59007_1512_1_690 p)

@[reducible] noncomputable def ec59007_1512_1_952 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_938

@[reducible] noncomputable def ec59007_1512_1_953 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_112 ec59007_1512_1_488 (ec59007_1512_1_698 p)

@[reducible] noncomputable def ec59007_1512_1_954 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec59007_1512_1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_745 (ec59007_1512_1_507 p)

@[reducible] noncomputable def ec59007_1512_1_955 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942

@[reducible] noncomputable def ec59007_1512_1_956 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936

@[reducible] noncomputable def ec59007_1512_1_957 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936

@[reducible] noncomputable def ec59007_1512_1_958 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_938

@[reducible] noncomputable def ec59007_1512_1_959 :
    Nat :=
  ec59007_1512_1_947 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_960 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_351

@[reducible] noncomputable def ec59007_1512_1_961 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_157

@[reducible] noncomputable def ec59007_1512_1_963 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_351

@[reducible] noncomputable def ec59007_1512_1_964 :
    Nat :=
  ec59007_1512_1_958 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_965 :
    Nat :=
  ec59007_1512_1_957 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_966 :
    Nat :=
  Nat.mul (nat_lit 2) ec59007_1512_1_941

@[reducible] noncomputable def ec59007_1512_1_967 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_312

@[reducible] noncomputable def ec59007_1512_1_968 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_157

@[reducible] noncomputable def ec59007_1512_1_969 :
    Nat :=
  ec59007_1512_1_952 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_970 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1512_1_937

@[reducible] noncomputable def ec59007_1512_1_971 :
    Nat :=
  ec59007_1512_1_955 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_972 :
    Nat :=
  ec59007_1512_1_956 (nat_lit 1)

@[reducible] noncomputable def ec59007_1512_1_973 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_247

@[reducible] noncomputable def ec59007_1512_1_974 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_1512_1_969

@[reducible] noncomputable def ec59007_1512_1_975 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_35

@[reducible] noncomputable def ec59007_1512_1_976 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_1512_1_93) :=
  fun (r c : Nat) ↦ ec59007_1512_1_170 (ec59007_1512_1_137 c) (ec59007_1512_1_860 r c)

@[reducible] noncomputable def ec59007_1512_1_977 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_971

@[reducible] noncomputable def ec59007_1512_1_978 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_351

@[reducible] noncomputable def ec59007_1512_1_979 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_351

@[reducible] noncomputable def ec59007_1512_1_980 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_1512_1_972

@[reducible] noncomputable def ec59007_1512_1_981 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_2

@[reducible] noncomputable def ec59007_1512_1_982 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_1512_1_972

@[reducible] noncomputable def ec59007_1512_1_983 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_1512_1_964

@[reducible] noncomputable def ec59007_1512_1_984 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_2

@[reducible] noncomputable def ec59007_1512_1_985 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_972

@[reducible] noncomputable def ec59007_1512_1_986 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_1512_1_959

@[reducible] noncomputable def ec59007_1512_1_987 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_1512_1_969

@[reducible] noncomputable def ec59007_1512_1_988 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_1512_1_971

@[reducible] noncomputable def ec59007_1512_1_989 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_35

@[reducible] noncomputable def ec59007_1512_1_990 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_397

@[reducible] noncomputable def ec59007_1512_1_991 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_1512_1_971

@[reducible] noncomputable def ec59007_1512_1_992 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_14

@[reducible] noncomputable def ec59007_1512_1_993 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec59007_1512_1_965

@[reducible] noncomputable def ec59007_1512_1_994 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_397

@[reducible] noncomputable def ec59007_1512_1_995 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_247

@[reducible] noncomputable def ec59007_1512_1_996 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_14

@[reducible] noncomputable def ec59007_1512_1_997 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec59007_1512_1_969

@[reducible] noncomputable def ec59007_1512_1_998 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_104

@[reducible] noncomputable def ec59007_1512_1_999 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_112

@[reducible] noncomputable def ec59007_1512_1_1000 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_434

@[reducible] noncomputable def ec59007_1512_1_1001 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_112

@[reducible] noncomputable def ec59007_1512_1_1002 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_434

@[reducible] noncomputable def ec59007_1512_1_1003 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_325

@[reducible] noncomputable def ec59007_1512_1_1004 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_397

@[reducible] noncomputable def ec59007_1512_1_1005 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_104

@[reducible] noncomputable def ec59007_1512_1_1006 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_105

@[reducible] noncomputable def ec59007_1512_1_1007 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_325

@[reducible] noncomputable def ec59007_1512_1_1009 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_105

@[reducible] noncomputable def ec59007_1512_1_1011 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_397

@[reducible] noncomputable def ec59007_1512_1_1012 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 292748060490932082881441538075865120567)) ec59007_1512_1_987

@[reducible] noncomputable def ec59007_1512_1_1013 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec59007_1512_1_257 ec59007_1512_1_921

@[reducible] noncomputable def ec59007_1512_1_1014 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 292351919678360761193473852684023758847)) ec59007_1512_1_977

@[reducible] noncomputable def ec59007_1512_1_1018 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 292748060490932082881441538075869708287)) ec59007_1512_1_985

@[reducible] noncomputable def ec59007_1512_1_1020 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_171

@[reducible] noncomputable def ec59007_1512_1_1021 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_1512_1_999

@[reducible] noncomputable def ec59007_1512_1_1022 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_183

@[reducible] noncomputable def ec59007_1512_1_1023 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_183

@[reducible] noncomputable def ec59007_1512_1_1024 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_171

@[reducible] noncomputable def ec59007_1512_1_1025 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_1512_1_1006

@[reducible] noncomputable def ec59007_1512_1_1026 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1512_1_1005

@[reducible] noncomputable def ec59007_1512_1_1027 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1512_1_1001

@[reducible] noncomputable def ec59007_1512_1_1028 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_465

@[reducible] noncomputable def ec59007_1512_1_1030 :
    Nat :=
  Nat.mul (nat_lit 1) ec59007_1512_1_998

@[reducible] noncomputable def ec59007_1512_1_1031 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_465

@[reducible] noncomputable def ec59007_1512_1_1032 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_347

@[reducible] noncomputable def ec59007_1512_1_1033 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_434

@[reducible] noncomputable def ec59007_1512_1_1034 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_162

@[reducible] noncomputable def ec59007_1512_1_1035 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_162

@[reducible] noncomputable def ec59007_1512_1_1036 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_434

@[reducible] noncomputable def ec59007_1512_1_1037 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_347

@[reducible] noncomputable def ec59007_1512_1_1038 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_1512_1_1009

@[reducible] noncomputable def ec59007_1512_1_1040 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_946 p) (ec59007_1512_1_176 p)

@[reducible] noncomputable def ec59007_1512_1_1041 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_215

@[reducible] noncomputable def ec59007_1512_1_1042 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_414

@[reducible] noncomputable def ec59007_1512_1_1044 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_257 (ec59007_1512_1_954 p)

@[reducible] noncomputable def ec59007_1512_1_1045 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_465

@[reducible] noncomputable def ec59007_1512_1_1046 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_489

@[reducible] noncomputable def ec59007_1512_1_1047 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_219

@[reducible] noncomputable def ec59007_1512_1_1048 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_489

@[reducible] noncomputable def ec59007_1512_1_1049 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_262

@[reducible] noncomputable def ec59007_1512_1_1050 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_219

@[reducible] noncomputable def ec59007_1512_1_1051 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_215

@[reducible] noncomputable def ec59007_1512_1_1053 :
    Nat :=
  Nat.mul (nat_lit 4) ec59007_1512_1_1024

@[reducible] noncomputable def ec59007_1512_1_1055 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_262

@[reducible] noncomputable def ec59007_1512_1_1056 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_465

@[reducible] noncomputable def ec59007_1512_1_1058 :
    Nat :=
  Nat.mul (nat_lit 4) ec59007_1512_1_1020

@[reducible] noncomputable def ec59007_1512_1_1059 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_414

@[reducible] noncomputable def ec59007_1512_1_1062 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_149 (ec59007_1512_1_934 p) (ec59007_1512_1_78 p)

@[reducible] noncomputable def ec59007_1512_1_1063 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_504

@[reducible] noncomputable def ec59007_1512_1_1064 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_318

@[reducible] noncomputable def ec59007_1512_1_1065 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_448

@[reducible] noncomputable def ec59007_1512_1_1066 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_319

@[reducible] noncomputable def ec59007_1512_1_1067 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_318

@[reducible] noncomputable def ec59007_1512_1_1068 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_308

@[reducible] noncomputable def ec59007_1512_1_1069 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_448

@[reducible] noncomputable def ec59007_1512_1_1070 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_319

@[reducible] noncomputable def ec59007_1512_1_1071 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_489

@[reducible] noncomputable def ec59007_1512_1_1072 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_489

@[reducible] noncomputable def ec59007_1512_1_1073 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_504

@[reducible] noncomputable def ec59007_1512_1_1074 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_308

@[reducible] noncomputable def ec59007_1512_1_1076 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_1062 p)

@[reducible] noncomputable def ec59007_1512_1_1078 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r c : Nat) ↦ ec59007_1512_1_246 (ec59007_1512_1_976 r c)

@[reducible] noncomputable def ec59007_1512_1_1080 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_587 p (ec59007_1512_1_778 p)

@[reducible] noncomputable def ec59007_1512_1_1082 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_370

@[reducible] noncomputable def ec59007_1512_1_1083 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_380

@[reducible] noncomputable def ec59007_1512_1_1084 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_378

@[reducible] noncomputable def ec59007_1512_1_1085 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_504

@[reducible] noncomputable def ec59007_1512_1_1086 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_471

@[reducible] noncomputable def ec59007_1512_1_1087 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_380

@[reducible] noncomputable def ec59007_1512_1_1088 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_535

@[reducible] noncomputable def ec59007_1512_1_1089 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_504

@[reducible] noncomputable def ec59007_1512_1_1090 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_535

@[reducible] noncomputable def ec59007_1512_1_1091 :
    Nat :=
  Nat.mul (nat_lit 4) ec59007_1512_1_1068

@[reducible] noncomputable def ec59007_1512_1_1092 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_378

@[reducible] noncomputable def ec59007_1512_1_1093 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_471

@[reducible] noncomputable def ec59007_1512_1_1095 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_370

@[reducible] noncomputable def ec59007_1512_1_1097 :
    Nat :=
  Nat.add ec59007_1512_1_764 ec59007_1512_1_623

@[reducible] noncomputable def ec59007_1512_1_1098 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_535

@[reducible] noncomputable def ec59007_1512_1_1099 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_571

@[reducible] noncomputable def ec59007_1512_1_1100 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_483

@[reducible] noncomputable def ec59007_1512_1_1101 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_408

@[reducible] noncomputable def ec59007_1512_1_1102 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_408

@[reducible] noncomputable def ec59007_1512_1_1103 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_405

@[reducible] noncomputable def ec59007_1512_1_1104 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_483

@[reducible] noncomputable def ec59007_1512_1_1105 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_571

@[reducible] noncomputable def ec59007_1512_1_1106 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_535

@[reducible] noncomputable def ec59007_1512_1_1107 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_790 p r c d) (ec59007_1512_1_601 p r)

@[reducible] noncomputable def ec59007_1512_1_1108 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_405

@[reducible] noncomputable def ec59007_1512_1_1109 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_406

@[reducible] noncomputable def ec59007_1512_1_1110 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_406

@[reducible] noncomputable def ec59007_1512_1_1111 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1512_1_1105

@[reducible] noncomputable def ec59007_1512_1_1112 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_520

@[reducible] noncomputable def ec59007_1512_1_1113 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_433

@[reducible] noncomputable def ec59007_1512_1_1114 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_571

@[reducible] noncomputable def ec59007_1512_1_1115 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_520

@[reducible] noncomputable def ec59007_1512_1_1116 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_447

@[reducible] noncomputable def ec59007_1512_1_1117 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_446

@[reducible] noncomputable def ec59007_1512_1_1118 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1512_1_1098

@[reducible] noncomputable def ec59007_1512_1_1119 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_446

@[reducible] noncomputable def ec59007_1512_1_1120 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_447

@[reducible] noncomputable def ec59007_1512_1_1121 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_595

@[reducible] noncomputable def ec59007_1512_1_1122 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec59007_1512_1_182) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec59007_1512_1_182 (ec59007_1512_1_529 p) ec59007_1512_1_786

@[reducible] noncomputable def ec59007_1512_1_1123 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_571

@[reducible] noncomputable def ec59007_1512_1_1124 :
    Nat :=
  Nat.mul (nat_lit 995) ec59007_1512_1_1099

@[reducible] noncomputable def ec59007_1512_1_1125 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_595

@[reducible] noncomputable def ec59007_1512_1_1126 :
    Nat :=
  Nat.mul (nat_lit 995) ec59007_1512_1_1106

@[reducible] noncomputable def ec59007_1512_1_1127 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_433

@[reducible] noncomputable def ec59007_1512_1_1128 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_595

@[reducible] noncomputable def ec59007_1512_1_1129 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_461

@[reducible] noncomputable def ec59007_1512_1_1130 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_615

@[reducible] noncomputable def ec59007_1512_1_1131 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_464

@[reducible] noncomputable def ec59007_1512_1_1132 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_467

@[reducible] noncomputable def ec59007_1512_1_1133 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_615

@[reducible] noncomputable def ec59007_1512_1_1134 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_464

@[reducible] noncomputable def ec59007_1512_1_1135 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1119

@[reducible] noncomputable def ec59007_1512_1_1136 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_595

@[reducible] noncomputable def ec59007_1512_1_1137 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_554

@[reducible] noncomputable def ec59007_1512_1_1138 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_554

@[reducible] noncomputable def ec59007_1512_1_1139 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_467

@[reducible] noncomputable def ec59007_1512_1_1140 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_461

@[reducible] noncomputable def ec59007_1512_1_1141 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_487

@[reducible] noncomputable def ec59007_1512_1_1142 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_572

@[reducible] noncomputable def ec59007_1512_1_1143 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_624

@[reducible] noncomputable def ec59007_1512_1_1144 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_615

@[reducible] noncomputable def ec59007_1512_1_1145 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_496

@[reducible] noncomputable def ec59007_1512_1_1146 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_572

@[reducible] noncomputable def ec59007_1512_1_1147 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_498

@[reducible] noncomputable def ec59007_1512_1_1148 :
    Nat :=
  Nat.add ec59007_1512_1_658 ec59007_1512_1_788

@[reducible] noncomputable def ec59007_1512_1_1149 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_615

@[reducible] noncomputable def ec59007_1512_1_1150 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1140

@[reducible] noncomputable def ec59007_1512_1_1151 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_496

@[reducible] noncomputable def ec59007_1512_1_1152 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_498

@[reducible] noncomputable def ec59007_1512_1_1153 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_487

@[reducible] noncomputable def ec59007_1512_1_1154 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_624

@[reducible] noncomputable def ec59007_1512_1_1156 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_650

@[reducible] noncomputable def ec59007_1512_1_1157 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_512

@[reducible] noncomputable def ec59007_1512_1_1158 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_624

@[reducible] noncomputable def ec59007_1512_1_1159 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_624

@[reducible] noncomputable def ec59007_1512_1_1160 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_518

@[reducible] noncomputable def ec59007_1512_1_1161 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_522

@[reducible] noncomputable def ec59007_1512_1_1162 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_589

@[reducible] noncomputable def ec59007_1512_1_1163 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_518

@[reducible] noncomputable def ec59007_1512_1_1164 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_650

@[reducible] noncomputable def ec59007_1512_1_1165 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_589

@[reducible] noncomputable def ec59007_1512_1_1166 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_512

@[reducible] noncomputable def ec59007_1512_1_1167 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_522

@[reducible] noncomputable def ec59007_1512_1_1168 :
    Nat :=
  Nat.mul (nat_lit 1000) ec59007_1512_1_1162

@[reducible] noncomputable def ec59007_1512_1_1169 :
    Nat :=
  Nat.mul (nat_lit 5) ec59007_1512_1_1165

@[reducible] noncomputable def ec59007_1512_1_1170 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_538

@[reducible] noncomputable def ec59007_1512_1_1171 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_669

@[reducible] noncomputable def ec59007_1512_1_1172 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_650

@[reducible] noncomputable def ec59007_1512_1_1173 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1512_1_1165

@[reducible] noncomputable def ec59007_1512_1_1174 :
    Nat :=
  Nat.mul (nat_lit 995) ec59007_1512_1_1162

@[reducible] noncomputable def ec59007_1512_1_1175 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_544

@[reducible] noncomputable def ec59007_1512_1_1176 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_603

@[reducible] noncomputable def ec59007_1512_1_1177 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_603

@[reducible] noncomputable def ec59007_1512_1_1178 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_650

@[reducible] noncomputable def ec59007_1512_1_1179 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_669

@[reducible] noncomputable def ec59007_1512_1_1180 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_553

@[reducible] noncomputable def ec59007_1512_1_1181 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_538

@[reducible] noncomputable def ec59007_1512_1_1182 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_544

@[reducible] noncomputable def ec59007_1512_1_1183 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_553

@[reducible] noncomputable def ec59007_1512_1_1184 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_625

@[reducible] noncomputable def ec59007_1512_1_1185 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_669

@[reducible] noncomputable def ec59007_1512_1_1186 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_686

@[reducible] noncomputable def ec59007_1512_1_1187 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_570

@[reducible] noncomputable def ec59007_1512_1_1188 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_569

@[reducible] noncomputable def ec59007_1512_1_1189 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_686

@[reducible] noncomputable def ec59007_1512_1_1190 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_564

@[reducible] noncomputable def ec59007_1512_1_1191 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_564

@[reducible] noncomputable def ec59007_1512_1_1192 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_669

@[reducible] noncomputable def ec59007_1512_1_1193 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_625

@[reducible] noncomputable def ec59007_1512_1_1194 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_570

@[reducible] noncomputable def ec59007_1512_1_1195 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec59007_1512_1_106) :=
  fun (r c d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_725 r c d) (ec59007_1512_1_754 r c d)

@[reducible] noncomputable def ec59007_1512_1_1196 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec59007_1512_1_93) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_170 (ec59007_1512_1_725 r c d) (ec59007_1512_1_755 r c d)

@[reducible] noncomputable def ec59007_1512_1_1197 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_569

@[reducible] noncomputable def ec59007_1512_1_1202 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p)

@[reducible] noncomputable def ec59007_1512_1_1203 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_586

@[reducible] noncomputable def ec59007_1512_1_1204 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_643

@[reducible] noncomputable def ec59007_1512_1_1205 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_588

@[reducible] noncomputable def ec59007_1512_1_1207 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_703

@[reducible] noncomputable def ec59007_1512_1_1210 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_586

@[reducible] noncomputable def ec59007_1512_1_1212 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_588

@[reducible] noncomputable def ec59007_1512_1_1213 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1512_1_1184

@[reducible] noncomputable def ec59007_1512_1_1214 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_583

@[reducible] noncomputable def ec59007_1512_1_1215 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_703

@[reducible] noncomputable def ec59007_1512_1_1216 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_583

@[reducible] noncomputable def ec59007_1512_1_1218 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_686

@[reducible] noncomputable def ec59007_1512_1_1219 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_643

@[reducible] noncomputable def ec59007_1512_1_1220 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_686

@[reducible] noncomputable def ec59007_1512_1_1221 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_606

@[reducible] noncomputable def ec59007_1512_1_1222 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_703

@[reducible] noncomputable def ec59007_1512_1_1223 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_613

@[reducible] noncomputable def ec59007_1512_1_1224 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_604

@[reducible] noncomputable def ec59007_1512_1_1225 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_668

@[reducible] noncomputable def ec59007_1512_1_1226 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_733

@[reducible] noncomputable def ec59007_1512_1_1227 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_613

@[reducible] noncomputable def ec59007_1512_1_1228 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_703

@[reducible] noncomputable def ec59007_1512_1_1229 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_733

@[reducible] noncomputable def ec59007_1512_1_1231 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_604

@[reducible] noncomputable def ec59007_1512_1_1232 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_668

@[reducible] noncomputable def ec59007_1512_1_1234 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_606

@[reducible] noncomputable def ec59007_1512_1_1235 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_630

@[reducible] noncomputable def ec59007_1512_1_1236 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_629

@[reducible] noncomputable def ec59007_1512_1_1237 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_733

@[reducible] noncomputable def ec59007_1512_1_1238 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_753

@[reducible] noncomputable def ec59007_1512_1_1239 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_630

@[reducible] noncomputable def ec59007_1512_1_1240 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_626

@[reducible] noncomputable def ec59007_1512_1_1241 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_733

@[reducible] noncomputable def ec59007_1512_1_1242 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_626

@[reducible] noncomputable def ec59007_1512_1_1243 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_753

@[reducible] noncomputable def ec59007_1512_1_1244 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_685

@[reducible] noncomputable def ec59007_1512_1_1245 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_685

@[reducible] noncomputable def ec59007_1512_1_1246 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_629

@[reducible] noncomputable def ec59007_1512_1_1247 :
    Nat :=
  Nat.add ec59007_1512_1_892 ec59007_1512_1_687

@[reducible] noncomputable def ec59007_1512_1_1248 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_710

@[reducible] noncomputable def ec59007_1512_1_1249 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1512_1_1242

@[reducible] noncomputable def ec59007_1512_1_1250 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_642

@[reducible] noncomputable def ec59007_1512_1_1251 :
    Nat :=
  Nat.mul (nat_lit 5) ec59007_1512_1_1236

@[reducible] noncomputable def ec59007_1512_1_1252 :
    Nat :=
  Nat.mul (nat_lit 995) ec59007_1512_1_1240

@[reducible] noncomputable def ec59007_1512_1_1253 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_642

@[reducible] noncomputable def ec59007_1512_1_1254 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1512_1_1236

@[reducible] noncomputable def ec59007_1512_1_1255 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_638

@[reducible] noncomputable def ec59007_1512_1_1256 :
    Nat :=
  Nat.mul (nat_lit 1000) ec59007_1512_1_1240

@[reducible] noncomputable def ec59007_1512_1_1257 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_753

@[reducible] noncomputable def ec59007_1512_1_1258 :
    Nat :=
  Nat.mul (nat_lit 1000) ec59007_1512_1_1246

@[reducible] noncomputable def ec59007_1512_1_1259 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_638

@[reducible] noncomputable def ec59007_1512_1_1260 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_641

@[reducible] noncomputable def ec59007_1512_1_1261 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_761

@[reducible] noncomputable def ec59007_1512_1_1262 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_761

@[reducible] noncomputable def ec59007_1512_1_1263 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_641

@[reducible] noncomputable def ec59007_1512_1_1264 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_753

@[reducible] noncomputable def ec59007_1512_1_1265 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_710

@[reducible] noncomputable def ec59007_1512_1_1266 :
    Nat :=
  Nat.mul (nat_lit 995) ec59007_1512_1_1246

@[reducible] noncomputable def ec59007_1512_1_1267 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_183) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_183 (ec59007_1512_1_574 p) (ec59007_1512_1_948 p)

@[reducible] noncomputable def ec59007_1512_1_1268 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r c d : Nat) ↦ ec59007_1512_1_246 (ec59007_1512_1_1196 r c d)

@[reducible] noncomputable def ec59007_1512_1_1269 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_157) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_157 (ec59007_1512_1_574 p) (ec59007_1512_1_951 p)

@[reducible] noncomputable def ec59007_1512_1_1270 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_159) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_159 (ec59007_1512_1_574 p) (ec59007_1512_1_945 p)

@[reducible] noncomputable def ec59007_1512_1_1272 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)

@[reducible] noncomputable def ec59007_1512_1_1279 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_162 (ec59007_1512_1_574 p) (ec59007_1512_1_953 p)

@[reducible] noncomputable def ec59007_1512_1_1281 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_674

@[reducible] noncomputable def ec59007_1512_1_1282 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_767

@[reducible] noncomputable def ec59007_1512_1_1283 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_666

@[reducible] noncomputable def ec59007_1512_1_1284 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_730

@[reducible] noncomputable def ec59007_1512_1_1285 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_670

@[reducible] noncomputable def ec59007_1512_1_1286 :
    Nat :=
  Nat.mul (nat_lit 995) ec59007_1512_1_1259

@[reducible] noncomputable def ec59007_1512_1_1287 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1512_1_1255

@[reducible] noncomputable def ec59007_1512_1_1288 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_767

@[reducible] noncomputable def ec59007_1512_1_1289 :
    Nat :=
  Nat.mul (nat_lit 1000) ec59007_1512_1_1259

@[reducible] noncomputable def ec59007_1512_1_1291 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_761

@[reducible] noncomputable def ec59007_1512_1_1292 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_730

@[reducible] noncomputable def ec59007_1512_1_1293 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_666

@[reducible] noncomputable def ec59007_1512_1_1294 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_674

@[reducible] noncomputable def ec59007_1512_1_1296 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_670

@[reducible] noncomputable def ec59007_1512_1_1297 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1262

@[reducible] noncomputable def ec59007_1512_1_1299 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_682

@[reducible] noncomputable def ec59007_1512_1_1300 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1512_1_1282

@[reducible] noncomputable def ec59007_1512_1_1301 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1512_1_1288

@[reducible] noncomputable def ec59007_1512_1_1302 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_776

@[reducible] noncomputable def ec59007_1512_1_1303 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1512_1_1281

@[reducible] noncomputable def ec59007_1512_1_1304 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_682

@[reducible] noncomputable def ec59007_1512_1_1305 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_684

@[reducible] noncomputable def ec59007_1512_1_1306 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_767

@[reducible] noncomputable def ec59007_1512_1_1307 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_747

@[reducible] noncomputable def ec59007_1512_1_1308 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1512_1_1285

@[reducible] noncomputable def ec59007_1512_1_1309 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_747

@[reducible] noncomputable def ec59007_1512_1_1310 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_683

@[reducible] noncomputable def ec59007_1512_1_1311 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_171) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_171 (ec59007_1512_1_602 r c) (ec59007_1512_1_949 p)

@[reducible] noncomputable def ec59007_1512_1_1312 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_767

@[reducible] noncomputable def ec59007_1512_1_1313 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_684

@[reducible] noncomputable def ec59007_1512_1_1314 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_776

@[reducible] noncomputable def ec59007_1512_1_1315 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_683

@[reducible] noncomputable def ec59007_1512_1_1316 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_759

@[reducible] noncomputable def ec59007_1512_1_1317 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_759

@[reducible] noncomputable def ec59007_1512_1_1318 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_708

@[reducible] noncomputable def ec59007_1512_1_1319 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_708

@[reducible] noncomputable def ec59007_1512_1_1320 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_776

@[reducible] noncomputable def ec59007_1512_1_1321 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1312

@[reducible] noncomputable def ec59007_1512_1_1322 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_776

@[reducible] noncomputable def ec59007_1512_1_1323 :
    Nat :=
  ec59007_1512_1_818 ec59007_1512_1_797

@[reducible] noncomputable def ec59007_1512_1_1324 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_704

@[reducible] noncomputable def ec59007_1512_1_1325 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_706

@[reducible] noncomputable def ec59007_1512_1_1326 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_706

@[reducible] noncomputable def ec59007_1512_1_1327 :
    Nat :=
  ec59007_1512_1_819 ec59007_1512_1_797

@[reducible] noncomputable def ec59007_1512_1_1328 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1512_1_1304

@[reducible] noncomputable def ec59007_1512_1_1329 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_704

@[reducible] noncomputable def ec59007_1512_1_1330 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1302

@[reducible] noncomputable def ec59007_1512_1_1332 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_732

@[reducible] noncomputable def ec59007_1512_1_1333 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_768

@[reducible] noncomputable def ec59007_1512_1_1334 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_732

@[reducible] noncomputable def ec59007_1512_1_1335 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_729

@[reducible] noncomputable def ec59007_1512_1_1336 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1512_1_1322

@[reducible] noncomputable def ec59007_1512_1_1337 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_729

@[reducible] noncomputable def ec59007_1512_1_1338 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_734

@[reducible] noncomputable def ec59007_1512_1_1339 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_768

@[reducible] noncomputable def ec59007_1512_1_1340 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_797

@[reducible] noncomputable def ec59007_1512_1_1341 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_734

@[reducible] noncomputable def ec59007_1512_1_1342 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1512_1_1320

@[reducible] noncomputable def ec59007_1512_1_1343 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_797

@[reducible] noncomputable def ec59007_1512_1_1344 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_1512_1_1323

@[reducible] noncomputable def ec59007_1512_1_1345 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_1512_1_1323

@[reducible] noncomputable def ec59007_1512_1_1346 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec59007_1512_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec59007_1512_1_110 (ec59007_1512_1_700 p r c) (ec59007_1512_1_916 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_1347 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_84) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec59007_1512_1_84 (ec59007_1512_1_700 p r c) (ec59007_1512_1_927 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_1348 :
    Nat :=
  ec59007_1512_1_855 ec59007_1512_1_811

@[reducible] noncomputable def ec59007_1512_1_1349 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_744

@[reducible] noncomputable def ec59007_1512_1_1350 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_744

@[reducible] noncomputable def ec59007_1512_1_1351 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1340

@[reducible] noncomputable def ec59007_1512_1_1352 :
    Nat :=
  ec59007_1512_1_856 ec59007_1512_1_811

@[reducible] noncomputable def ec59007_1512_1_1353 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_752

@[reducible] noncomputable def ec59007_1512_1_1354 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_782

@[reducible] noncomputable def ec59007_1512_1_1355 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_749

@[reducible] noncomputable def ec59007_1512_1_1356 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_749

@[reducible] noncomputable def ec59007_1512_1_1357 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_782

@[reducible] noncomputable def ec59007_1512_1_1358 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_752

@[reducible] noncomputable def ec59007_1512_1_1359 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_758

@[reducible] noncomputable def ec59007_1512_1_1360 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_1512_1_1348

@[reducible] noncomputable def ec59007_1512_1_1361 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_1512_1_1348

@[reducible] noncomputable def ec59007_1512_1_1362 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_795

@[reducible] noncomputable def ec59007_1512_1_1363 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_762

@[reducible] noncomputable def ec59007_1512_1_1364 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_762

@[reducible] noncomputable def ec59007_1512_1_1365 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_795

@[reducible] noncomputable def ec59007_1512_1_1366 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_760

@[reducible] noncomputable def ec59007_1512_1_1367 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_760

@[reducible] noncomputable def ec59007_1512_1_1368 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_758

@[reducible] noncomputable def ec59007_1512_1_1371 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_771

@[reducible] noncomputable def ec59007_1512_1_1373 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_807

@[reducible] noncomputable def ec59007_1512_1_1374 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1362

@[reducible] noncomputable def ec59007_1512_1_1375 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_769

@[reducible] noncomputable def ec59007_1512_1_1376 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_773

@[reducible] noncomputable def ec59007_1512_1_1378 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_769

@[reducible] noncomputable def ec59007_1512_1_1379 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_771

@[reducible] noncomputable def ec59007_1512_1_1380 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_807

@[reducible] noncomputable def ec59007_1512_1_1381 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_773

@[reducible] noncomputable def ec59007_1512_1_1382 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1512_1_1373

@[reducible] noncomputable def ec59007_1512_1_1383 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1512_1_1380

@[reducible] noncomputable def ec59007_1512_1_1384 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_784

@[reducible] noncomputable def ec59007_1512_1_1385 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_783

@[reducible] noncomputable def ec59007_1512_1_1386 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_783

@[reducible] noncomputable def ec59007_1512_1_1387 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_779

@[reducible] noncomputable def ec59007_1512_1_1388 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_784

@[reducible] noncomputable def ec59007_1512_1_1389 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_841

@[reducible] noncomputable def ec59007_1512_1_1390 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_779

@[reducible] noncomputable def ec59007_1512_1_1391 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_841

@[reducible] noncomputable def ec59007_1512_1_1392 :
    Nat :=
  ec59007_1512_1_891 ec59007_1512_1_866

@[reducible] noncomputable def ec59007_1512_1_1393 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_799

@[reducible] noncomputable def ec59007_1512_1_1394 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1391

@[reducible] noncomputable def ec59007_1512_1_1395 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_799

@[reducible] noncomputable def ec59007_1512_1_1396 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_793

@[reducible] noncomputable def ec59007_1512_1_1397 :
    Nat :=
  ec59007_1512_1_893 ec59007_1512_1_866

@[reducible] noncomputable def ec59007_1512_1_1398 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_794

@[reducible] noncomputable def ec59007_1512_1_1399 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_793

@[reducible] noncomputable def ec59007_1512_1_1400 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_794

@[reducible] noncomputable def ec59007_1512_1_1401 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_1512_1_1397

@[reducible] noncomputable def ec59007_1512_1_1402 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_815

@[reducible] noncomputable def ec59007_1512_1_1403 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_1512_1_1397

@[reducible] noncomputable def ec59007_1512_1_1404 :
    Nat :=
  Nat.add ec59007_1512_1_903 ec59007_1512_1_867

@[reducible] noncomputable def ec59007_1512_1_1405 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_810

@[reducible] noncomputable def ec59007_1512_1_1406 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_813

@[reducible] noncomputable def ec59007_1512_1_1407 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1512_1_1393

@[reducible] noncomputable def ec59007_1512_1_1408 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_815

@[reducible] noncomputable def ec59007_1512_1_1410 :
    Nat :=
  Nat.add ec59007_1512_1_870 ec59007_1512_1_910

@[reducible] noncomputable def ec59007_1512_1_1411 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_810

@[reducible] noncomputable def ec59007_1512_1_1412 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_813

@[reducible] noncomputable def ec59007_1512_1_1413 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_847

@[reducible] noncomputable def ec59007_1512_1_1414 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_852

@[reducible] noncomputable def ec59007_1512_1_1415 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_852

@[reducible] noncomputable def ec59007_1512_1_1416 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_847

@[reducible] noncomputable def ec59007_1512_1_1417 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_843

@[reducible] noncomputable def ec59007_1512_1_1418 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_843

@[reducible] noncomputable def ec59007_1512_1_1419 :
    Nat :=
  ec59007_1512_1_23 ec59007_1512_1_1404

@[reducible] noncomputable def ec59007_1512_1_1420 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_876

@[reducible] noncomputable def ec59007_1512_1_1421 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_872

@[reducible] noncomputable def ec59007_1512_1_1422 :
    Nat :=
  Nat.add ec59007_1512_1_931 ec59007_1512_1_884

@[reducible] noncomputable def ec59007_1512_1_1423 :
    Nat :=
  Nat.add ec59007_1512_1_886 ec59007_1512_1_933

@[reducible] noncomputable def ec59007_1512_1_1424 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_874

@[reducible] noncomputable def ec59007_1512_1_1425 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_876

@[reducible] noncomputable def ec59007_1512_1_1426 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_872

@[reducible] noncomputable def ec59007_1512_1_1427 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_874

@[reducible] noncomputable def ec59007_1512_1_1428 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1427

@[reducible] noncomputable def ec59007_1512_1_1430 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_887

@[reducible] noncomputable def ec59007_1512_1_1431 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_882

@[reducible] noncomputable def ec59007_1512_1_1432 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1421

@[reducible] noncomputable def ec59007_1512_1_1433 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_890

@[reducible] noncomputable def ec59007_1512_1_1434 :
    Nat :=
  Nat.add ec59007_1512_1_917 ec59007_1512_1_898

@[reducible] noncomputable def ec59007_1512_1_1435 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_887

@[reducible] noncomputable def ec59007_1512_1_1436 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1420

@[reducible] noncomputable def ec59007_1512_1_1437 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_882

@[reducible] noncomputable def ec59007_1512_1_1438 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_890

@[reducible] noncomputable def ec59007_1512_1_1439 :
    Nat :=
  ec59007_1512_1_28 ec59007_1512_1_1422

@[reducible] noncomputable def ec59007_1512_1_1440 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1512_1_1430

@[reducible] noncomputable def ec59007_1512_1_1441 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_904

@[reducible] noncomputable def ec59007_1512_1_1442 :
    Nat :=
  Nat.add ec59007_1512_1_944 ec59007_1512_1_899

@[reducible] noncomputable def ec59007_1512_1_1443 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1512_1_1438

@[reducible] noncomputable def ec59007_1512_1_1444 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_895

@[reducible] noncomputable def ec59007_1512_1_1445 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_911

@[reducible] noncomputable def ec59007_1512_1_1446 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1512_1_1435

@[reducible] noncomputable def ec59007_1512_1_1447 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_904

@[reducible] noncomputable def ec59007_1512_1_1448 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1512_1_1431

@[reducible] noncomputable def ec59007_1512_1_1449 :
    Nat :=
  Nat.mul (nat_lit 3) ec59007_1512_1_1433

@[reducible] noncomputable def ec59007_1512_1_1450 :
    Nat :=
  Nat.mul (nat_lit 300) ec59007_1512_1_1437

@[reducible] noncomputable def ec59007_1512_1_1451 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_895

@[reducible] noncomputable def ec59007_1512_1_1452 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_911

@[reducible] noncomputable def ec59007_1512_1_1453 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1434

@[reducible] noncomputable def ec59007_1512_1_1454 :
    Nat :=
  ec59007_1512_1_947 ec59007_1512_1_929

@[reducible] noncomputable def ec59007_1512_1_1455 :
    Nat :=
  ec59007_1512_1_955 ec59007_1512_1_929

@[reducible] noncomputable def ec59007_1512_1_1456 :
    Nat :=
  ec59007_1512_1_958 ec59007_1512_1_923

@[reducible] noncomputable def ec59007_1512_1_1457 :
    Nat :=
  ec59007_1512_1_956 ec59007_1512_1_922

@[reducible] noncomputable def ec59007_1512_1_1458 :
    Nat :=
  ec59007_1512_1_957 ec59007_1512_1_922

@[reducible] noncomputable def ec59007_1512_1_1459 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1444

@[reducible] noncomputable def ec59007_1512_1_1460 :
    Nat :=
  ec59007_1512_1_952 ec59007_1512_1_923

@[reducible] noncomputable def ec59007_1512_1_1461 :
    Nat :=
  Nat.add ec59007_1512_1_943 ec59007_1512_1_926

@[reducible] noncomputable def ec59007_1512_1_1462 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_215 (ec59007_1512_1_451 r) (ec59007_1512_1_1267 p)

@[reducible] noncomputable def ec59007_1512_1_1463 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1445

@[reducible] noncomputable def ec59007_1512_1_1464 :
    Nat :=
  Nat.mul (nat_lit 65536) ec59007_1512_1_1447

@[reducible] noncomputable def ec59007_1512_1_1465 :
    Nat :=
  Nat.add ec59007_1512_1_932 ec59007_1512_1_961

@[reducible] noncomputable def ec59007_1512_1_1466 :
    Nat :=
  Nat.add ec59007_1512_1_869 ec59007_1512_1_1031

@[reducible] noncomputable def ec59007_1512_1_1467 :
    Nat :=
  Nat.add ec59007_1512_1_970 ec59007_1512_1_920

@[reducible] noncomputable def ec59007_1512_1_1468 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_1512_1_1456

@[reducible] noncomputable def ec59007_1512_1_1469 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_1512_1_1458

@[reducible] noncomputable def ec59007_1512_1_1470 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_1512_1_1454

@[reducible] noncomputable def ec59007_1512_1_1471 :
    Nat :=
  Nat.add ec59007_1512_1_1031 ec59007_1512_1_868

@[reducible] noncomputable def ec59007_1512_1_1472 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_1512_1_1456

@[reducible] noncomputable def ec59007_1512_1_1473 :
    Nat :=
  Nat.mul (nat_lit 10000) ec59007_1512_1_1458

@[reducible] noncomputable def ec59007_1512_1_1474 :
    Nat :=
  Nat.mul (nat_lit 6) ec59007_1512_1_1454

@[reducible] noncomputable def ec59007_1512_1_1475 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1461

@[reducible] noncomputable def ec59007_1512_1_1476 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec59007_1512_1_169) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec59007_1512_1_169 (ec59007_1512_1_424 p d) (ec59007_1512_1_1346 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_1477 :
    Nat :=
  Nat.add ec59007_1512_1_881 ec59007_1512_1_1033

@[reducible] noncomputable def ec59007_1512_1_1478 :
    Nat :=
  Nat.add ec59007_1512_1_1033 ec59007_1512_1_883

@[reducible] noncomputable def ec59007_1512_1_1479 :
    Nat :=
  ec59007_1512_1_23 ec59007_1512_1_1467

@[reducible] noncomputable def ec59007_1512_1_1480 :
    Nat :=
  ec59007_1512_1_26 ec59007_1512_1_1466

@[reducible] noncomputable def ec59007_1512_1_1481 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_247) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_247 (ec59007_1512_1_533 p) (ec59007_1512_1_1269 p)

@[reducible] noncomputable def ec59007_1512_1_1482 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_217) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_217 (ec59007_1512_1_533 p) (ec59007_1512_1_1270 p)

@[reducible] noncomputable def ec59007_1512_1_1483 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_219) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_219 (ec59007_1512_1_533 p) (ec59007_1512_1_1279 p)

@[reducible] noncomputable def ec59007_1512_1_1484 :
    Nat :=
  ec59007_1512_1_26 ec59007_1512_1_1477

@[reducible] noncomputable def ec59007_1512_1_1485 :
    Nat :=
  Nat.add ec59007_1512_1_1088 ec59007_1512_1_868

@[reducible] noncomputable def ec59007_1512_1_1486 :
    Nat :=
  Nat.add ec59007_1512_1_973 ec59007_1512_1_968

@[reducible] noncomputable def ec59007_1512_1_1487 :
    Nat :=
  Nat.add ec59007_1512_1_1089 ec59007_1512_1_883

@[reducible] noncomputable def ec59007_1512_1_1488 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1486

@[reducible] noncomputable def ec59007_1512_1_1489 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_262) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_262 (ec59007_1512_1_574 p) (ec59007_1512_1_1311 p r c)

@[reducible] noncomputable def ec59007_1512_1_1490 :
    Nat :=
  Nat.add ec59007_1512_1_1037 ec59007_1512_1_966

@[reducible] noncomputable def ec59007_1512_1_1491 :
    Nat :=
  Nat.add ec59007_1512_1_1038 ec59007_1512_1_974

@[reducible] noncomputable def ec59007_1512_1_1492 :
    Nat :=
  Nat.add ec59007_1512_1_975 ec59007_1512_1_1035

@[reducible] noncomputable def ec59007_1512_1_1493 :
    Nat :=
  Nat.add ec59007_1512_1_1026 ec59007_1512_1_982

@[reducible] noncomputable def ec59007_1512_1_1494 :
    Nat :=
  Nat.add ec59007_1512_1_1086 ec59007_1512_1_919

@[reducible] noncomputable def ec59007_1512_1_1495 :
    Nat :=
  Nat.add ec59007_1512_1_1020 ec59007_1512_1_980

@[reducible] noncomputable def ec59007_1512_1_1496 :
    Nat :=
  Nat.add ec59007_1512_1_918 ec59007_1512_1_1086

@[reducible] noncomputable def ec59007_1512_1_1497 :
    Nat :=
  Nat.add ec59007_1512_1_1027 ec59007_1512_1_988

@[reducible] noncomputable def ec59007_1512_1_1498 :
    Nat :=
  Nat.add ec59007_1512_1_984 ec59007_1512_1_1022

@[reducible] noncomputable def ec59007_1512_1_1502 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_1505 :
    Nat :=
  Nat.add ec59007_1512_1_1028 ec59007_1512_1_1002

@[reducible] noncomputable def ec59007_1512_1_1506 :
    Nat :=
  Nat.add ec59007_1512_1_1051 ec59007_1512_1_997

@[reducible] noncomputable def ec59007_1512_1_1509 :
    Nat :=
  Nat.add ec59007_1512_1_1036 ec59007_1512_1_1004

@[reducible] noncomputable def ec59007_1512_1_1510 :
    Nat :=
  Nat.add ec59007_1512_1_992 ec59007_1512_1_1049

@[reducible] noncomputable def ec59007_1512_1_1511 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec59007_1512_1_151 (ec59007_1512_1_581 p r) (ec59007_1512_1_1347 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_1512 :
    Nat :=
  ec59007_1512_1_28 ec59007_1512_1_1493

@[reducible] noncomputable def ec59007_1512_1_1513 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 196607)) ec59007_1512_1_1497

@[reducible] noncomputable def ec59007_1512_1_1514 :
    Nat :=
  ec59007_1512_1_23 ec59007_1512_1_1491

@[reducible] noncomputable def ec59007_1512_1_1515 :
    Nat :=
  ec59007_1512_1_8 ec59007_1512_1_1496

@[reducible] noncomputable def ec59007_1512_1_1516 :
    Nat :=
  ec59007_1512_1_12 ec59007_1512_1_1509

@[reducible] noncomputable def ec59007_1512_1_1517 :
    Nat :=
  ec59007_1512_1_12 ec59007_1512_1_1505

@[reducible] noncomputable def ec59007_1512_1_1519 :
    Nat :=
  Nat.add ec59007_1512_1_1138 ec59007_1512_1_919

@[reducible] noncomputable def ec59007_1512_1_1520 :
    Nat :=
  Nat.add ec59007_1512_1_1050 ec59007_1512_1_1034

@[reducible] noncomputable def ec59007_1512_1_1521 :
    Nat :=
  Nat.add ec59007_1512_1_1066 ec59007_1512_1_1021

@[reducible] noncomputable def ec59007_1512_1_1522 :
    Nat :=
  Nat.add ec59007_1512_1_967 ec59007_1512_1_1123

@[reducible] noncomputable def ec59007_1512_1_1523 :
    Nat :=
  Nat.add ec59007_1512_1_960 ec59007_1512_1_1125

@[reducible] noncomputable def ec59007_1512_1_1524 :
    Nat :=
  Nat.add ec59007_1512_1_1067 ec59007_1512_1_1023

@[reducible] noncomputable def ec59007_1512_1_1525 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1520

@[reducible] noncomputable def ec59007_1512_1_1527 :
    Nat :=
  Nat.add ec59007_1512_1_1084 ec59007_1512_1_1025

@[reducible] noncomputable def ec59007_1512_1_1528 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1522

@[reducible] noncomputable def ec59007_1512_1_1529 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1523

@[reducible] noncomputable def ec59007_1512_1_1530 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1524

@[reducible] noncomputable def ec59007_1512_1_1531 :
    Nat :=
  Nat.add ec59007_1512_1_1108 ec59007_1512_1_1030

@[reducible] noncomputable def ec59007_1512_1_1532 :
    Nat :=
  Nat.add ec59007_1512_1_969 ec59007_1512_1_1147

@[reducible] noncomputable def ec59007_1512_1_1533 :
    Nat :=
  Nat.add ec59007_1512_1_1083 ec59007_1512_1_1055

@[reducible] noncomputable def ec59007_1512_1_1534 :
    Nat :=
  Nat.add ec59007_1512_1_1090 ec59007_1512_1_1046

@[reducible] noncomputable def ec59007_1512_1_1538 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_382 (ec59007_1512_1_185 d) (ec59007_1512_1_1482 p)

@[reducible] noncomputable def ec59007_1512_1_1539 :
    Nat :=
  Nat.add ec59007_1512_1_1093 ec59007_1512_1_1069

@[reducible] noncomputable def ec59007_1512_1_1540 :
    Nat :=
  Nat.add ec59007_1512_1_1116 ec59007_1512_1_1021

@[reducible] noncomputable def ec59007_1512_1_1541 :
    Nat :=
  Nat.add ec59007_1512_1_1048 ec59007_1512_1_1105

@[reducible] noncomputable def ec59007_1512_1_1542 :
    Nat :=
  Nat.add ec59007_1512_1_979 ec59007_1512_1_1144

@[reducible] noncomputable def ec59007_1512_1_1543 :
    Nat :=
  Nat.add ec59007_1512_1_990 ec59007_1512_1_1143

@[reducible] noncomputable def ec59007_1512_1_1544 :
    Nat :=
  Nat.add ec59007_1512_1_1085 ec59007_1512_1_1071

@[reducible] noncomputable def ec59007_1512_1_1545 :
    Nat :=
  ec59007_1512_1_33 ec59007_1512_1_1534

@[reducible] noncomputable def ec59007_1512_1_1546 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1533

@[reducible] noncomputable def ec59007_1512_1_1547 :
    Nat :=
  Nat.add ec59007_1512_1_1129 ec59007_1512_1_1025

@[reducible] noncomputable def ec59007_1512_1_1548 :
    Nat :=
  Nat.add ec59007_1512_1_1157 ec59007_1512_1_991

@[reducible] noncomputable def ec59007_1512_1_1549 :
    Nat :=
  Nat.add ec59007_1512_1_1072 ec59007_1512_1_1098

@[reducible] noncomputable def ec59007_1512_1_1550 :
    Nat :=
  Nat.add ec59007_1512_1_1163 ec59007_1512_1_980

@[reducible] noncomputable def ec59007_1512_1_1551 :
    Nat :=
  Nat.add ec59007_1512_1_986 ec59007_1512_1_1157

@[reducible] noncomputable def ec59007_1512_1_1552 :
    Nat :=
  Nat.add ec59007_1512_1_1131 ec59007_1512_1_1021

@[reducible] noncomputable def ec59007_1512_1_1553 :
    Nat :=
  Nat.add ec59007_1512_1_993 ec59007_1512_1_1163

@[reducible] noncomputable def ec59007_1512_1_1554 :
    Nat :=
  ec59007_1512_1_1 ec59007_1512_1_1539

@[reducible] noncomputable def ec59007_1512_1_1555 :
    Nat :=
  ec59007_1512_1_33 ec59007_1512_1_1544

@[reducible] noncomputable def ec59007_1512_1_1556 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1543

@[reducible] noncomputable def ec59007_1512_1_1557 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1542

@[reducible] noncomputable def ec59007_1512_1_1558 :
    Nat :=
  ec59007_1512_1_33 ec59007_1512_1_1541

@[reducible] noncomputable def ec59007_1512_1_1559 :
    Nat :=
  Nat.add ec59007_1512_1_1170 ec59007_1512_1_997

@[reducible] noncomputable def ec59007_1512_1_1560 :
    Nat :=
  Nat.add ec59007_1512_1_983 ec59007_1512_1_1170

@[reducible] noncomputable def ec59007_1512_1_1561 :
    Nat :=
  ec59007_1512_1_17 ec59007_1512_1_1553

@[reducible] noncomputable def ec59007_1512_1_1562 :
    Nat :=
  ec59007_1512_1_33 ec59007_1512_1_1549

@[reducible] noncomputable def ec59007_1512_1_1563 :
    Nat :=
  ec59007_1512_1_8 ec59007_1512_1_1551

@[reducible] noncomputable def ec59007_1512_1_1566 :
    Nat :=
  ec59007_1512_1_17 ec59007_1512_1_1560

@[reducible] noncomputable def ec59007_1512_1_1567 :
    Nat :=
  Nat.add ec59007_1512_1_1203 ec59007_1512_1_991

@[reducible] noncomputable def ec59007_1512_1_1568 :
    Nat :=
  Nat.add ec59007_1512_1_1216 ec59007_1512_1_980

@[reducible] noncomputable def ec59007_1512_1_1569 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_382 (ec59007_1512_1_453 p d) (ec59007_1512_1_1482 p)

@[reducible] noncomputable def ec59007_1512_1_1570 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_318) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_318 (ec59007_1512_1_533 p) (ec59007_1512_1_1462 p r)

@[reducible] noncomputable def ec59007_1512_1_1571 :
    Nat :=
  Nat.add ec59007_1512_1_1243 ec59007_1512_1_963

@[reducible] noncomputable def ec59007_1512_1_1572 :
    Nat :=
  Nat.add ec59007_1512_1_1345 ec59007_1512_1_862

@[reducible] noncomputable def ec59007_1512_1_1573 :
    Nat :=
  Nat.add ec59007_1512_1_1223 ec59007_1512_1_997

@[reducible] noncomputable def ec59007_1512_1_1574 :
    Nat :=
  Nat.add ec59007_1512_1_1185 ec59007_1512_1_1056

@[reducible] noncomputable def ec59007_1512_1_1575 :
    Nat :=
  Nat.add ec59007_1512_1_925 ec59007_1512_1_1300

@[reducible] noncomputable def ec59007_1512_1_1576 :
    Nat :=
  Nat.add ec59007_1512_1_1007 ec59007_1512_1_1225

@[reducible] noncomputable def ec59007_1512_1_1577 :
    Nat :=
  Nat.add ec59007_1512_1_1137 ec59007_1512_1_1112

@[reducible] noncomputable def ec59007_1512_1_1578 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1572

@[reducible] noncomputable def ec59007_1512_1_1579 :
    Nat :=
  Nat.add ec59007_1512_1_1186 ec59007_1512_1_1063

@[reducible] noncomputable def ec59007_1512_1_1580 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_308) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_308 (ec59007_1512_1_451 r) (ec59007_1512_1_1489 p r c)

@[reducible] noncomputable def ec59007_1512_1_1581 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec59007_1512_1_243) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec59007_1512_1_243 (ec59007_1512_1_423 p c) (ec59007_1512_1_1511 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_1582 :
    Nat :=
  ec59007_1512_1_22 ec59007_1512_1_1577

@[reducible] noncomputable def ec59007_1512_1_1583 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1574

@[reducible] noncomputable def ec59007_1512_1_1584 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1576

@[reducible] noncomputable def ec59007_1512_1_1585 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1575

@[reducible] noncomputable def ec59007_1512_1_1586 :
    Nat :=
  Nat.add ec59007_1512_1_1114 ec59007_1512_1_1159

@[reducible] noncomputable def ec59007_1512_1_1587 :
    Nat :=
  Nat.add ec59007_1512_1_1121 ec59007_1512_1_1164

@[reducible] noncomputable def ec59007_1512_1_1588 :
    Nat :=
  Nat.add ec59007_1512_1_1361 ec59007_1512_1_880

@[reducible] noncomputable def ec59007_1512_1_1589 :
    Nat :=
  Nat.add ec59007_1512_1_1115 ec59007_1512_1_1165

@[reducible] noncomputable def ec59007_1512_1_1591 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1579

@[reducible] noncomputable def ec59007_1512_1_1592 :
    Nat :=
  Nat.add ec59007_1512_1_1178 ec59007_1512_1_1118

@[reducible] noncomputable def ec59007_1512_1_1593 :
    Nat :=
  Nat.add ec59007_1512_1_1171 ec59007_1512_1_1111

@[reducible] noncomputable def ec59007_1512_1_1594 :
    Nat :=
  Nat.add ec59007_1512_1_1045 ec59007_1512_1_1241

@[reducible] noncomputable def ec59007_1512_1_1595 :
    Nat :=
  Nat.add ec59007_1512_1_940 ec59007_1512_1_1336

@[reducible] noncomputable def ec59007_1512_1_1596 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1587

@[reducible] noncomputable def ec59007_1512_1_1597 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1588

@[reducible] noncomputable def ec59007_1512_1_1598 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1586

@[reducible] noncomputable def ec59007_1512_1_1599 :
    Nat :=
  ec59007_1512_1_22 ec59007_1512_1_1589

@[reducible] noncomputable def ec59007_1512_1_1600 :
    Nat :=
  Nat.add ec59007_1512_1_1166 ec59007_1512_1_1153

@[reducible] noncomputable def ec59007_1512_1_1601 :
    Nat :=
  Nat.add ec59007_1512_1_1149 ec59007_1512_1_1158

@[reducible] noncomputable def ec59007_1512_1_1602 :
    Nat :=
  Nat.add ec59007_1512_1_1160 ec59007_1512_1_1145

@[reducible] noncomputable def ec59007_1512_1_1603 :
    Nat :=
  Nat.add ec59007_1512_1_1154 ec59007_1512_1_1156

@[reducible] noncomputable def ec59007_1512_1_1604 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1595

@[reducible] noncomputable def ec59007_1512_1_1605 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1594

@[reducible] noncomputable def ec59007_1512_1_1606 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1592

@[reducible] noncomputable def ec59007_1512_1_1607 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1593

@[reducible] noncomputable def ec59007_1512_1_1608 :
    Nat :=
  Nat.add ec59007_1512_1_1000 ec59007_1512_1_1327

@[reducible] noncomputable def ec59007_1512_1_1609 :
    Nat :=
  Nat.add ec59007_1512_1_1168 ec59007_1512_1_1146

@[reducible] noncomputable def ec59007_1512_1_1610 :
    Nat :=
  ec59007_1512_1_41 ec59007_1512_1_1602

@[reducible] noncomputable def ec59007_1512_1_1611 :
    Nat :=
  ec59007_1512_1_1 ec59007_1512_1_1600

@[reducible] noncomputable def ec59007_1512_1_1612 :
    Nat :=
  Nat.add ec59007_1512_1_1124 ec59007_1512_1_1229

@[reducible] noncomputable def ec59007_1512_1_1613 :
    Nat :=
  Nat.add ec59007_1512_1_1130 ec59007_1512_1_1207

@[reducible] noncomputable def ec59007_1512_1_1614 :
    Nat :=
  Nat.add ec59007_1512_1_1126 ec59007_1512_1_1222

@[reducible] noncomputable def ec59007_1512_1_1615 :
    Nat :=
  Nat.add ec59007_1512_1_1142 ec59007_1512_1_1193

@[reducible] noncomputable def ec59007_1512_1_1616 :
    Nat :=
  Nat.add ec59007_1512_1_1128 ec59007_1512_1_1218

@[reducible] noncomputable def ec59007_1512_1_1617 :
    Nat :=
  Nat.add ec59007_1512_1_1181 ec59007_1512_1_1161

@[reducible] noncomputable def ec59007_1512_1_1618 :
    Nat :=
  ec59007_1512_1_31 ec59007_1512_1_1609

@[reducible] noncomputable def ec59007_1512_1_1619 :
    Nat :=
  ec59007_1512_1_12 ec59007_1512_1_1608

@[reducible] noncomputable def ec59007_1512_1_1620 :
    Nat :=
  Nat.add ec59007_1512_1_1011 ec59007_1512_1_1352

@[reducible] noncomputable def ec59007_1512_1_1621 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1616

@[reducible] noncomputable def ec59007_1512_1_1622 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1612

@[reducible] noncomputable def ec59007_1512_1_1623 :
    Nat :=
  ec59007_1512_1_41 ec59007_1512_1_1617

@[reducible] noncomputable def ec59007_1512_1_1624 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1613

@[reducible] noncomputable def ec59007_1512_1_1625 :
    Nat :=
  ec59007_1512_1_31 ec59007_1512_1_1615

@[reducible] noncomputable def ec59007_1512_1_1626 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1614

@[reducible] noncomputable def ec59007_1512_1_1627 :
    Nat :=
  Nat.add ec59007_1512_1_894 ec59007_1512_1_1419

@[reducible] noncomputable def ec59007_1512_1_1629 :
    Nat :=
  Nat.add ec59007_1512_1_1042 ec59007_1512_1_1333

@[reducible] noncomputable def ec59007_1512_1_1630 :
    Nat :=
  Nat.add ec59007_1512_1_1292 ec59007_1512_1_1104

@[reducible] noncomputable def ec59007_1512_1_1634 :
    Nat :=
  Nat.add ec59007_1512_1_1403 ec59007_1512_1_928

@[reducible] noncomputable def ec59007_1512_1_1635 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Nat → OAI.NumberTheory.ABC.Effective.Params.Label p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)

@[reducible] noncomputable def ec59007_1512_1_1637 :
    Nat :=
  ec59007_1512_1_12 ec59007_1512_1_1620

@[reducible] noncomputable def ec59007_1512_1_1640 :
    Nat :=
  Nat.add ec59007_1512_1_1357 ec59007_1512_1_1059

@[reducible] noncomputable def ec59007_1512_1_1641 :
    Nat :=
  Nat.add ec59007_1512_1_995 ec59007_1512_1_1382

@[reducible] noncomputable def ec59007_1512_1_1642 :
    Nat :=
  Nat.add ec59007_1512_1_1213 ec59007_1512_1_1176

@[reducible] noncomputable def ec59007_1512_1_1643 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1630

@[reducible] noncomputable def ec59007_1512_1_1644 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1629

@[reducible] noncomputable def ec59007_1512_1_1645 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1634

@[reducible] noncomputable def ec59007_1512_1_1646 :
    Nat :=
  Nat.add ec59007_1512_1_1210 ec59007_1512_1_1187

@[reducible] noncomputable def ec59007_1512_1_1647 :
    Nat :=
  Nat.add ec59007_1512_1_1214 ec59007_1512_1_1191

@[reducible] noncomputable def ec59007_1512_1_1648 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_351) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) ↦ ec59007_1512_1_410 (ec59007_1512_1_185 d) (ec59007_1512_1_1569 p d)

@[reducible] noncomputable def ec59007_1512_1_1649 :
    Nat :=
  Nat.add ec59007_1512_1_1101 ec59007_1512_1_1324

@[reducible] noncomputable def ec59007_1512_1_1650 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_319) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_319 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1483 p)

@[reducible] noncomputable def ec59007_1512_1_1651 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1642

@[reducible] noncomputable def ec59007_1512_1_1652 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1641

@[reducible] noncomputable def ec59007_1512_1_1653 :
    Nat :=
  Nat.add ec59007_1512_1_915 ec59007_1512_1_1439

@[reducible] noncomputable def ec59007_1512_1_1654 :
    Nat :=
  Nat.add ec59007_1512_1_1410 ec59007_1512_1_994

@[reducible] noncomputable def ec59007_1512_1_1655 :
    Nat :=
  Nat.add ec59007_1512_1_1238 ec59007_1512_1_1179

@[reducible] noncomputable def ec59007_1512_1_1656 :
    Nat :=
  Nat.add ec59007_1512_1_1177 ec59007_1512_1_1245

@[reducible] noncomputable def ec59007_1512_1_1657 :
    Nat :=
  ec59007_1512_1_13 ec59007_1512_1_1647

@[reducible] noncomputable def ec59007_1512_1_1658 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1649

@[reducible] noncomputable def ec59007_1512_1_1659 :
    Nat :=
  ec59007_1512_1_22 ec59007_1512_1_1646

@[reducible] noncomputable def ec59007_1512_1_1661 :
    Nat :=
  Nat.add ec59007_1512_1_1257 ec59007_1512_1_1172

@[reducible] noncomputable def ec59007_1512_1_1662 :
    Nat :=
  Nat.add ec59007_1512_1_1132 ec59007_1512_1_1319

@[reducible] noncomputable def ec59007_1512_1_1663 :
    Nat :=
  Nat.add ec59007_1512_1_1215 ec59007_1512_1_1226

@[reducible] noncomputable def ec59007_1512_1_1664 :
    Nat :=
  Nat.add ec59007_1512_1_1190 ec59007_1512_1_1242

@[reducible] noncomputable def ec59007_1512_1_1665 :
    Nat :=
  Nat.add ec59007_1512_1_1227 ec59007_1512_1_1212

@[reducible] noncomputable def ec59007_1512_1_1666 :
    Nat :=
  Nat.add ec59007_1512_1_1113 ec59007_1512_1_1337

@[reducible] noncomputable def ec59007_1512_1_1667 :
    Nat :=
  Nat.add ec59007_1512_1_1220 ec59007_1512_1_1228

@[reducible] noncomputable def ec59007_1512_1_1668 :
    Nat :=
  Nat.add ec59007_1512_1_1194 ec59007_1512_1_1236

@[reducible] noncomputable def ec59007_1512_1_1669 :
    Nat :=
  Nat.add ec59007_1512_1_1265 ec59007_1512_1_1173

@[reducible] noncomputable def ec59007_1512_1_1670 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1655

@[reducible] noncomputable def ec59007_1512_1_1671 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1654

@[reducible] noncomputable def ec59007_1512_1_1672 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1656

@[reducible] noncomputable def ec59007_1512_1_1673 :
    Nat :=
  Nat.add ec59007_1512_1_1423 ec59007_1512_1_978

@[reducible] noncomputable def ec59007_1512_1_1674 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1662

@[reducible] noncomputable def ec59007_1512_1_1675 :
    Nat :=
  ec59007_1512_1_13 ec59007_1512_1_1665

@[reducible] noncomputable def ec59007_1512_1_1676 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1669

@[reducible] noncomputable def ec59007_1512_1_1677 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1661

@[reducible] noncomputable def ec59007_1512_1_1678 :
    Nat :=
  ec59007_1512_1_13 ec59007_1512_1_1664

@[reducible] noncomputable def ec59007_1512_1_1679 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1666

@[reducible] noncomputable def ec59007_1512_1_1680 :
    Nat :=
  ec59007_1512_1_22 ec59007_1512_1_1668

@[reducible] noncomputable def ec59007_1512_1_1681 :
    Nat :=
  Nat.add ec59007_1512_1_1232 ec59007_1512_1_1244

@[reducible] noncomputable def ec59007_1512_1_1682 :
    Nat :=
  Nat.add ec59007_1512_1_1065 ec59007_1512_1_1392

@[reducible] noncomputable def ec59007_1512_1_1683 :
    Nat :=
  Nat.add ec59007_1512_1_1205 ec59007_1512_1_1255

@[reducible] noncomputable def ec59007_1512_1_1684 :
    Nat :=
  Nat.add ec59007_1512_1_1407 ec59007_1512_1_1058

@[reducible] noncomputable def ec59007_1512_1_1685 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1673

@[reducible] noncomputable def ec59007_1512_1_1686 :
    Nat :=
  Nat.add ec59007_1512_1_1258 ec59007_1512_1_1224

@[reducible] noncomputable def ec59007_1512_1_1687 :
    Nat :=
  Nat.add ec59007_1512_1_1174 ec59007_1512_1_1316

@[reducible] noncomputable def ec59007_1512_1_1688 :
    Nat :=
  Nat.add ec59007_1512_1_1395 ec59007_1512_1_1091

@[reducible] noncomputable def ec59007_1512_1_1689 :
    Nat :=
  Nat.add ec59007_1512_1_1256 ec59007_1512_1_1234

@[reducible] noncomputable def ec59007_1512_1_1690 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec59007_1512_1_1684

@[reducible] noncomputable def ec59007_1512_1_1691 :
    Nat :=
  ec59007_1512_1_1 ec59007_1512_1_1682

@[reducible] noncomputable def ec59007_1512_1_1692 :
    Nat :=
  ec59007_1512_1_13 ec59007_1512_1_1683

@[reducible] noncomputable def ec59007_1512_1_1693 :
    Nat :=
  Nat.add ec59007_1512_1_1339 ec59007_1512_1_1169

@[reducible] noncomputable def ec59007_1512_1_1694 :
    Nat :=
  Nat.add ec59007_1512_1_1204 ec59007_1512_1_1309

@[reducible] noncomputable def ec59007_1512_1_1695 :
    Nat :=
  Nat.add ec59007_1512_1_1221 ec59007_1512_1_1296

@[reducible] noncomputable def ec59007_1512_1_1696 :
    Nat :=
  Nat.add ec59007_1512_1_1231 ec59007_1512_1_1294

@[reducible] noncomputable def ec59007_1512_1_1697 :
    Nat :=
  ec59007_1512_1_31 ec59007_1512_1_1689

@[reducible] noncomputable def ec59007_1512_1_1698 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1687

@[reducible] noncomputable def ec59007_1512_1_1699 :
    Nat :=
  ec59007_1512_1_31 ec59007_1512_1_1686

@[reducible] noncomputable def ec59007_1512_1_1700 :
    Nat :=
  Nat.add ec59007_1512_1_1413 ec59007_1512_1_1082

@[reducible] noncomputable def ec59007_1512_1_1701 :
    Nat :=
  Nat.add ec59007_1512_1_950 ec59007_1512_1_1479

@[reducible] noncomputable def ec59007_1512_1_1702 :
    Nat :=
  Nat.add ec59007_1512_1_1474 ec59007_1512_1_989

@[reducible] noncomputable def ec59007_1512_1_1703 :
    Nat :=
  Nat.add ec59007_1512_1_1472 ec59007_1512_1_981

@[reducible] noncomputable def ec59007_1512_1_1704 :
    Nat :=
  Nat.add ec59007_1512_1_1289 ec59007_1512_1_1235

@[reducible] noncomputable def ec59007_1512_1_1705 :
    Nat :=
  Nat.add ec59007_1512_1_1469 ec59007_1512_1_996

@[reducible] noncomputable def ec59007_1512_1_1706 :
    Nat :=
  ec59007_1512_1_31 ec59007_1512_1_1695

@[reducible] noncomputable def ec59007_1512_1_1707 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_325) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_325 (ec59007_1512_1_822 p) (ec59007_1512_1_1481 p)

@[reducible] noncomputable def ec59007_1512_1_1708 :
    Nat :=
  ec59007_1512_1_31 ec59007_1512_1_1696

@[reducible] noncomputable def ec59007_1512_1_1709 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1693

@[reducible] noncomputable def ec59007_1512_1_1710 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1694

@[reducible] noncomputable def ec59007_1512_1_1711 :
    Nat :=
  Nat.add ec59007_1512_1_1364 ec59007_1512_1_1175

@[reducible] noncomputable def ec59007_1512_1_1712 :
    Nat :=
  Nat.add ec59007_1512_1_1417 ec59007_1512_1_1110

@[reducible] noncomputable def ec59007_1512_1_1713 :
    Nat :=
  Nat.add ec59007_1512_1_1047 ec59007_1512_1_1448

@[reducible] noncomputable def ec59007_1512_1_1714 :
    Nat :=
  Nat.add ec59007_1512_1_1239 ec59007_1512_1_1299

@[reducible] noncomputable def ec59007_1512_1_1715 :
    Nat :=
  Nat.add ec59007_1512_1_1465 ec59007_1512_1_1003

@[reducible] noncomputable def ec59007_1512_1_1716 :
    Nat :=
  Nat.add ec59007_1512_1_1366 ec59007_1512_1_1180

@[reducible] noncomputable def ec59007_1512_1_1717 :
    Nat :=
  Nat.add ec59007_1512_1_1264 ec59007_1512_1_1291

@[reducible] noncomputable def ec59007_1512_1_1718 :
    Nat :=
  Nat.add ec59007_1512_1_1134 ec59007_1512_1_1396

@[reducible] noncomputable def ec59007_1512_1_1719 :
    Nat :=
  ec59007_1512_1_31 ec59007_1512_1_1704

@[reducible] noncomputable def ec59007_1512_1_1720 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1702

@[reducible] noncomputable def ec59007_1512_1_1721 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1705

@[reducible] noncomputable def ec59007_1512_1_1722 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1703

@[reducible] noncomputable def ec59007_1512_1_1723 :
    Nat :=
  Nat.add ec59007_1512_1_1301 ec59007_1512_1_1261

@[reducible] noncomputable def ec59007_1512_1_1724 :
    Nat :=
  Nat.add ec59007_1512_1_1308 ec59007_1512_1_1260

@[reducible] noncomputable def ec59007_1512_1_1726 :
    Nat :=
  Nat.add ec59007_1512_1_1303 ec59007_1512_1_1250

@[reducible] noncomputable def ec59007_1512_1_1727 :
    Nat :=
  Nat.add ec59007_1512_1_1414 ec59007_1512_1_1117

@[reducible] noncomputable def ec59007_1512_1_1728 :
    Nat :=
  Nat.add ec59007_1512_1_1073 ec59007_1512_1_1442

@[reducible] noncomputable def ec59007_1512_1_1729 :
    Nat :=
  Nat.add ec59007_1512_1_1064 ec59007_1512_1_1449

@[reducible] noncomputable def ec59007_1512_1_1730 :
    Nat :=
  ec59007_1512_1_39 ec59007_1512_1_1718

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end


