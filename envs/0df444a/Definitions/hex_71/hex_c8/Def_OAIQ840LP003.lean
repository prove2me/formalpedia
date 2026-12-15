-- Prove2me | Definitions.hex_71.hex_c8.Def_OAIQ840LP003
-- name    : OAIQ840LP003
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T14:31:30.673481+00:00
-- url     : https://prove2.me/theorems/71c8c13a-9f4e-5e0b-91ec-3cf5936df141
-- title:
--   Definitions bundle OAIQ840LP003 of the split of OpenAI, The conjectures of Leopoldt and Gross-Kuz'min
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure`, `OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials`, `OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt` and `OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog`, carved from OpenAI's openai/math development (OpenAI, *The conjectures of Leopoldt and Gross-Kuz'min*, OpenAI Math Release, December 11, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2145 declarations of OpenAI's Lean: 2144 definitions and 1 instance. The definitions and types are `OAI.NumberTheory.Transcendence.Mobile.Layout.M`, `OAI.NumberTheory.Transcendence.Mobile.Layout.bits`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_0`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_10`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_100`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1000`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1007`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_101`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1012`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1013`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_102`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1020`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1021`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1024`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1025`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1035`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1046`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1051`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1056`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1057`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1058`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1060`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1061`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1063`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1066`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1067`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1068`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1070`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1076`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_108`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1082`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_109`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1096`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_110`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1104`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1108`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1113`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1114`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1118`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_1125` and 2104 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Mobile_Carry`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Carry.lean), [`Transcendence_Mobile_Endpoint`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Endpoint.lean), [`Transcendence_Mobile_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Scales.lean).
--
--   **Imports.** It imports the bundles `OAIQ840LP000` and `OAIQ840LP001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ840LP007`, `OAIQ840LP008` and `OAIQ840LP009`; the statements `OAI.NumberTheory.Transcendence.Mobile.Layout.M_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Net.flat_expands`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Y_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.alphabet_cost`, `OAI.NumberTheory.Transcendence.Mobile.Layout.bit_size`, `OAI.NumberTheory.Transcendence.Mobile.Layout.bits_le_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.card_tile`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1282`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1298`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1300`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1311`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1319`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1322`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1328`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1330`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1332`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1334`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1342`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1343`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1350`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1354`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1356`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1358`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1359`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1361`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1363`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1366`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_200`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_28`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_664`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_782`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_896`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_909`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_913`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_916`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_919`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_920`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_921`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_924`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_926`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_927`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_929`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_941`, `OAI.NumberTheory.Transcendence.Mobile.Layout.format_volume`, `OAI.NumberTheory.Transcendence.Mobile.Layout.one_le_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.precision_room`, `OAI.NumberTheory.Transcendence.Mobile.Layout.quota_pos` and `OAI.NumberTheory.Transcendence.Mobile.Layout.sectors_quota`; the proofs of `OAI.NumberTheory.Transcendence.Mobile.Layout.Net.flat_expands`, `OAI.NumberTheory.Transcendence.Mobile.Layout.bit_size`, `OAI.NumberTheory.Transcendence.Mobile.Layout.card_tile`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1282`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1298`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1300`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1311`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1319`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1322`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1328`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1330`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1332`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1334`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1342`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1343`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1350`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1354`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1356`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1358`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1359`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1361`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1363`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_200`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_28`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_664`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_782`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_909`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_913`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_916`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_919`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_920`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_921`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_924`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_926`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_927`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_929`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_941`, `OAI.NumberTheory.Transcendence.Mobile.Layout.edge_le_deg`, `OAI.NumberTheory.Transcendence.Mobile.Layout.format_volume`, `OAI.NumberTheory.Transcendence.Mobile.Layout.quota_pos` and `OAI.NumberTheory.Transcendence.Mobile.Layout.sectors_quota`.
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross-Kuz'min, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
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
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_6d.hex_b3.Def_OAIQ840LP000
import Definitions.hex_01.hex_76.Def_OAIQ840LP001

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne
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

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

namespace Layout

variable {n : ℕ}

variable [NeZero n]

variable {e : Layout}

def tileEmb (e : Layout) (r) :
    e.Tile r ↪ ((e.B × e.B) ⊕ e.B → Box r) × e.Carry where
  toFun t := (Sum.elim (fun ij => box (t.frame_bnd.mat ij.1 ij.2))
    (fun i => box (t.carry_bnd i)), t.guess)
  inj' _ _ h :=
    Tile.ext (Units.ext (Matrix.ext fun i j =>
      congrArg Subtype.val (congrFun (congrArg Prod.fst h) (.inl (i,j)))))
    (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst h) (.inr i)))
    (congrArg Prod.snd h)

instance instFintypeTile : Fintype (e.Tile r) := Fintype.ofInjective _ (tileEmb e r).injective

end Layout

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint to rectangular endpoint degrees

This is the only change of gate format in the mobile obstruction.
We switch to separated degrees because the compiler strategy allows
independent port actions (and not general actions involving the memory).
Our gauge actions descend, in the appropriate direction, to the separated
degrees.

We use the convenience predicate `Down` on *joint* matrices. It senses
the Strategy applied to the formatted gate (passing to rectangular
degrees, transposing, and placing the memory).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor

variable (e : Layout)

abbrev M (d) := Mon e.Memory d

variable (R : Type) [CommRing R]

variable {e R}

variable {K : Type} {r a : ℝ}

/-! ## Endpoint transformations -/

/-! ## Defeat predicate -/

variable [NormedField K]
  [CharZero K]
  {t p : ℝ}
  {A B : e.FullMat K}

def volume (e : Layout) : ℝ := Fintype.card e.Full
def bits (e : Layout) : ℝ := Real.log e.volume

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

/-- The price-demonstration log bound. -/
def quota : ℝ := (e.k:ℝ)^10 * e.ℓ

@[reducible] noncomputable def ec99905_6225_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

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

@[reducible] noncomputable def ec99905_6225_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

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

@[reducible] noncomputable def ec99905_6225_1_44 :
    (X : Type) → Fintype X → Real :=
  fun (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_15 (ec99905_6225_1_0 X ec_h1)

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

@[reducible] noncomputable def ec99905_6225_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_81 :
    Real :=
  ec99905_6225_1_15 ec99905_6225_1_27

@[reducible] noncomputable def ec99905_6225_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_85 :
    (X : Type) → Fintype X → Real :=
  fun (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_44 X ec_h1)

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

@[reducible] noncomputable def ec99905_6225_1_192 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_6225_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) ec99905_6225_1_179

@[reducible] noncomputable def ec99905_6225_1_197 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_186 e)

@[reducible] noncomputable def ec99905_6225_1_202 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → (X : Type) → Fintype X → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_63 (ec99905_6225_1_44 X ec_h1) (ec99905_6225_1_75 e)

@[reducible] noncomputable def ec99905_6225_1_203 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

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

@[reducible] noncomputable def ec99905_6225_1_223 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_6225_1_203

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

@[reducible] noncomputable def ec99905_7019_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_7019_1_32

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

@[reducible] noncomputable def ec99905_7019_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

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

@[reducible] noncomputable def ec99905_8209_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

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

@[reducible] noncomputable def ec99905_8209_1_149 :
    Real :=
  @ec99905_8209_1_2 (@ec99905_8209_1_51 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec99905_8209_1_151 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_152 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)

@[reducible] noncomputable def ec99905_8209_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8209_1_86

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

@[reducible] noncomputable def ec99905_8209_1_411 :
    Real :=
  @ec99905_8209_1_2 (@ec99905_8209_1_51 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec99905_8209_1_420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_384

@[reducible] noncomputable def ec99905_8209_1_424 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_8209_1_437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_399

@[reducible] noncomputable def ec99905_8209_1_439 :
    Real :=
  Real.exp ec99905_8209_1_424

@[reducible] noncomputable def ec99905_8209_1_442 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_20 (ec99905_8209_1_389 e)

@[reducible] noncomputable def ec99905_8209_1_446 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8209_1_411

@[reducible] noncomputable def ec99905_8209_1_449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_420

@[reducible] noncomputable def ec99905_8209_1_472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_437

@[reducible] noncomputable def ec99905_8209_1_478 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8209_1_439

@[reducible] noncomputable def ec99905_8209_1_480 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_405 e ec99905_8209_1_58

@[reducible] noncomputable def ec99905_8209_1_481 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_111 ec99905_8209_1_148 (ec99905_8209_1_171 e)

@[reducible] noncomputable def ec99905_8209_1_487 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_8209_1_446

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

@[reducible] noncomputable def ec99905_8209_1_513 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec99905_8209_1_446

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

@[reducible] noncomputable def ec99905_8566_1_32 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_8566_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_30

@[reducible] noncomputable def ec99905_8566_1_35 :
    Real :=
  Real.exp ec99905_8566_1_32

@[reducible] noncomputable def ec99905_8566_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_33

@[reducible] noncomputable def ec99905_8566_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8566_1_35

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

@[reducible] noncomputable def ec99905_8828_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_13 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_8828_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10)

@[reducible] noncomputable def ec99905_8828_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_16

@[reducible] noncomputable def ec99905_8828_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_15

@[reducible] noncomputable def ec99905_8828_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_18

@[reducible] noncomputable def ec99905_8828_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec99905_8828_1_17

@[reducible] noncomputable def ec99905_8828_1_47 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)

@[reducible] noncomputable def ec99905_8828_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec99905_8828_1_23

@[reducible] noncomputable def ec99905_8828_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_8828_1_28

@[reducible] noncomputable def ec99905_8828_1_54 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_8828_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_8828_1_22

@[reducible] noncomputable def ec99905_8828_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_8828_1_27

@[reducible] noncomputable def ec99905_8828_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_11

@[reducible] noncomputable def ec99905_8828_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_20

@[reducible] noncomputable def ec99905_8828_1_66 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_12 (ec99905_8828_1_1 e)

@[reducible] noncomputable def ec99905_8828_1_72 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_12 (ec99905_8828_1_9 e)

@[reducible] noncomputable def ec99905_8828_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_45

@[reducible] noncomputable def ec99905_8828_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_8828_1_56

@[reducible] noncomputable def ec99905_8828_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_60

@[reducible] noncomputable def ec99905_8828_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_58

@[reducible] noncomputable def ec99905_8828_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_43

@[reducible] noncomputable def ec99905_8828_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_8828_1_52

@[reducible] noncomputable def ec99905_8828_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_42

@[reducible] noncomputable def ec99905_8828_1_91 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_8828_1_66 e)

@[reducible] noncomputable def ec99905_8828_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_93 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_66 e)

@[reducible] noncomputable def ec99905_8828_1_96 :
    Real :=
  @ec99905_8828_1_2 (@ec99905_8828_1_36 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec99905_8828_1_99 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_12 (ec99905_8828_1_54 e)

@[reducible] noncomputable def ec99905_8828_1_104 :
    Real :=
  @OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (⟨by decide⟩ : Nat.AtLeastTwo (4 + 1)))

@[reducible] noncomputable def ec99905_8828_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)

@[reducible] noncomputable def ec99905_8828_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec99905_8828_1_66 e)

@[reducible] noncomputable def ec99905_8828_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_74

@[reducible] noncomputable def ec99905_8828_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_76

@[reducible] noncomputable def ec99905_8828_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_8828_1_85

@[reducible] noncomputable def ec99905_8828_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_82

@[reducible] noncomputable def ec99905_8828_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_80

@[reducible] noncomputable def ec99905_8828_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_89

@[reducible] noncomputable def ec99905_8828_1_130 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_8828_1_109 e)

@[reducible] noncomputable def ec99905_8828_1_132 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8828_1_99 e)

@[reducible] noncomputable def ec99905_8828_1_133 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8828_1_109 e)

@[reducible] noncomputable def ec99905_8828_1_134 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_8828_1_93 e)

@[reducible] noncomputable def ec99905_8828_1_135 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_99 e)

@[reducible] noncomputable def ec99905_8828_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_8828_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_123

@[reducible] noncomputable def ec99905_8828_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_129

@[reducible] noncomputable def ec99905_8828_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_125

@[reducible] noncomputable def ec99905_8828_1_147 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348858913607680))

@[reducible] noncomputable def ec99905_8828_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_8828_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_119

@[reducible] noncomputable def ec99905_8828_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_127

@[reducible] noncomputable def ec99905_8828_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_8828_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29014219596964123914093895680))

@[reducible] noncomputable def ec99905_8828_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_145

@[reducible] noncomputable def ec99905_8828_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_139

@[reducible] noncomputable def ec99905_8828_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_143

@[reducible] noncomputable def ec99905_8828_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_154

@[reducible] noncomputable def ec99905_8828_1_166 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619440) (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619440))

@[reducible] noncomputable def ec99905_8828_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_152

@[reducible] noncomputable def ec99905_8828_1_174 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_78 (ec99905_8828_1_72 e)

@[reducible] noncomputable def ec99905_8828_1_175 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4178047632588158428539520576))

@[reducible] noncomputable def ec99905_8828_1_176 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290142196707511001997640128))

@[reducible] noncomputable def ec99905_8828_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_163

@[reducible] noncomputable def ec99905_8828_1_181 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_135 e) ec99905_8828_1_34

@[reducible] noncomputable def ec99905_8828_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_164

@[reducible] noncomputable def ec99905_8828_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_168

@[reducible] noncomputable def ec99905_8828_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_162

@[reducible] noncomputable def ec99905_8828_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_165

@[reducible] noncomputable def ec99905_8828_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_189

@[reducible] noncomputable def ec99905_8828_1_201 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_77 ec99905_8828_1_53 (ec99905_8828_1_54 e)

@[reducible] noncomputable def ec99905_8828_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_185

@[reducible] noncomputable def ec99905_8828_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_188

@[reducible] noncomputable def ec99905_8828_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_180

@[reducible] noncomputable def ec99905_8828_1_212 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_158 (ec99905_8828_1_72 e)

@[reducible] noncomputable def ec99905_8828_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_202

@[reducible] noncomputable def ec99905_8828_1_216 :
    Real :=
  @ec99905_8828_1_2 (@ec99905_8828_1_36 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_8828_1_59)))

@[reducible] noncomputable def ec99905_8828_1_217 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec99905_8828_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_204

@[reducible] noncomputable def ec99905_8828_1_220 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_174 e ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_207

@[reducible] noncomputable def ec99905_8828_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_199

@[reducible] noncomputable def ec99905_8828_1_227 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_12 (ec99905_8828_1_201 e)

@[reducible] noncomputable def ec99905_8828_1_229 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_12 (ec99905_8828_1_77 ec99905_8828_1_50 (ec99905_8828_1_54 e))

@[reducible] noncomputable def ec99905_8828_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_20 ec99905_8828_1_38 ec99905_8828_1_147

@[reducible] noncomputable def ec99905_8828_1_231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_15 ec99905_8828_1_38 ec99905_8828_1_156

@[reducible] noncomputable def ec99905_8828_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_225

@[reducible] noncomputable def ec99905_8828_1_235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_78 ec99905_8828_1_104 (ec99905_8828_1_66 e)

@[reducible] noncomputable def ec99905_8828_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_219

@[reducible] noncomputable def ec99905_8828_1_238 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8828_1_216

@[reducible] noncomputable def ec99905_8828_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_214

@[reducible] noncomputable def ec99905_8828_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_223

@[reducible] noncomputable def ec99905_8828_1_246 :
    Real :=
  @Inv.inv Real Real.instInv ec99905_8828_1_217

@[reducible] noncomputable def ec99905_8828_1_247 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_212 e ec99905_8828_1_44

@[reducible] noncomputable def ec99905_8828_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_241

@[reducible] noncomputable def ec99905_8828_1_250 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_78 ec99905_8828_1_100 (ec99905_8828_1_99 e)

@[reducible] noncomputable def ec99905_8828_1_251 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_8828_1_238

@[reducible] noncomputable def ec99905_8828_1_252 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_158 (ec99905_8828_1_66 e) ec99905_8828_1_48

@[reducible] noncomputable def ec99905_8828_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_234

@[reducible] noncomputable def ec99905_8828_1_255 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_212 e ec99905_8828_1_50

@[reducible] noncomputable def ec99905_8828_1_257 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_78 ec99905_8828_1_95 (ec99905_8828_1_99 e)

@[reducible] noncomputable def ec99905_8828_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_240

@[reducible] noncomputable def ec99905_8828_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_8828_1_238

@[reducible] noncomputable def ec99905_8828_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_237

@[reducible] noncomputable def ec99905_8828_1_266 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_11 ec99905_8828_1_61 (ec99905_8828_1_175 e)

@[reducible] noncomputable def ec99905_8828_1_267 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_8828_1_252 e)

@[reducible] noncomputable def ec99905_8828_1_268 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_16 ec99905_8828_1_61 (ec99905_8828_1_176 e)

@[reducible] noncomputable def ec99905_8828_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_8828_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_8828_1_28 ec99905_8828_1_110 ec99905_8828_1_155

@[reducible] noncomputable def ec99905_8828_1_274 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)

@[reducible] noncomputable def ec99905_8828_1_275 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_257 e)

@[reducible] noncomputable def ec99905_8828_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_254

@[reducible] noncomputable def ec99905_8828_1_277 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)

@[reducible] noncomputable def ec99905_8828_1_280 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)

@[reducible] noncomputable def ec99905_8828_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_263

@[reducible] noncomputable def ec99905_8828_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_249

@[reducible] noncomputable def ec99905_8828_1_283 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18) (ec99905_8828_1_255 e)

@[reducible] noncomputable def ec99905_8828_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_258

@[reducible] noncomputable def ec99905_8828_1_286 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_252 e)

@[reducible] noncomputable def ec99905_8828_1_290 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_267 e)

@[reducible] noncomputable def ec99905_8828_1_291 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_286 e)

@[reducible] noncomputable def ec99905_8828_1_292 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_276

@[reducible] noncomputable def ec99905_8828_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_281

@[reducible] noncomputable def ec99905_8828_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_284

@[reducible] noncomputable def ec99905_8828_1_296 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_77 (ec99905_8828_1_201 e) (ec99905_8828_1_9 e)

@[reducible] noncomputable def ec99905_8828_1_297 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_78 (ec99905_8828_1_227 e)

@[reducible] noncomputable def ec99905_8828_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_282

@[reducible] noncomputable def ec99905_8828_1_304 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) (nat_lit 1) (ec99905_8828_1_257 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804))

@[reducible] noncomputable def ec99905_8828_1_305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_295

@[reducible] noncomputable def ec99905_8828_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_294

@[reducible] noncomputable def ec99905_8828_1_310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_292

@[reducible] noncomputable def ec99905_8828_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_298

@[reducible] noncomputable def ec99905_8828_1_313 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_78 (ec99905_8828_1_255 e)

@[reducible] noncomputable def ec99905_8828_1_314 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_12 (ec99905_8828_1_296 e)

@[reducible] noncomputable def ec99905_8828_1_316 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_280 e) (ec99905_8828_1_47 e)

@[reducible] noncomputable def ec99905_8828_1_318 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_277 e) (ec99905_8828_1_47 e)

@[reducible] noncomputable def ec99905_8828_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_311

@[reducible] noncomputable def ec99905_8828_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_310

@[reducible] noncomputable def ec99905_8828_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_305

@[reducible] noncomputable def ec99905_8828_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_306

@[reducible] noncomputable def ec99905_8828_1_325 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_79 (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)

@[reducible] noncomputable def ec99905_8828_1_327 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_252 e) ec99905_8828_1_92

@[reducible] noncomputable def ec99905_8828_1_329 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_314 e)

@[reducible] noncomputable def ec99905_8828_1_330 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_93 e) ec99905_8828_1_251

@[reducible] noncomputable def ec99905_8828_1_331 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_78 (ec99905_8828_1_229 e) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_332 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_297 e (ec99905_8828_1_72 e)

@[reducible] noncomputable def ec99905_8828_1_333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_321

@[reducible] noncomputable def ec99905_8828_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_320

@[reducible] noncomputable def ec99905_8828_1_335 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_78 (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)

@[reducible] noncomputable def ec99905_8828_1_336 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_297 e ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_337 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_313 e (ec99905_8828_1_13 e)

@[reducible] noncomputable def ec99905_8828_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_319

@[reducible] noncomputable def ec99905_8828_1_339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_322

@[reducible] noncomputable def ec99905_8828_1_340 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_109 e) (ec99905_8828_1_275 e)

@[reducible] noncomputable def ec99905_8828_1_341 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e)

@[reducible] noncomputable def ec99905_8828_1_344 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8828_1_337 e)

@[reducible] noncomputable def ec99905_8828_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_334

@[reducible] noncomputable def ec99905_8828_1_346 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_337 e)

@[reducible] noncomputable def ec99905_8828_1_347 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_332 e)

@[reducible] noncomputable def ec99905_8828_1_348 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_333

@[reducible] noncomputable def ec99905_8828_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_339

@[reducible] noncomputable def ec99905_8828_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_338

@[reducible] noncomputable def ec99905_8828_1_351 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_60 ec99905_8828_1_110 ec99905_8828_1_230

@[reducible] noncomputable def ec99905_8828_1_352 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_335 e)

@[reducible] noncomputable def ec99905_8828_1_353 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_174 e (ec99905_8828_1_257 e)

@[reducible] noncomputable def ec99905_8828_1_354 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_313 e ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_350

@[reducible] noncomputable def ec99905_8828_1_356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_8828_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_8828_1_27 ec99905_8828_1_238 ec99905_8828_1_138

@[reducible] noncomputable def ec99905_8828_1_357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_345

@[reducible] noncomputable def ec99905_8828_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_348

@[reducible] noncomputable def ec99905_8828_1_359 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_349

@[reducible] noncomputable def ec99905_8828_1_360 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec99905_8828_1_335 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec99905_8828_1_361 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_353 e)

@[reducible] noncomputable def ec99905_8828_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_359

@[reducible] noncomputable def ec99905_8828_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_355

@[reducible] noncomputable def ec99905_8828_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_358

@[reducible] noncomputable def ec99905_8828_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_357

@[reducible] noncomputable def ec99905_8828_1_366 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_42 ec99905_8828_1_110 (ec99905_8828_1_268 e)

@[reducible] noncomputable def ec99905_8828_1_368 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_352 e) ec99905_8828_1_35

@[reducible] noncomputable def ec99905_8828_1_370 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_8828_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_8828_1_22 (ec99905_8828_1_286 e) ec99905_8828_1_151

@[reducible] noncomputable def ec99905_8828_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_365

@[reducible] noncomputable def ec99905_8828_1_372 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec99905_8828_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec99905_8828_1_17 (ec99905_8828_1_99 e) (ec99905_8828_1_304 e)

@[reducible] noncomputable def ec99905_8828_1_373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_364

@[reducible] noncomputable def ec99905_8828_1_374 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619440) ec99905_8828_1_18 (ec99905_8828_1_252 e) (ec99905_8828_1_166 e)

@[reducible] noncomputable def ec99905_8828_1_375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_363

@[reducible] noncomputable def ec99905_8828_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_362

@[reducible] noncomputable def ec99905_8828_1_382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_376

@[reducible] noncomputable def ec99905_8828_1_383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_375

@[reducible] noncomputable def ec99905_8828_1_384 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_373

@[reducible] noncomputable def ec99905_8828_1_387 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356

@[reducible] noncomputable def ec99905_8828_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_382

@[reducible] noncomputable def ec99905_8828_1_390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_384

@[reducible] noncomputable def ec99905_8828_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_383

@[reducible] noncomputable def ec99905_8828_1_398 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_174 e (ec99905_8828_1_336 e)

@[reducible] noncomputable def ec99905_8828_1_402 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_79 (ec99905_8828_1_325 e) ec99905_8828_1_96

@[reducible] noncomputable def ec99905_8828_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_391

@[reducible] noncomputable def ec99905_8828_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_389

@[reducible] noncomputable def ec99905_8828_1_414 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e)

@[reducible] noncomputable def ec99905_8828_1_419 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_411

@[reducible] noncomputable def ec99905_8828_1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_412

@[reducible] noncomputable def ec99905_8828_1_427 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_58 ec99905_8828_1_216 (ec99905_8828_1_266 e)

@[reducible] noncomputable def ec99905_8828_1_430 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_325 e) ec99905_8828_1_216

@[reducible] noncomputable def ec99905_8828_1_432 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_419

@[reducible] noncomputable def ec99905_8828_1_438 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_422

@[reducible] noncomputable def ec99905_8828_1_446 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_8828_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_8828_1_52 ec99905_8828_1_238 ec99905_8828_1_270

@[reducible] noncomputable def ec99905_8828_1_451 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_438

@[reducible] noncomputable def ec99905_8828_1_462 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_45) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619440) ec99905_8828_1_45 ec99905_8828_1_61 (ec99905_8828_1_374 e)

@[reducible] noncomputable def ec99905_8828_1_476 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_8828_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_8828_1_56 (ec99905_8828_1_93 e) (ec99905_8828_1_370 e)

@[reducible] noncomputable def ec99905_8828_1_497 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_346 e) ec99905_8828_1_262

@[reducible] noncomputable def ec99905_8828_1_502 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_78 (ec99905_8828_1_402 e) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_516 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec99905_8828_1_335 e) ec99905_8828_1_217

@[reducible] noncomputable def ec99905_8828_1_524 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_78 (ec99905_8828_1_335 e) ec99905_8828_1_246

@[reducible] noncomputable def ec99905_8828_1_539 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_524 e)

@[reducible] noncomputable def ec99905_8828_1_552 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)

@[reducible] noncomputable def ec99905_8828_1_560 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_89) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_89 ec99905_8828_1_216 (ec99905_8828_1_366 e)

@[reducible] noncomputable def ec99905_8828_1_641 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_8828_1_85) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_8828_1_85 (ec99905_8828_1_286 e) ec99905_8828_1_446

@[reducible] noncomputable def ec99905_8828_1_662 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_43) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_43 (ec99905_8828_1_539 e) ec99905_8828_1_231

@[reducible] noncomputable def ec99905_8828_1_664 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_80 (ec99905_8828_1_337 e) (ec99905_8828_1_427 e)

@[reducible] noncomputable def ec99905_8828_1_666 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_341 e (ec99905_8828_1_502 e)

@[reducible] noncomputable def ec99905_8828_1_678 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)

@[reducible] noncomputable def ec99905_8828_1_694 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_74) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619440) ec99905_8828_1_74 (ec99905_8828_1_346 e) (ec99905_8828_1_462 e)

@[reducible] noncomputable def ec99905_8828_1_695 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_79 (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)

@[reducible] noncomputable def ec99905_8828_1_712 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec99905_8828_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec99905_8828_1_23 (ec99905_8828_1_524 e) (ec99905_8828_1_360 e)

@[reducible] noncomputable def ec99905_8828_1_719 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_76) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_76 (ec99905_8828_1_539 e) ec99905_8828_1_351

@[reducible] noncomputable def ec99905_8828_1_720 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_127) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_127 (ec99905_8828_1_66 e) (ec99905_8828_1_664 e)

@[reducible] noncomputable def ec99905_8828_1_723 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_129 (ec99905_8828_1_337 e) (ec99905_8828_1_560 e)

@[reducible] noncomputable def ec99905_8828_1_728 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)

@[reducible] noncomputable def ec99905_8828_1_742 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_82 ec99905_8828_1_238 (ec99905_8828_1_662 e)

@[reducible] noncomputable def ec99905_8828_1_774 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_143) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_143 (ec99905_8828_1_66 e) (ec99905_8828_1_723 e)

@[reducible] noncomputable def ec99905_8828_1_785 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_695 e) (ec99905_8828_1_331 e)

@[reducible] noncomputable def ec99905_8828_1_791 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_119) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619440) ec99905_8828_1_119 (ec99905_8828_1_280 e) (ec99905_8828_1_694 e)

@[reducible] noncomputable def ec99905_8828_1_804 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_79 (ec99905_8828_1_695 e) (ec99905_8828_1_331 e)

@[reducible] noncomputable def ec99905_8828_1_810 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_123) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_123 ec99905_8828_1_238 (ec99905_8828_1_719 e)

@[reducible] noncomputable def ec99905_8828_1_812 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Prop :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8828_1_804 e)

@[reducible] noncomputable def ec99905_8828_1_814 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_804 e)

@[reducible] noncomputable def ec99905_8828_1_831 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_152) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619440) ec99905_8828_1_152 (ec99905_8828_1_47 e) (ec99905_8828_1_791 e)

@[reducible] noncomputable def ec99905_8828_1_840 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_125 (ec99905_8828_1_290 e) (ec99905_8828_1_742 e)

@[reducible] noncomputable def ec99905_8828_1_870 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_329 e) (ec99905_8828_1_814 e)

@[reducible] noncomputable def ec99905_8828_1_873 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_78 (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)

@[reducible] noncomputable def ec99905_8828_1_877 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_873 e)

@[reducible] noncomputable def ec99905_8828_1_882 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_139) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_139 (ec99905_8828_1_290 e) (ec99905_8828_1_810 e)

@[reducible] noncomputable def ec99905_8828_1_885 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_154) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_154 (ec99905_8828_1_502 e) (ec99905_8828_1_720 e)

@[reducible] noncomputable def ec99905_8828_1_901 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_168) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619440) ec99905_8828_1_168 (ec99905_8828_1_290 e) (ec99905_8828_1_831 e)

@[reducible] noncomputable def ec99905_8828_1_902 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_145) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_145 (ec99905_8828_1_252 e) (ec99905_8828_1_840 e)

@[reducible] noncomputable def ec99905_8828_1_912 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_164) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_164 (ec99905_8828_1_502 e) (ec99905_8828_1_774 e)

@[reducible] noncomputable def ec99905_8828_1_916 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e)

@[reducible] noncomputable def ec99905_8828_1_930 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_162) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_162 ec99905_8828_1_35 (ec99905_8828_1_902 e)

@[reducible] noncomputable def ec99905_8828_1_931 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_165) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_165 (ec99905_8828_1_229 e) (ec99905_8828_1_885 e)

@[reducible] noncomputable def ec99905_8828_1_932 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_163 (ec99905_8828_1_252 e) (ec99905_8828_1_882 e)

@[reducible] noncomputable def ec99905_8828_1_945 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_188) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_188 ec99905_8828_1_39 (ec99905_8828_1_930 e)

@[reducible] noncomputable def ec99905_8828_1_948 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_180 ec99905_8828_1_35 (ec99905_8828_1_932 e)

@[reducible] noncomputable def ec99905_8828_1_950 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_185) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_185 (ec99905_8828_1_229 e) (ec99905_8828_1_912 e)

@[reducible] noncomputable def ec99905_8828_1_958 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_189) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_189 (ec99905_8828_1_255 e) (ec99905_8828_1_931 e)

@[reducible] noncomputable def ec99905_8828_1_962 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_207) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_207 ec99905_8828_1_39 (ec99905_8828_1_948 e)

@[reducible] noncomputable def ec99905_8828_1_964 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_202) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_202 (ec99905_8828_1_13 e) (ec99905_8828_1_950 e)

@[reducible] noncomputable def ec99905_8828_1_973 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_199) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_199 (ec99905_8828_1_13 e) (ec99905_8828_1_958 e)

@[reducible] noncomputable def ec99905_8828_1_990 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_214) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_214 (ec99905_8828_1_346 e) (ec99905_8828_1_964 e)

@[reducible] noncomputable def ec99905_8828_1_992 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_225) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_225 (ec99905_8828_1_280 e) (ec99905_8828_1_973 e)

@[reducible] noncomputable def ec99905_8828_1_1002 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_234) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_234 (ec99905_8828_1_99 e) (ec99905_8828_1_992 e)

@[reducible] noncomputable def ec99905_8828_1_1006 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_240) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_240 (ec99905_8828_1_280 e) (ec99905_8828_1_990 e)

@[reducible] noncomputable def ec99905_8828_1_1014 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_258) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_258 (ec99905_8828_1_99 e) (ec99905_8828_1_1006 e)

@[reducible] noncomputable def ec99905_8828_1_1019 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_254 (ec99905_8828_1_402 e) (ec99905_8828_1_1002 e)

@[reducible] noncomputable def ec99905_8828_1_1020 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_204) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_204 (ec99905_8828_1_877 e) (ec99905_8828_1_945 e)

@[reducible] noncomputable def ec99905_8828_1_1024 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_223) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_223 (ec99905_8828_1_877 e) (ec99905_8828_1_962 e)

@[reducible] noncomputable def ec99905_8828_1_1027 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_284) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_284 (ec99905_8828_1_402 e) (ec99905_8828_1_1014 e)

@[reducible] noncomputable def ec99905_8828_1_1029 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_276) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_276 (ec99905_8828_1_250 e) (ec99905_8828_1_1019 e)

@[reducible] noncomputable def ec99905_8828_1_1030 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_219) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_219 (ec99905_8828_1_329 e) (ec99905_8828_1_1020 e)

@[reducible] noncomputable def ec99905_8828_1_1036 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_241) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_241 (ec99905_8828_1_329 e) (ec99905_8828_1_1024 e)

@[reducible] noncomputable def ec99905_8828_1_1038 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_295) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_295 (ec99905_8828_1_250 e) (ec99905_8828_1_1027 e)

@[reducible] noncomputable def ec99905_8828_1_1041 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_292) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_292 (ec99905_8828_1_325 e) (ec99905_8828_1_1029 e)

@[reducible] noncomputable def ec99905_8828_1_1046 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_305) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_305 (ec99905_8828_1_325 e) (ec99905_8828_1_1038 e)

@[reducible] noncomputable def ec99905_8828_1_1047 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_310) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_310 (ec99905_8828_1_235 e) (ec99905_8828_1_1041 e)

@[reducible] noncomputable def ec99905_8828_1_1052 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_321) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_321 (ec99905_8828_1_235 e) (ec99905_8828_1_1046 e)

@[reducible] noncomputable def ec99905_8828_1_1053 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_320) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_320 (ec99905_8828_1_290 e) (ec99905_8828_1_1047 e)

@[reducible] noncomputable def ec99905_8828_1_1054 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_237) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_237 (ec99905_8828_1_814 e) (ec99905_8828_1_1030 e)

@[reducible] noncomputable def ec99905_8828_1_1059 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_249) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_249 (ec99905_8828_1_814 e) (ec99905_8828_1_1036 e)

@[reducible] noncomputable def ec99905_8828_1_1062 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_263) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_263 (ec99905_8828_1_286 e) (ec99905_8828_1_1054 e)

@[reducible] noncomputable def ec99905_8828_1_1064 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_333) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_333 (ec99905_8828_1_290 e) (ec99905_8828_1_1052 e)

@[reducible] noncomputable def ec99905_8828_1_1065 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_334) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_334 (ec99905_8828_1_252 e) (ec99905_8828_1_1053 e)

@[reducible] noncomputable def ec99905_8828_1_1067 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_281) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_281 (ec99905_8828_1_93 e) (ec99905_8828_1_1062 e)

@[reducible] noncomputable def ec99905_8828_1_1068 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_282) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_282 (ec99905_8828_1_286 e) (ec99905_8828_1_1059 e)

@[reducible] noncomputable def ec99905_8828_1_1069 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_348) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_348 (ec99905_8828_1_252 e) (ec99905_8828_1_1064 e)

@[reducible] noncomputable def ec99905_8828_1_1070 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_298) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_298 (ec99905_8828_1_93 e) (ec99905_8828_1_1068 e)

@[reducible] noncomputable def ec99905_8828_1_1072 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_294) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_294 (ec99905_8828_1_352 e) (ec99905_8828_1_1067 e)

@[reducible] noncomputable def ec99905_8828_1_1075 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_311) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_311 (ec99905_8828_1_352 e) (ec99905_8828_1_1070 e)

@[reducible] noncomputable def ec99905_8828_1_1078 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_306) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_306 (ec99905_8828_1_277 e) (ec99905_8828_1_1072 e)

@[reducible] noncomputable def ec99905_8828_1_1079 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_345) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_345 (ec99905_8828_1_804 e) (ec99905_8828_1_1065 e)

@[reducible] noncomputable def ec99905_8828_1_1081 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_322 (ec99905_8828_1_47 e) (ec99905_8828_1_1078 e)

@[reducible] noncomputable def ec99905_8828_1_1082 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_319 (ec99905_8828_1_277 e) (ec99905_8828_1_1075 e)

@[reducible] noncomputable def ec99905_8828_1_1083 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_338) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_338 (ec99905_8828_1_47 e) (ec99905_8828_1_1082 e)

@[reducible] noncomputable def ec99905_8828_1_1084 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_339) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_339 (ec99905_8828_1_109 e) (ec99905_8828_1_1081 e)

@[reducible] noncomputable def ec99905_8828_1_1085 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_358 (ec99905_8828_1_804 e) (ec99905_8828_1_1069 e)

@[reducible] noncomputable def ec99905_8828_1_1088 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_350) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_350 (ec99905_8828_1_109 e) (ec99905_8828_1_1083 e)

@[reducible] noncomputable def ec99905_8828_1_1089 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_364) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_364 (ec99905_8828_1_47 e) (ec99905_8828_1_1085 e)

@[reducible] noncomputable def ec99905_8828_1_1091 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_349) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_349 (ec99905_8828_1_347 e) (ec99905_8828_1_1084 e)

@[reducible] noncomputable def ec99905_8828_1_1092 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_357) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_357 (ec99905_8828_1_695 e) (ec99905_8828_1_1079 e)

@[reducible] noncomputable def ec99905_8828_1_1094 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_355) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_355 (ec99905_8828_1_347 e) (ec99905_8828_1_1088 e)

@[reducible] noncomputable def ec99905_8828_1_1095 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_359) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_359 (ec99905_8828_1_346 e) (ec99905_8828_1_1091 e)

@[reducible] noncomputable def ec99905_8828_1_1096 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_365) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) ec99905_8828_1_365 (ec99905_8828_1_331 e) (ec99905_8828_1_1092 e)

@[reducible] noncomputable def ec99905_8828_1_1098 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_373) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_373 (ec99905_8828_1_695 e) (ec99905_8828_1_1089 e)

@[reducible] noncomputable def ec99905_8828_1_1099 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_363 (ec99905_8828_1_361 e) (ec99905_8828_1_1094 e)

@[reducible] noncomputable def ec99905_8828_1_1104 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)

@[reducible] noncomputable def ec99905_8828_1_1114 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_362) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_362 (ec99905_8828_1_280 e) (ec99905_8828_1_1095 e)

@[reducible] noncomputable def ec99905_8828_1_1117 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_375) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_375 (ec99905_8828_1_275 e) (ec99905_8828_1_1099 e)

@[reducible] noncomputable def ec99905_8828_1_1118 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_384) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) ec99905_8828_1_384 (ec99905_8828_1_331 e) (ec99905_8828_1_1098 e)

@[reducible] noncomputable def ec99905_8828_1_1120 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_376) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_376 (ec99905_8828_1_361 e) (ec99905_8828_1_1114 e)

@[reducible] noncomputable def ec99905_8828_1_1122 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)

@[reducible] noncomputable def ec99905_8828_1_1136 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_383 (ec99905_8828_1_135 e) (ec99905_8828_1_1117 e)

@[reducible] noncomputable def ec99905_8828_1_1138 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_382 (ec99905_8828_1_275 e) (ec99905_8828_1_1120 e)

@[reducible] noncomputable def ec99905_8828_1_1139 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_391) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_391 ec99905_8828_1_34 (ec99905_8828_1_1136 e)

@[reducible] noncomputable def ec99905_8828_1_1143 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_389 (ec99905_8828_1_135 e) (ec99905_8828_1_1138 e)

@[reducible] noncomputable def ec99905_8828_1_1144 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_411) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_411 ec99905_8828_1_37 (ec99905_8828_1_1139 e)

@[reducible] noncomputable def ec99905_8828_1_1146 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_412) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_412 ec99905_8828_1_34 (ec99905_8828_1_1143 e)

@[reducible] noncomputable def ec99905_8828_1_1147 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_419) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_419 ec99905_8828_1_31 (ec99905_8828_1_1144 e)

@[reducible] noncomputable def ec99905_8828_1_1149 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_422) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_422 ec99905_8828_1_37 (ec99905_8828_1_1146 e)

@[reducible] noncomputable def ec99905_8828_1_1153 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)

@[reducible] noncomputable def ec99905_8828_1_1166 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_438) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_438 ec99905_8828_1_31 (ec99905_8828_1_1149 e)

@[reducible] noncomputable def ec99905_8828_1_1174 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)

@[reducible] noncomputable def ec99905_9030_1_1 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_9030_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10)

@[reducible] noncomputable def ec99905_9030_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_7

@[reducible] noncomputable def ec99905_9030_1_16 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_1 e)

@[reducible] noncomputable def ec99905_9030_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec99905_9030_1_4

@[reducible] noncomputable def ec99905_9030_1_20 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_0 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_9030_1_21 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_0 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_9030_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_15

@[reducible] noncomputable def ec99905_9030_1_29 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_21 e)

@[reducible] noncomputable def ec99905_9030_1_32 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_20 e)

@[reducible] noncomputable def ec99905_9030_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_27

@[reducible] noncomputable def ec99905_9030_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_35

@[reducible] noncomputable def ec99905_9030_1_39 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) (nat_lit 1) ec99905_9030_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5529824084718000))

@[reducible] noncomputable def ec99905_9030_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_37

@[reducible] noncomputable def ec99905_9030_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_41

@[reducible] noncomputable def ec99905_9030_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_42

@[reducible] noncomputable def ec99905_9030_1_47 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_40 (ec99905_9030_1_21 e)

@[reducible] noncomputable def ec99905_9030_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_46

@[reducible] noncomputable def ec99905_9030_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec99905_9030_1_51 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9030_1_52 :
    Real :=
  Real.exp ec99905_9030_1_51

@[reducible] noncomputable def ec99905_9030_1_54 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_7 ec99905_9030_1_12 ec99905_9030_1_39

@[reducible] noncomputable def ec99905_9030_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_9030_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_48

@[reducible] noncomputable def ec99905_9030_1_57 :
    Real :=
  @Inv.inv Real Real.instInv ec99905_9030_1_49

@[reducible] noncomputable def ec99905_9030_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9030_1_52

@[reducible] noncomputable def ec99905_9030_1_59 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_47 e ec99905_9030_1_18

@[reducible] noncomputable def ec99905_9030_1_60 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_40 (ec99905_9030_1_20 e) ec99905_9030_1_17

@[reducible] noncomputable def ec99905_9030_1_61 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_47 e ec99905_9030_1_14

@[reducible] noncomputable def ec99905_9030_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_56

@[reducible] noncomputable def ec99905_9030_1_64 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_9030_1_60 e)

@[reducible] noncomputable def ec99905_9030_1_66 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_60 e)

@[reducible] noncomputable def ec99905_9030_1_67 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_61 e)

@[reducible] noncomputable def ec99905_9030_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_62

@[reducible] noncomputable def ec99905_9030_1_69 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_59 e)

@[reducible] noncomputable def ec99905_9030_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_64 e)

@[reducible] noncomputable def ec99905_9030_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_68

@[reducible] noncomputable def ec99905_9030_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_71

@[reducible] noncomputable def ec99905_9030_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_74

@[reducible] noncomputable def ec99905_9030_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_75

@[reducible] noncomputable def ec99905_9030_1_77 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_28 (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)

@[reducible] noncomputable def ec99905_9030_1_78 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_28 (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)

@[reducible] noncomputable def ec99905_9030_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_76

@[reducible] noncomputable def ec99905_9030_1_80 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_78 e)

@[reducible] noncomputable def ec99905_9030_1_81 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_77 e)

@[reducible] noncomputable def ec99905_9030_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_79

@[reducible] noncomputable def ec99905_9030_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_82

@[reducible] noncomputable def ec99905_9030_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_15 ec99905_9030_1_55 ec99905_9030_1_54

@[reducible] noncomputable def ec99905_9030_1_118 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec99905_9030_1_78 e) ec99905_9030_1_49

@[reducible] noncomputable def ec99905_9030_1_119 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_28 (ec99905_9030_1_78 e) ec99905_9030_1_57

@[reducible] noncomputable def ec99905_9030_1_123 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_119 e)

@[reducible] noncomputable def ec99905_9030_1_127 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec99905_9030_1_119 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec99905_9030_1_142 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_27 ec99905_9030_1_58 ec99905_9030_1_102

@[reducible] noncomputable def ec99905_9030_1_154 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec99905_9030_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec99905_9030_1_4 (ec99905_9030_1_78 e) (ec99905_9030_1_127 e)

@[reducible] noncomputable def ec99905_9030_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_35 ec99905_9030_1_51 ec99905_9030_1_142

@[reducible] noncomputable def ec99905_9030_1_162 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e)

@[reducible] noncomputable def ec99905_9030_1_181 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_37 (ec99905_9030_1_70 e) ec99905_9030_1_157

@[reducible] noncomputable def ec99905_9030_1_189 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_41 (ec99905_9030_1_60 e) (ec99905_9030_1_181 e)

@[reducible] noncomputable def ec99905_9030_1_199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_42 (ec99905_9030_1_81 e) (ec99905_9030_1_189 e)

@[reducible] noncomputable def ec99905_9030_1_201 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_46 (ec99905_9030_1_67 e) (ec99905_9030_1_199 e)

@[reducible] noncomputable def ec99905_9030_1_203 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_48 (ec99905_9030_1_16 e) (ec99905_9030_1_201 e)

@[reducible] noncomputable def ec99905_9030_1_207 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_56 (ec99905_9030_1_66 e) (ec99905_9030_1_203 e)

@[reducible] noncomputable def ec99905_9030_1_209 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_62) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_62 (ec99905_9030_1_32 e) (ec99905_9030_1_207 e)

@[reducible] noncomputable def ec99905_9030_1_212 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_68 (ec99905_9030_1_80 e) (ec99905_9030_1_209 e)

@[reducible] noncomputable def ec99905_9030_1_213 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_71) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_71 (ec99905_9030_1_69 e) (ec99905_9030_1_212 e)

@[reducible] noncomputable def ec99905_9030_1_214 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_74) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_74 (ec99905_9030_1_29 e) (ec99905_9030_1_213 e)

@[reducible] noncomputable def ec99905_9030_1_217 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_75 (ec99905_9030_1_123 e) (ec99905_9030_1_214 e)

@[reducible] noncomputable def ec99905_9030_1_218 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_76) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_76 ec99905_9030_1_11 (ec99905_9030_1_217 e)

@[reducible] noncomputable def ec99905_9030_1_220 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_79 ec99905_9030_1_10 (ec99905_9030_1_218 e)

@[reducible] noncomputable def ec99905_9030_1_221 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_82 ec99905_9030_1_13 (ec99905_9030_1_220 e)

@[reducible] noncomputable def ec99905_9030_1_223 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)

@[reducible] noncomputable def ec99905_9176_1_1 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_9176_1_2 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_9176_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_8 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_9176_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136117284872) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617104) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136121741316) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_9176_1_19

@[reducible] noncomputable def ec99905_9176_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec99905_9176_1_4

@[reducible] noncomputable def ec99905_9176_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_9176_1_6

@[reducible] noncomputable def ec99905_9176_1_35 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_9176_1_36 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_2 e)

@[reducible] noncomputable def ec99905_9176_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_9176_1_12

@[reducible] noncomputable def ec99905_9176_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136121741316) ec99905_9176_1_18

@[reducible] noncomputable def ec99905_9176_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136117284872) ec99905_9176_1_11

@[reducible] noncomputable def ec99905_9176_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617104) ec99905_9176_1_13

@[reducible] noncomputable def ec99905_9176_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_9176_1_10

@[reducible] noncomputable def ec99905_9176_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_16

@[reducible] noncomputable def ec99905_9176_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) ec99905_9176_1_7

@[reducible] noncomputable def ec99905_9176_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_9176_1_17

@[reducible] noncomputable def ec99905_9176_1_50 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_15 (ec99905_9176_1_8 e)

@[reducible] noncomputable def ec99905_9176_1_53 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_15 (ec99905_9176_1_1 e)

@[reducible] noncomputable def ec99905_9176_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_9176_1_31

@[reducible] noncomputable def ec99905_9176_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_9176_1_37

@[reducible] noncomputable def ec99905_9176_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_9176_1_45

@[reducible] noncomputable def ec99905_9176_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) ec99905_9176_1_47

@[reducible] noncomputable def ec99905_9176_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136117284872) ec99905_9176_1_41

@[reducible] noncomputable def ec99905_9176_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617104) ec99905_9176_1_44

@[reducible] noncomputable def ec99905_9176_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_9176_1_34

@[reducible] noncomputable def ec99905_9176_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_46

@[reducible] noncomputable def ec99905_9176_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136121741316) ec99905_9176_1_38

@[reducible] noncomputable def ec99905_9176_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_75 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_50 e)

@[reducible] noncomputable def ec99905_9176_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_88 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_53 e)

@[reducible] noncomputable def ec99905_9176_1_96 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_15 (ec99905_9176_1_35 e)

@[reducible] noncomputable def ec99905_9176_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) ec99905_9176_1_63

@[reducible] noncomputable def ec99905_9176_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_9176_1_59

@[reducible] noncomputable def ec99905_9176_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_71

@[reducible] noncomputable def ec99905_9176_1_123 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9176_1_75 e)

@[reducible] noncomputable def ec99905_9176_1_124 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_96 e)

@[reducible] noncomputable def ec99905_9176_1_126 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_9176_1_88 e)

@[reducible] noncomputable def ec99905_9176_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29014219596964123911387463680))

@[reducible] noncomputable def ec99905_9176_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136117284872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136117284872) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136117284872) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5153136117284872))

@[reducible] noncomputable def ec99905_9176_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_110

@[reducible] noncomputable def ec99905_9176_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_9176_1_140 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617104) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617104) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78630617104))

@[reducible] noncomputable def ec99905_9176_1_142 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136121741316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136121741316) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136121741316) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5153136121741316))

@[reducible] noncomputable def ec99905_9176_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_9176_1_152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617100) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78630617100))

@[reducible] noncomputable def ec99905_9176_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_9176_1_180 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_58 (ec99905_9176_1_53 e)

@[reducible] noncomputable def ec99905_9176_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_138

@[reducible] noncomputable def ec99905_9176_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_181

@[reducible] noncomputable def ec99905_9176_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_186

@[reducible] noncomputable def ec99905_9176_1_203 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_69 ec99905_9176_1_33 (ec99905_9176_1_35 e)

@[reducible] noncomputable def ec99905_9176_1_212 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_161 (ec99905_9176_1_53 e)

@[reducible] noncomputable def ec99905_9176_1_216 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_180 e ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_201

@[reducible] noncomputable def ec99905_9176_1_220 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_15 (ec99905_9176_1_203 e)

@[reducible] noncomputable def ec99905_9176_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_217

@[reducible] noncomputable def ec99905_9176_1_224 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec99905_9176_1_49 (@Nat.instNeZeroSucc ec99905_9176_1_40))))

@[reducible] noncomputable def ec99905_9176_1_227 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_58 ec99905_9176_1_95 (ec99905_9176_1_96 e)

@[reducible] noncomputable def ec99905_9176_1_229 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_212 e ec99905_9176_1_43

@[reducible] noncomputable def ec99905_9176_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_222

@[reducible] noncomputable def ec99905_9176_1_235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_212 e ec99905_9176_1_39

@[reducible] noncomputable def ec99905_9176_1_236 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_161 (ec99905_9176_1_50 e) ec99905_9176_1_30

@[reducible] noncomputable def ec99905_9176_1_240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_9176_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_9176_1_19 ec99905_9176_1_82 ec99905_9176_1_139

@[reducible] noncomputable def ec99905_9176_1_241 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_9176_1_236 e)

@[reducible] noncomputable def ec99905_9176_1_244 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_236 e)

@[reducible] noncomputable def ec99905_9176_1_245 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_235 e)

@[reducible] noncomputable def ec99905_9176_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_231

@[reducible] noncomputable def ec99905_9176_1_247 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_227 e)

@[reducible] noncomputable def ec99905_9176_1_249 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_229 e)

@[reducible] noncomputable def ec99905_9176_1_257 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_241 e)

@[reducible] noncomputable def ec99905_9176_1_260 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_58 (ec99905_9176_1_220 e)

@[reducible] noncomputable def ec99905_9176_1_261 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_69 (ec99905_9176_1_203 e) (ec99905_9176_1_1 e)

@[reducible] noncomputable def ec99905_9176_1_262 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9176_1_244 e)

@[reducible] noncomputable def ec99905_9176_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_246

@[reducible] noncomputable def ec99905_9176_1_267 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) (nat_lit 1) (ec99905_9176_1_227 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804))

@[reducible] noncomputable def ec99905_9176_1_270 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) (nat_lit 1) (ec99905_9176_1_236 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148))

@[reducible] noncomputable def ec99905_9176_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_263

@[reducible] noncomputable def ec99905_9176_1_273 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_15 (ec99905_9176_1_261 e)

@[reducible] noncomputable def ec99905_9176_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_271

@[reducible] noncomputable def ec99905_9176_1_280 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_245 e) (ec99905_9176_1_36 e)

@[reducible] noncomputable def ec99905_9176_1_283 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_273 e)

@[reducible] noncomputable def ec99905_9176_1_284 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_236 e) ec99905_9176_1_73

@[reducible] noncomputable def ec99905_9176_1_285 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_260 e (ec99905_9176_1_53 e)

@[reducible] noncomputable def ec99905_9176_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_278

@[reducible] noncomputable def ec99905_9176_1_287 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_58 (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)

@[reducible] noncomputable def ec99905_9176_1_288 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_260 e ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_290 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_58 (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)

@[reducible] noncomputable def ec99905_9176_1_291 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_290 e)

@[reducible] noncomputable def ec99905_9176_1_294 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_290 e)

@[reducible] noncomputable def ec99905_9176_1_295 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_285 e)

@[reducible] noncomputable def ec99905_9176_1_296 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_287 e)

@[reducible] noncomputable def ec99905_9176_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_286

@[reducible] noncomputable def ec99905_9176_1_299 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_180 e (ec99905_9176_1_227 e)

@[reducible] noncomputable def ec99905_9176_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_298

@[reducible] noncomputable def ec99905_9176_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_9176_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_9176_1_17 ec99905_9176_1_224 ec99905_9176_1_151

@[reducible] noncomputable def ec99905_9176_1_302 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_299 e)

@[reducible] noncomputable def ec99905_9176_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_300

@[reducible] noncomputable def ec99905_9176_1_307 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_9176_1_12) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) ec99905_9176_1_12 ec99905_9176_1_52 (ec99905_9176_1_270 e)

@[reducible] noncomputable def ec99905_9176_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_306

@[reducible] noncomputable def ec99905_9176_1_310 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec99905_9176_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec99905_9176_1_4 (ec99905_9176_1_96 e) (ec99905_9176_1_267 e)

@[reducible] noncomputable def ec99905_9176_1_311 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617104) ec99905_9176_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617104) ec99905_9176_1_13 (ec99905_9176_1_245 e) ec99905_9176_1_140

@[reducible] noncomputable def ec99905_9176_1_312 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_9176_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_9176_1_10 (ec99905_9176_1_244 e) ec99905_9176_1_155

@[reducible] noncomputable def ec99905_9176_1_313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_309

@[reducible] noncomputable def ec99905_9176_1_315 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_9176_1_48 ec99905_9176_1_301

@[reducible] noncomputable def ec99905_9176_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_313

@[reducible] noncomputable def ec99905_9176_1_321 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_180 e (ec99905_9176_1_288 e)

@[reducible] noncomputable def ec99905_9176_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_319

@[reducible] noncomputable def ec99905_9176_1_329 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_9176_1_32 (ec99905_9176_1_310 e)

@[reducible] noncomputable def ec99905_9176_1_330 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136117284872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136117284872) ec99905_9176_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136117284872) ec99905_9176_1_11 (ec99905_9176_1_290 e) ec99905_9176_1_134

@[reducible] noncomputable def ec99905_9176_1_333 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136121741316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136121741316) ec99905_9176_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136121741316) ec99905_9176_1_18 (ec99905_9176_1_294 e) ec99905_9176_1_142

@[reducible] noncomputable def ec99905_9176_1_337 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) ec99905_9176_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617100) ec99905_9176_1_7 (ec99905_9176_1_294 e) ec99905_9176_1_152

@[reducible] noncomputable def ec99905_9176_1_341 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_16 (ec99905_9176_1_295 e) ec99905_9176_1_129

@[reducible] noncomputable def ec99905_9176_1_343 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_9176_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_9176_1_31 ec99905_9176_1_224 ec99905_9176_1_240

@[reducible] noncomputable def ec99905_9176_1_353 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_9176_1_45) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_9176_1_45 (ec99905_9176_1_75 e) (ec99905_9176_1_312 e)

@[reducible] noncomputable def ec99905_9176_1_354 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617104) ec99905_9176_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617104) ec99905_9176_1_44 (ec99905_9176_1_88 e) (ec99905_9176_1_311 e)

@[reducible] noncomputable def ec99905_9176_1_358 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_9176_1_290 e) ec99905_9176_1_215

@[reducible] noncomputable def ec99905_9176_1_363 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_358 e)

@[reducible] noncomputable def ec99905_9176_1_367 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) ec99905_9176_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617100) ec99905_9176_1_47 (ec99905_9176_1_36 e) (ec99905_9176_1_337 e)

@[reducible] noncomputable def ec99905_9176_1_368 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec99905_9176_1_358 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_9176_1_369 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e)

@[reducible] noncomputable def ec99905_9176_1_378 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e)

@[reducible] noncomputable def ec99905_9176_1_391 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_9176_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) ec99905_9176_1_37 (ec99905_9176_1_244 e) (ec99905_9176_1_307 e)

@[reducible] noncomputable def ec99905_9176_1_396 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136117284872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136117284872) ec99905_9176_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136117284872) ec99905_9176_1_41 ec99905_9176_1_215 (ec99905_9176_1_330 e)

@[reducible] noncomputable def ec99905_9176_1_401 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_46 ec99905_9176_1_224 (ec99905_9176_1_341 e)

@[reducible] noncomputable def ec99905_9176_1_404 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e)

@[reducible] noncomputable def ec99905_9176_1_415 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e)

@[reducible] noncomputable def ec99905_9176_1_424 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_9176_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_9176_1_59 (ec99905_9176_1_244 e) ec99905_9176_1_343

@[reducible] noncomputable def ec99905_9176_1_430 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136121741316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136121741316) ec99905_9176_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136121741316) ec99905_9176_1_38 (ec99905_9176_1_290 e) (ec99905_9176_1_333 e)

@[reducible] noncomputable def ec99905_9176_1_439 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_58 (ec99905_9176_1_273 e) (ec99905_9176_1_358 e)

@[reducible] noncomputable def ec99905_9176_1_444 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) ec99905_9176_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617100) ec99905_9176_1_63 (ec99905_9176_1_245 e) (ec99905_9176_1_367 e)

@[reducible] noncomputable def ec99905_9176_1_445 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e)

@[reducible] noncomputable def ec99905_9176_1_453 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_439 e)

@[reducible] noncomputable def ec99905_9176_1_455 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e)

@[reducible] noncomputable def ec99905_9176_1_461 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_9176_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_9176_1_6 (ec99905_9176_1_290 e) (ec99905_9176_1_368 e)

@[reducible] noncomputable def ec99905_9176_1_463 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e)

@[reducible] noncomputable def ec99905_9176_1_478 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_71) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_71 (ec99905_9176_1_294 e) (ec99905_9176_1_401 e)

@[reducible] noncomputable def ec99905_9176_1_480 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_9176_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_9176_1_34 ec99905_9176_1_215 (ec99905_9176_1_461 e)

@[reducible] noncomputable def ec99905_9176_1_487 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e)

@[reducible] noncomputable def ec99905_9176_1_505 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_110) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_110 (ec99905_9176_1_245 e) (ec99905_9176_1_478 e)

@[reducible] noncomputable def ec99905_9176_1_525 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_138 (ec99905_9176_1_302 e) (ec99905_9176_1_505 e)

@[reducible] noncomputable def ec99905_9176_1_535 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_181) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_181 (ec99905_9176_1_247 e) (ec99905_9176_1_525 e)

@[reducible] noncomputable def ec99905_9176_1_544 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_186) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_186 (ec99905_9176_1_257 e) (ec99905_9176_1_535 e)

@[reducible] noncomputable def ec99905_9176_1_549 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_201) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_201 (ec99905_9176_1_236 e) (ec99905_9176_1_544 e)

@[reducible] noncomputable def ec99905_9176_1_555 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_217) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_217 (ec99905_9176_1_296 e) (ec99905_9176_1_549 e)

@[reducible] noncomputable def ec99905_9176_1_557 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_222) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_222 (ec99905_9176_1_124 e) (ec99905_9176_1_555 e)

@[reducible] noncomputable def ec99905_9176_1_565 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_231) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_231 (ec99905_9176_1_249 e) (ec99905_9176_1_557 e)

@[reducible] noncomputable def ec99905_9176_1_569 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_246) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_246 (ec99905_9176_1_36 e) (ec99905_9176_1_565 e)

@[reducible] noncomputable def ec99905_9176_1_570 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_263) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_263 ec99905_9176_1_26 (ec99905_9176_1_569 e)

@[reducible] noncomputable def ec99905_9176_1_573 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_271) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_271 ec99905_9176_1_22 (ec99905_9176_1_570 e)

@[reducible] noncomputable def ec99905_9176_1_581 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_278) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_278 (ec99905_9176_1_453 e) (ec99905_9176_1_573 e)

@[reducible] noncomputable def ec99905_9176_1_582 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_286) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_286 ec99905_9176_1_23 (ec99905_9176_1_581 e)

@[reducible] noncomputable def ec99905_9176_1_583 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_298) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_298 ec99905_9176_1_24 (ec99905_9176_1_582 e)

@[reducible] noncomputable def ec99905_9176_1_584 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_300) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_300 (ec99905_9176_1_283 e) (ec99905_9176_1_583 e)

@[reducible] noncomputable def ec99905_9176_1_585 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_306) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_306 (ec99905_9176_1_363 e) (ec99905_9176_1_584 e)

@[reducible] noncomputable def ec99905_9176_1_587 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_309) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_309 (ec99905_9176_1_244 e) (ec99905_9176_1_585 e)

@[reducible] noncomputable def ec99905_9176_1_589 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_313) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_313 (ec99905_9176_1_75 e) (ec99905_9176_1_587 e)

@[reducible] noncomputable def ec99905_9176_1_590 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) ec99905_9176_1_319 (ec99905_9176_1_88 e) (ec99905_9176_1_589 e)

@[reducible] noncomputable def ec99905_9176_1_595 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)

@[reducible] noncomputable def ec99905_9416_1_0 :
    Real → Real :=
  fun (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false a

@[reducible] noncomputable def ec99905_9416_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_13 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_9416_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_29 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e)

@[reducible] noncomputable def ec99905_9416_1_32 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e)

@[reducible] noncomputable def ec99905_9416_1_33 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add a (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e)

@[reducible] noncomputable def ec99905_9416_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_17

@[reducible] noncomputable def ec99905_9416_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec99905_9416_1_4

@[reducible] noncomputable def ec99905_9416_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_9416_1_19

@[reducible] noncomputable def ec99905_9416_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec99905_9416_1_1

@[reducible] noncomputable def ec99905_9416_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_9416_1_25

@[reducible] noncomputable def ec99905_9416_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) ec99905_9416_1_15

@[reducible] noncomputable def ec99905_9416_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_27

@[reducible] noncomputable def ec99905_9416_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_8

@[reducible] noncomputable def ec99905_9416_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_20

@[reducible] noncomputable def ec99905_9416_1_45 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_9416_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_9416_1_10

@[reducible] noncomputable def ec99905_9416_1_47 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_9416_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_9416_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_9416_1_19

@[reducible] noncomputable def ec99905_9416_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) ec99905_9416_1_16

@[reducible] noncomputable def ec99905_9416_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_6

@[reducible] noncomputable def ec99905_9416_1_51 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec99905_9416_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec99905_9416_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec99905_9416_1_14

@[reducible] noncomputable def ec99905_9416_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec99905_9416_1_14

@[reducible] noncomputable def ec99905_9416_1_58 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec99905_9416_1_29 e)

@[reducible] noncomputable def ec99905_9416_1_62 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_3 (ec99905_9416_1_13 e)

@[reducible] noncomputable def ec99905_9416_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_44

@[reducible] noncomputable def ec99905_9416_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) ec99905_9416_1_41

@[reducible] noncomputable def ec99905_9416_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec99905_9416_1_36

@[reducible] noncomputable def ec99905_9416_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_9416_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_9416_1_37

@[reducible] noncomputable def ec99905_9416_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_50

@[reducible] noncomputable def ec99905_9416_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_35

@[reducible] noncomputable def ec99905_9416_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_43

@[reducible] noncomputable def ec99905_9416_1_86 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec99905_9416_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec99905_9416_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec99905_9416_1_53

@[reducible] noncomputable def ec99905_9416_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_42

@[reducible] noncomputable def ec99905_9416_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec99905_9416_1_53

@[reducible] noncomputable def ec99905_9416_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) ec99905_9416_1_48

@[reducible] noncomputable def ec99905_9416_1_92 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_62 e)

@[reducible] noncomputable def ec99905_9416_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_102 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_3 (ec99905_9416_1_45 e)

@[reducible] noncomputable def ec99905_9416_1_104 :
    Real :=
  @ec99905_9416_1_2 (@ec99905_9416_1_31 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec99905_9416_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec99905_9416_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec99905_9416_1_88

@[reducible] noncomputable def ec99905_9416_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_83

@[reducible] noncomputable def ec99905_9416_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_82

@[reducible] noncomputable def ec99905_9416_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_85

@[reducible] noncomputable def ec99905_9416_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_87

@[reducible] noncomputable def ec99905_9416_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) ec99905_9416_1_91

@[reducible] noncomputable def ec99905_9416_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_67

@[reducible] noncomputable def ec99905_9416_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) ec99905_9416_1_72

@[reducible] noncomputable def ec99905_9416_1_145 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_75 a (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e)

@[reducible] noncomputable def ec99905_9416_1_146 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_9416_1_92 e)

@[reducible] noncomputable def ec99905_9416_1_147 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_9416_1_102 e)

@[reducible] noncomputable def ec99905_9416_1_148 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec99905_9416_1_102 e)

@[reducible] noncomputable def ec99905_9416_1_151 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_102 e)

@[reducible] noncomputable def ec99905_9416_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81476) (nat_lit 1) ec99905_9416_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81476))

@[reducible] noncomputable def ec99905_9416_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec99905_9416_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec99905_9416_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_133

@[reducible] noncomputable def ec99905_9416_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_122

@[reducible] noncomputable def ec99905_9416_1_165 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9416_1_151 e)

@[reducible] noncomputable def ec99905_9416_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_125

@[reducible] noncomputable def ec99905_9416_1_168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec99905_9416_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec99905_9416_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1066760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1066760) (nat_lit 1) ec99905_9416_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1066760))

@[reducible] noncomputable def ec99905_9416_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_9416_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_9416_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_123

@[reducible] noncomputable def ec99905_9416_1_174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec99905_9416_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_9416_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_121

@[reducible] noncomputable def ec99905_9416_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_172

@[reducible] noncomputable def ec99905_9416_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_159

@[reducible] noncomputable def ec99905_9416_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_157

@[reducible] noncomputable def ec99905_9416_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_166

@[reducible] noncomputable def ec99905_9416_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_176

@[reducible] noncomputable def ec99905_9416_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_189

@[reducible] noncomputable def ec99905_9416_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_195

@[reducible] noncomputable def ec99905_9416_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_192

@[reducible] noncomputable def ec99905_9416_1_209 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_89 (ec99905_9416_1_102 e)

@[reducible] noncomputable def ec99905_9416_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_196

@[reducible] noncomputable def ec99905_9416_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_198

@[reducible] noncomputable def ec99905_9416_1_214 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_209 e a

@[reducible] noncomputable def ec99905_9416_1_218 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_209 e (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e)

@[reducible] noncomputable def ec99905_9416_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_201

@[reducible] noncomputable def ec99905_9416_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_206

@[reducible] noncomputable def ec99905_9416_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_212

@[reducible] noncomputable def ec99905_9416_1_224 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_9416_1_34 (ec99905_9416_1_45 e)

@[reducible] noncomputable def ec99905_9416_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_210

@[reducible] noncomputable def ec99905_9416_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_207

@[reducible] noncomputable def ec99905_9416_1_229 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_9416_1_19) :=
  fun (a : Real) ↦ ec99905_9416_1_47 a ec99905_9416_1_174

@[reducible] noncomputable def ec99905_9416_1_232 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_214 e a)

@[reducible] noncomputable def ec99905_9416_1_235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_9416_1_214 e a)

@[reducible] noncomputable def ec99905_9416_1_237 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec99905_9416_1_14) :=
  fun (a : Real) ↦ ec99905_9416_1_51 (ec99905_9416_1_0 a) ec99905_9416_1_155

@[reducible] noncomputable def ec99905_9416_1_239 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_9416_1_218 e)

@[reducible] noncomputable def ec99905_9416_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_227

@[reducible] noncomputable def ec99905_9416_1_245 :
    Real :=
  @ec99905_9416_1_2 (@ec99905_9416_1_31 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec99905_9416_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_219

@[reducible] noncomputable def ec99905_9416_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_225

@[reducible] noncomputable def ec99905_9416_1_249 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9416_1_250 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_218 e)

@[reducible] noncomputable def ec99905_9416_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_220

@[reducible] noncomputable def ec99905_9416_1_253 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec99905_9416_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_51 (ec99905_9416_1_29 e) ec99905_9416_1_155

@[reducible] noncomputable def ec99905_9416_1_255 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_3 (ec99905_9416_1_224 e)

@[reducible] noncomputable def ec99905_9416_1_256 :
    Real :=
  Real.exp ec99905_9416_1_249

@[reducible] noncomputable def ec99905_9416_1_259 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_209 e ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_248

@[reducible] noncomputable def ec99905_9416_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9416_1_245

@[reducible] noncomputable def ec99905_9416_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_243

@[reducible] noncomputable def ec99905_9416_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_247

@[reducible] noncomputable def ec99905_9416_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_252

@[reducible] noncomputable def ec99905_9416_1_268 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9416_1_256

@[reducible] noncomputable def ec99905_9416_1_271 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) (nat_lit 1) (ec99905_9416_1_218 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260))

@[reducible] noncomputable def ec99905_9416_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_264

@[reducible] noncomputable def ec99905_9416_1_278 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec99905_9416_1_262

@[reducible] noncomputable def ec99905_9416_1_282 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_89 ec99905_9416_1_95 (ec99905_9416_1_102 e)

@[reducible] noncomputable def ec99905_9416_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_263

@[reducible] noncomputable def ec99905_9416_1_285 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_9416_1_262

@[reducible] noncomputable def ec99905_9416_1_290 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9416_1_62 e) ec99905_9416_1_52

@[reducible] noncomputable def ec99905_9416_1_294 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a : Real) ↦ ec99905_9416_1_78 (ec99905_9416_1_229 a)

@[reducible] noncomputable def ec99905_9416_1_295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1066760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) ec99905_9416_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1066760) ec99905_9416_1_15 ec99905_9416_1_94 ec99905_9416_1_169

@[reducible] noncomputable def ec99905_9416_1_297 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_75 (ec99905_9416_1_145 e a) ec99905_9416_1_104

@[reducible] noncomputable def ec99905_9416_1_298 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_290 e)

@[reducible] noncomputable def ec99905_9416_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_273

@[reducible] noncomputable def ec99905_9416_1_306 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_209 e (ec99905_9416_1_145 e a)

@[reducible] noncomputable def ec99905_9416_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_284

@[reducible] noncomputable def ec99905_9416_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_308

@[reducible] noncomputable def ec99905_9416_1_333 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_9416_1_297 e a)

@[reducible] noncomputable def ec99905_9416_1_345 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9416_1_298 e) (ec99905_9416_1_0 a)

@[reducible] noncomputable def ec99905_9416_1_346 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_327

@[reducible] noncomputable def ec99905_9416_1_354 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) (nat_lit 1) (ec99905_9416_1_298 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812))

@[reducible] noncomputable def ec99905_9416_1_355 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec99905_9416_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_86 (ec99905_9416_1_29 e) (ec99905_9416_1_237 a)

@[reducible] noncomputable def ec99905_9416_1_357 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9416_1_145 e a) ec99905_9416_1_245

@[reducible] noncomputable def ec99905_9416_1_360 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) (nat_lit 1) (ec99905_9416_1_298 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23400))

@[reducible] noncomputable def ec99905_9416_1_361 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) (nat_lit 1) (ec99905_9416_1_298 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23200))

@[reducible] noncomputable def ec99905_9416_1_362 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23000) (nat_lit 1) (ec99905_9416_1_298 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23000))

@[reducible] noncomputable def ec99905_9416_1_363 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) (nat_lit 1) (ec99905_9416_1_306 e a) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1106804644422573106560))

@[reducible] noncomputable def ec99905_9416_1_364 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17120) (nat_lit 1) (ec99905_9416_1_298 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17120))

@[reducible] noncomputable def ec99905_9416_1_374 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_89 (ec99905_9416_1_290 e) a

@[reducible] noncomputable def ec99905_9416_1_381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_346

@[reducible] noncomputable def ec99905_9416_1_384 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real → Prop :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_9416_1_374 e a)

@[reducible] noncomputable def ec99905_9416_1_387 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_3 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_9416_1_224 e) ec99905_9416_1_38)

@[reducible] noncomputable def ec99905_9416_1_388 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_89 (ec99905_9416_1_297 e a)

@[reducible] noncomputable def ec99905_9416_1_390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_381

@[reducible] noncomputable def ec99905_9416_1_403 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_374 e a)

@[reducible] noncomputable def ec99905_9416_1_405 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_209 e ec99905_9416_1_245

@[reducible] noncomputable def ec99905_9416_1_407 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_165 e ec99905_9416_1_285

@[reducible] noncomputable def ec99905_9416_1_408 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9416_1_214 e a) (ec99905_9416_1_218 e)

@[reducible] noncomputable def ec99905_9416_1_412 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec99905_9416_1_403 e a)

@[reducible] noncomputable def ec99905_9416_1_414 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_9416_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec99905_9416_1_10 ec99905_9416_1_249 ec99905_9416_1_168

@[reducible] noncomputable def ec99905_9416_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_390

@[reducible] noncomputable def ec99905_9416_1_418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_9416_1_19) :=
  ec99905_9416_1_47 ec99905_9416_1_245 ec99905_9416_1_174

@[reducible] noncomputable def ec99905_9416_1_424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_416

@[reducible] noncomputable def ec99905_9416_1_426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_9416_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_9416_1_25 ec99905_9416_1_262 ec99905_9416_1_171

@[reducible] noncomputable def ec99905_9416_1_433 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_388 e a ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_436 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_110 (ec99905_9416_1_355 e a)

@[reducible] noncomputable def ec99905_9416_1_451 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_89 (ec99905_9416_1_387 e)

@[reducible] noncomputable def ec99905_9416_1_453 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_388 e a (ec99905_9416_1_102 e)

@[reducible] noncomputable def ec99905_9416_1_455 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_388 e a ec99905_9416_1_96

@[reducible] noncomputable def ec99905_9416_1_457 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_6 ec99905_9416_1_63 (ec99905_9416_1_363 e a)

@[reducible] noncomputable def ec99905_9416_1_459 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) ec99905_9416_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81476) ec99905_9416_1_16 (ec99905_9416_1_298 e) ec99905_9416_1_154

@[reducible] noncomputable def ec99905_9416_1_461 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) ec99905_9416_1_8 ec99905_9416_1_63 (ec99905_9416_1_360 e)

@[reducible] noncomputable def ec99905_9416_1_463 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec99905_9416_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) ec99905_9416_1_4 ec99905_9416_1_63 (ec99905_9416_1_354 e)

@[reducible] noncomputable def ec99905_9416_1_464 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) ec99905_9416_1_20 ec99905_9416_1_63 (ec99905_9416_1_361 e)

@[reducible] noncomputable def ec99905_9416_1_468 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17120) ec99905_9416_1_17 ec99905_9416_1_63 (ec99905_9416_1_364 e)

@[reducible] noncomputable def ec99905_9416_1_469 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23000) ec99905_9416_1_27 ec99905_9416_1_63 (ec99905_9416_1_362 e)

@[reducible] noncomputable def ec99905_9416_1_472 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9416_1_232 e a) ec99905_9416_1_278

@[reducible] noncomputable def ec99905_9416_1_476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_9416_1_46 ec99905_9416_1_414

@[reducible] noncomputable def ec99905_9416_1_477 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_9416_1_78 ec99905_9416_1_418

@[reducible] noncomputable def ec99905_9416_1_479 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec99905_9416_1_453 e a)

@[reducible] noncomputable def ec99905_9416_1_491 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_9416_1_40 ec99905_9416_1_426

@[reducible] noncomputable def ec99905_9416_1_494 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_451 e ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_507 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec99905_9416_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_86 ec99905_9416_1_262 (ec99905_9416_1_253 e)

@[reducible] noncomputable def ec99905_9416_1_515 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) ec99905_9416_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81476) ec99905_9416_1_48 (ec99905_9416_1_0 a) (ec99905_9416_1_459 e)

@[reducible] noncomputable def ec99905_9416_1_516 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_43) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) ec99905_9416_1_43 (ec99905_9416_1_0 a) (ec99905_9416_1_461 e)

@[reducible] noncomputable def ec99905_9416_1_518 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) ec99905_9416_1_44 (ec99905_9416_1_0 a) (ec99905_9416_1_464 e)

@[reducible] noncomputable def ec99905_9416_1_524 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_35) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17120) ec99905_9416_1_35 (ec99905_9416_1_0 a) (ec99905_9416_1_468 e)

@[reducible] noncomputable def ec99905_9416_1_525 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23000) ec99905_9416_1_42 (ec99905_9416_1_0 a) (ec99905_9416_1_469 e)

@[reducible] noncomputable def ec99905_9416_1_528 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_388 e a (ec99905_9416_1_255 e)

@[reducible] noncomputable def ec99905_9416_1_529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1066760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) ec99905_9416_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1066760) ec99905_9416_1_41 ec99905_9416_1_262 ec99905_9416_1_295

@[reducible] noncomputable def ec99905_9416_1_532 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_209 e (ec99905_9416_1_433 e a)

@[reducible] noncomputable def ec99905_9416_1_541 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_388 e a (ec99905_9416_1_282 e)

@[reducible] noncomputable def ec99905_9416_1_542 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec99905_9416_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) ec99905_9416_1_36 (ec99905_9416_1_92 e) (ec99905_9416_1_463 e)

@[reducible] noncomputable def ec99905_9416_1_549 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9416_1_110 (ec99905_9416_1_507 e)

@[reducible] noncomputable def ec99905_9416_1_557 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec99905_9416_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) ec99905_9416_1_1 (ec99905_9416_1_374 e a) (ec99905_9416_1_271 e)

@[reducible] noncomputable def ec99905_9416_1_566 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9416_1_306 e a) (ec99905_9416_1_405 e)

@[reducible] noncomputable def ec99905_9416_1_581 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_451 e (ec99905_9416_1_297 e a)

@[reducible] noncomputable def ec99905_9416_1_583 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_67) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) ec99905_9416_1_67 (ec99905_9416_1_29 e) (ec99905_9416_1_518 e a)

@[reducible] noncomputable def ec99905_9416_1_584 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_85) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) ec99905_9416_1_85 (ec99905_9416_1_29 e) (ec99905_9416_1_516 e a)

@[reducible] noncomputable def ec99905_9416_1_592 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec99905_9416_1_77 (ec99905_9416_1_542 e)

@[reducible] noncomputable def ec99905_9416_1_597 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec99905_9416_1_39 (ec99905_9416_1_557 e a)

@[reducible] noncomputable def ec99905_9416_1_628 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_451 e (ec99905_9416_1_433 e a)

@[reducible] noncomputable def ec99905_9416_1_639 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23000) ec99905_9416_1_87 ec99905_9416_1_262 (ec99905_9416_1_525 e a)

@[reducible] noncomputable def ec99905_9416_1_641 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17120) ec99905_9416_1_83 ec99905_9416_1_262 (ec99905_9416_1_524 e a)

@[reducible] noncomputable def ec99905_9416_1_643 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_50 (ec99905_9416_1_405 e) (ec99905_9416_1_457 e a)

@[reducible] noncomputable def ec99905_9416_1_654 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9416_1_528 e a) (ec99905_9416_1_455 e a)

@[reducible] noncomputable def ec99905_9416_1_656 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) ec99905_9416_1_91) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81476) ec99905_9416_1_91 (ec99905_9416_1_403 e a) (ec99905_9416_1_515 e a)

@[reducible] noncomputable def ec99905_9416_1_659 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1066760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) ec99905_9416_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1066760) ec99905_9416_1_72 (ec99905_9416_1_403 e a) ec99905_9416_1_529

@[reducible] noncomputable def ec99905_9416_1_662 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_133) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) ec99905_9416_1_133 ec99905_9416_1_262 (ec99905_9416_1_583 e a)

@[reducible] noncomputable def ec99905_9416_1_665 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_123) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) ec99905_9416_1_123 ec99905_9416_1_262 (ec99905_9416_1_584 e a)

@[reducible] noncomputable def ec99905_9416_1_670 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_121) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17120) ec99905_9416_1_121 (ec99905_9416_1_92 e) (ec99905_9416_1_641 e a)

@[reducible] noncomputable def ec99905_9416_1_671 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23000) ec99905_9416_1_125 (ec99905_9416_1_92 e) (ec99905_9416_1_639 e a)

@[reducible] noncomputable def ec99905_9416_1_677 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81476) ec99905_9416_1_126 (ec99905_9416_1_656 e a)

@[reducible] noncomputable def ec99905_9416_1_681 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1066760) ec99905_9416_1_142 (ec99905_9416_1_659 e a)

@[reducible] noncomputable def ec99905_9416_1_697 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_82 (ec99905_9416_1_214 e a) (ec99905_9416_1_643 e a)

@[reducible] noncomputable def ec99905_9416_1_716 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_172) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) ec99905_9416_1_172 (ec99905_9416_1_92 e) (ec99905_9416_1_665 e a)

@[reducible] noncomputable def ec99905_9416_1_717 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_157) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) ec99905_9416_1_157 (ec99905_9416_1_92 e) (ec99905_9416_1_662 e a)

@[reducible] noncomputable def ec99905_9416_1_721 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_166) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23000) ec99905_9416_1_166 (ec99905_9416_1_151 e) (ec99905_9416_1_671 e a)

@[reducible] noncomputable def ec99905_9416_1_730 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_176) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17120) ec99905_9416_1_176 ec99905_9416_1_268 (ec99905_9416_1_670 e a)

@[reducible] noncomputable def ec99905_9416_1_733 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_122) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_122 ec99905_9416_1_245 (ec99905_9416_1_697 e a)

@[reducible] noncomputable def ec99905_9416_1_738 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_189) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) ec99905_9416_1_189 (ec99905_9416_1_151 e) (ec99905_9416_1_716 e a)

@[reducible] noncomputable def ec99905_9416_1_739 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_195) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) ec99905_9416_1_195 (ec99905_9416_1_151 e) (ec99905_9416_1_717 e a)

@[reducible] noncomputable def ec99905_9416_1_745 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_196) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23000) ec99905_9416_1_196 (ec99905_9416_1_232 e a) (ec99905_9416_1_721 e a)

@[reducible] noncomputable def ec99905_9416_1_751 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_159 (ec99905_9416_1_218 e) (ec99905_9416_1_733 e a)

@[reducible] noncomputable def ec99905_9416_1_752 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_198) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17120) ec99905_9416_1_198 ec99905_9416_1_249 (ec99905_9416_1_730 e a)

@[reducible] noncomputable def ec99905_9416_1_760 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_206) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) ec99905_9416_1_206 ec99905_9416_1_268 (ec99905_9416_1_739 e a)

@[reducible] noncomputable def ec99905_9416_1_761 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_201) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) ec99905_9416_1_201 ec99905_9416_1_268 (ec99905_9416_1_738 e a)

@[reducible] noncomputable def ec99905_9416_1_765 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_192) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_192 (ec99905_9416_1_102 e) (ec99905_9416_1_751 e a)

@[reducible] noncomputable def ec99905_9416_1_767 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_210) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23000) ec99905_9416_1_210 ec99905_9416_1_268 (ec99905_9416_1_745 e a)

@[reducible] noncomputable def ec99905_9416_1_772 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_207) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_207 (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e) (ec99905_9416_1_765 e a)

@[reducible] noncomputable def ec99905_9416_1_774 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17120) ec99905_9416_1_212 (ec99905_9416_1_403 e a) (ec99905_9416_1_752 e a)

@[reducible] noncomputable def ec99905_9416_1_776 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_220) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) ec99905_9416_1_220 ec99905_9416_1_249 (ec99905_9416_1_760 e a)

@[reducible] noncomputable def ec99905_9416_1_777 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_219) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) ec99905_9416_1_219 (ec99905_9416_1_250 e) (ec99905_9416_1_761 e a)

@[reducible] noncomputable def ec99905_9416_1_779 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_227) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_227 (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) (ec99905_9416_1_772 e a)

@[reducible] noncomputable def ec99905_9416_1_781 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_225) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23000) ec99905_9416_1_225 ec99905_9416_1_249 (ec99905_9416_1_767 e a)

@[reducible] noncomputable def ec99905_9416_1_786 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a)

@[reducible] noncomputable def ec99905_9416_1_798 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_243) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_243 a (ec99905_9416_1_779 e a)

@[reducible] noncomputable def ec99905_9416_1_799 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_247) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) ec99905_9416_1_247 ec99905_9416_1_249 (ec99905_9416_1_777 e a)

@[reducible] noncomputable def ec99905_9416_1_802 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_252) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) ec99905_9416_1_252 (ec99905_9416_1_403 e a) (ec99905_9416_1_776 e a)

@[reducible] noncomputable def ec99905_9416_1_805 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_264) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) ec99905_9416_1_264 (ec99905_9416_1_32 e) (ec99905_9416_1_799 e a)

@[reducible] noncomputable def ec99905_9416_1_806 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_248) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23000) ec99905_9416_1_248 (ec99905_9416_1_403 e a) (ec99905_9416_1_781 e a)

@[reducible] noncomputable def ec99905_9416_1_809 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a)

@[reducible] noncomputable def ec99905_9416_1_824 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_263) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_263 (ec99905_9416_1_374 e a) (ec99905_9416_1_798 e a)

@[reducible] noncomputable def ec99905_9416_1_829 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23000) ec99905_9416_1_261 (ec99905_9416_1_806 e a)

@[reducible] noncomputable def ec99905_9416_1_840 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_273) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) ec99905_9416_1_273 (ec99905_9416_1_403 e a) (ec99905_9416_1_805 e a)

@[reducible] noncomputable def ec99905_9416_1_847 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a)

@[reducible] noncomputable def ec99905_9416_1_857 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_284) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_284 (ec99905_9416_1_581 e a) (ec99905_9416_1_824 e a)

@[reducible] noncomputable def ec99905_9416_1_861 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_308) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_308 (ec99905_9416_1_297 e a) (ec99905_9416_1_857 e a)

@[reducible] noncomputable def ec99905_9416_1_864 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_327 (ec99905_9416_1_145 e a) (ec99905_9416_1_861 e a)

@[reducible] noncomputable def ec99905_9416_1_867 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_346) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_346 (ec99905_9416_1_528 e a) (ec99905_9416_1_864 e a)

@[reducible] noncomputable def ec99905_9416_1_872 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_381) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_381 (ec99905_9416_1_455 e a) (ec99905_9416_1_867 e a)

@[reducible] noncomputable def ec99905_9416_1_876 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_390) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_390 (ec99905_9416_1_541 e a) (ec99905_9416_1_872 e a)

@[reducible] noncomputable def ec99905_9416_1_878 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_416) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) ec99905_9416_1_416 (ec99905_9416_1_453 e a) (ec99905_9416_1_876 e a)

@[reducible] noncomputable def ec99905_9416_1_879 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)

@[reducible] noncomputable def ec99905_9416_1_1181 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_597 e a

@[reducible] noncomputable def ec99905_9416_1_1183 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_247) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_799 e a

@[reducible] noncomputable def ec99905_9416_1_1185 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_374 e a

@[reducible] noncomputable def ec99905_9416_1_1196 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_786 e a

@[reducible] noncomputable def ec99905_9416_1_1204 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_403 e a

@[reducible] noncomputable def ec99905_9416_1_1210 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_374 e a

@[reducible] noncomputable def ec99905_9416_1_1211 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_232 e a

@[reducible] noncomputable def ec99905_9416_1_1215 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_198) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_752 e a

@[reducible] noncomputable def ec99905_9416_1_1219 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_597 e a

@[reducible] noncomputable def ec99905_9416_1_1222 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_235 e a

@[reducible] noncomputable def ec99905_9416_1_1226 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_247) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_799 e a

@[reducible] noncomputable def ec99905_9416_1_1227 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real → Prop :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_384 e a

@[reducible] noncomputable def ec99905_9416_1_1232 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_677 e a

@[reducible] noncomputable def ec99905_9416_1_1233 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_518 e a

@[reducible] noncomputable def ec99905_9416_1_1234 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_809 e a

@[reducible] noncomputable def ec99905_9416_1_1235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_157) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_717 e a

@[reducible] noncomputable def ec99905_9416_1_1236 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_436 e a

@[reducible] noncomputable def ec99905_9416_1_1244 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_412 e a

@[reducible] noncomputable def ec99905_9416_1_1250 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_345 e a

@[reducible] noncomputable def ec99905_9416_1_1252 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_681 e a

@[reducible] noncomputable def ec99905_9416_1_1254 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_220) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_776 e a

@[reducible] noncomputable def ec99905_9416_1_1263 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_472 e a

@[reducible] noncomputable def ec99905_9416_1_1267 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) ec99905_9416_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_515 e a

@[reducible] noncomputable def ec99905_9416_1_1281 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_247) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1226 e a

@[reducible] noncomputable def ec99905_9416_1_1283 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1210 e a

@[reducible] noncomputable def ec99905_9416_1_1285 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1219 e a

@[reducible] noncomputable def ec99905_9416_1_1303 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1222 e a

@[reducible] noncomputable def ec99905_9416_1_1304 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1233 e a

@[reducible] noncomputable def ec99905_9416_1_1305 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1236 e a

@[reducible] noncomputable def ec99905_9416_1_1306 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1210 e a

@[reducible] noncomputable def ec99905_9416_1_1307 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1250 e a

@[reducible] noncomputable def ec99905_9416_1_1309 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real → Prop :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1227 e a

@[reducible] noncomputable def ec99905_9416_1_1310 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1263 e a

@[reducible] noncomputable def ec99905_9416_1_1315 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1196 e a

@[reducible] noncomputable def ec99905_9416_1_1317 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1244 e a

@[reducible] noncomputable def ec99905_9416_1_1318 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1211 e a

@[reducible] noncomputable def ec99905_9416_1_1321 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1252 e a

@[reducible] noncomputable def ec99905_9416_1_1327 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_220) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1254 e a

@[reducible] noncomputable def ec99905_9416_1_1336 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1204 e a

@[reducible] noncomputable def ec99905_9416_1_1339 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1234 e a

@[reducible] noncomputable def ec99905_9416_1_1340 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1232 e a

@[reducible] noncomputable def ec99905_9416_1_1346 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) ec99905_9416_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1267 e a

@[reducible] noncomputable def ec99905_9416_1_1351 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_157) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1235 e a

@[reducible] noncomputable def ec99905_9416_1_1365 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_198) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1215 e a

@[reducible] noncomputable def ec99905_9642_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) (nat_lit 1)

@[reducible] noncomputable def ec99905_9642_1_5 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_9642_1_8 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_5 e)

@[reducible] noncomputable def ec99905_9642_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_1

@[reducible] noncomputable def ec99905_9642_1_12 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_4 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_9642_1_14 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_4 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_9642_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_9

@[reducible] noncomputable def ec99905_9642_1_17 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_14 e)

@[reducible] noncomputable def ec99905_9642_1_18 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_12 e)

@[reducible] noncomputable def ec99905_9642_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_15

@[reducible] noncomputable def ec99905_9642_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_19

@[reducible] noncomputable def ec99905_9642_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_20

@[reducible] noncomputable def ec99905_9642_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_22

@[reducible] noncomputable def ec99905_9642_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_23

@[reducible] noncomputable def ec99905_9642_1_26 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9642_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_25

@[reducible] noncomputable def ec99905_9642_1_28 :
    Real :=
  Real.exp ec99905_9642_1_26

@[reducible] noncomputable def ec99905_9642_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_27

@[reducible] noncomputable def ec99905_9642_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9642_1_28

@[reducible] noncomputable def ec99905_9642_1_32 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_21 (ec99905_9642_1_14 e) ec99905_9642_1_11

@[reducible] noncomputable def ec99905_9642_1_33 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_21 (ec99905_9642_1_12 e) ec99905_9642_1_10

@[reducible] noncomputable def ec99905_9642_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_30

@[reducible] noncomputable def ec99905_9642_1_38 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_9642_1_32 e)

@[reducible] noncomputable def ec99905_9642_1_42 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_32 e)

@[reducible] noncomputable def ec99905_9642_1_43 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_33 e)

@[reducible] noncomputable def ec99905_9642_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_38 e)

@[reducible] noncomputable def ec99905_9642_1_53 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) (nat_lit 1) (ec99905_9642_1_43 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81003282480))

@[reducible] noncomputable def ec99905_9642_1_60 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)

@[reducible] noncomputable def ec99905_9642_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_60 e)

@[reducible] noncomputable def ec99905_9642_1_72 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) ec99905_9642_1_1 ec99905_9642_1_13 (ec99905_9642_1_53 e)

@[reducible] noncomputable def ec99905_9642_1_77 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_9) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) ec99905_9642_1_9 (ec99905_9642_1_8 e) (ec99905_9642_1_72 e)

@[reducible] noncomputable def ec99905_9642_1_93 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) ec99905_9642_1_15 (ec99905_9642_1_42 e) (ec99905_9642_1_77 e)

@[reducible] noncomputable def ec99905_9642_1_96 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) ec99905_9642_1_19 (ec99905_9642_1_17 e) (ec99905_9642_1_93 e)

@[reducible] noncomputable def ec99905_9642_1_101 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) ec99905_9642_1_20 (ec99905_9642_1_18 e) (ec99905_9642_1_96 e)

@[reducible] noncomputable def ec99905_9642_1_104 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) ec99905_9642_1_22 ec99905_9642_1_31 (ec99905_9642_1_101 e)

@[reducible] noncomputable def ec99905_9642_1_105 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) ec99905_9642_1_23 ec99905_9642_1_26 (ec99905_9642_1_104 e)

@[reducible] noncomputable def ec99905_9642_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) ec99905_9642_1_25 (ec99905_9642_1_44 e) (ec99905_9642_1_105 e)

@[reducible] noncomputable def ec99905_9642_1_110 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) ec99905_9642_1_27 (ec99905_9642_1_32 e) (ec99905_9642_1_109 e)

@[reducible] noncomputable def ec99905_9642_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) ec99905_9642_1_30 (ec99905_9642_1_63 e) (ec99905_9642_1_110 e)

@[reducible] noncomputable def ec99905_9642_1_116 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)

@[reducible] noncomputable def ec99905_9724_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_4 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_9724_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_14 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_9724_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec99905_9724_1_6

@[reducible] noncomputable def ec99905_9724_1_16 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9724_1_4 e)

@[reducible] noncomputable def ec99905_9724_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_0

@[reducible] noncomputable def ec99905_9724_1_22 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_2 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_9724_1_24 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_2 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_9724_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_18

@[reducible] noncomputable def ec99905_9724_1_28 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9724_1_22 e)

@[reducible] noncomputable def ec99905_9724_1_29 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9724_1_24 e)

@[reducible] noncomputable def ec99905_9724_1_32 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_2 (ec99905_9724_1_14 e)

@[reducible] noncomputable def ec99905_9724_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_26

@[reducible] noncomputable def ec99905_9724_1_40 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9724_1_28 e)

@[reducible] noncomputable def ec99905_9724_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_38

@[reducible] noncomputable def ec99905_9724_1_42 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec99905_9724_1_24 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec99905_9724_1_43 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) (nat_lit 1) ec99905_9724_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6912280094753200))

@[reducible] noncomputable def ec99905_9724_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_41

@[reducible] noncomputable def ec99905_9724_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_46

@[reducible] noncomputable def ec99905_9724_1_49 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_27 (ec99905_9724_1_28 e)

@[reducible] noncomputable def ec99905_9724_1_51 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_9724_1_14 e) ec99905_9724_1_13

@[reducible] noncomputable def ec99905_9724_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_48

@[reducible] noncomputable def ec99905_9724_1_53 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec99905_9724_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_52

@[reducible] noncomputable def ec99905_9724_1_56 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9724_1_58 :
    Real :=
  Real.exp ec99905_9724_1_56

@[reducible] noncomputable def ec99905_9724_1_59 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_2 (ec99905_9724_1_51 e)

@[reducible] noncomputable def ec99905_9724_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_9724_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_55

@[reducible] noncomputable def ec99905_9724_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_49 e ec99905_9724_1_20

@[reducible] noncomputable def ec99905_9724_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9724_1_58

@[reducible] noncomputable def ec99905_9724_1_66 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_49 e (ec99905_9724_1_32 e)

@[reducible] noncomputable def ec99905_9724_1_67 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_49 e ec99905_9724_1_30

@[reducible] noncomputable def ec99905_9724_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_61

@[reducible] noncomputable def ec99905_9724_1_69 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_45 (ec99905_9724_1_24 e) ec99905_9724_1_17

@[reducible] noncomputable def ec99905_9724_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_9724_1_69 e)

@[reducible] noncomputable def ec99905_9724_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_68

@[reducible] noncomputable def ec99905_9724_1_76 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9724_1_69 e)

@[reducible] noncomputable def ec99905_9724_1_78 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9724_1_70 e)

@[reducible] noncomputable def ec99905_9724_1_79 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_27 (ec99905_9724_1_59 e)

@[reducible] noncomputable def ec99905_9724_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_75

@[reducible] noncomputable def ec99905_9724_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_80

@[reducible] noncomputable def ec99905_9724_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_81

@[reducible] noncomputable def ec99905_9724_1_84 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_27 ec99905_9724_1_53 (ec99905_9724_1_24 e)

@[reducible] noncomputable def ec99905_9724_1_85 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_79 e ec99905_9724_1_20

@[reducible] noncomputable def ec99905_9724_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_82

@[reducible] noncomputable def ec99905_9724_1_87 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9724_1_84 e)

@[reducible] noncomputable def ec99905_9724_1_88 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_45 (ec99905_9724_1_22 e) (ec99905_9724_1_51 e)

@[reducible] noncomputable def ec99905_9724_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_86

@[reducible] noncomputable def ec99905_9724_1_90 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_79 e (ec99905_9724_1_28 e)

@[reducible] noncomputable def ec99905_9724_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_89

@[reducible] noncomputable def ec99905_9724_1_92 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9724_1_88 e)

@[reducible] noncomputable def ec99905_9724_1_111 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_66 e) (ec99905_9724_1_67 e)

@[reducible] noncomputable def ec99905_9724_1_113 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_79 e (ec99905_9724_1_63 e)

@[reducible] noncomputable def ec99905_9724_1_114 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec99905_9724_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec99905_9724_1_6 (ec99905_9724_1_84 e) (ec99905_9724_1_42 e)

@[reducible] noncomputable def ec99905_9724_1_118 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_0 (ec99905_9724_1_87 e) ec99905_9724_1_43

@[reducible] noncomputable def ec99905_9724_1_129 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e)

@[reducible] noncomputable def ec99905_9724_1_154 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_18 ec99905_9724_1_60 (ec99905_9724_1_118 e)

@[reducible] noncomputable def ec99905_9724_1_157 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_26 ec99905_9724_1_9 (ec99905_9724_1_154 e)

@[reducible] noncomputable def ec99905_9724_1_167 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_38 ec99905_9724_1_10 (ec99905_9724_1_157 e)

@[reducible] noncomputable def ec99905_9724_1_178 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_41 ec99905_9724_1_12 (ec99905_9724_1_167 e)

@[reducible] noncomputable def ec99905_9724_1_194 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_46 ec99905_9724_1_65 (ec99905_9724_1_178 e)

@[reducible] noncomputable def ec99905_9724_1_197 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_48 ec99905_9724_1_56 (ec99905_9724_1_194 e)

@[reducible] noncomputable def ec99905_9724_1_203 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_52 (ec99905_9724_1_78 e) (ec99905_9724_1_197 e)

@[reducible] noncomputable def ec99905_9724_1_205 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_55 (ec99905_9724_1_69 e) (ec99905_9724_1_203 e)

@[reducible] noncomputable def ec99905_9724_1_210 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_61 (ec99905_9724_1_92 e) (ec99905_9724_1_205 e)

@[reducible] noncomputable def ec99905_9724_1_213 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_68 (ec99905_9724_1_90 e) (ec99905_9724_1_210 e)

@[reducible] noncomputable def ec99905_9724_1_215 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_75 (ec99905_9724_1_76 e) (ec99905_9724_1_213 e)

@[reducible] noncomputable def ec99905_9724_1_216 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_80 (ec99905_9724_1_29 e) (ec99905_9724_1_215 e)

@[reducible] noncomputable def ec99905_9724_1_217 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_81) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_81 (ec99905_9724_1_28 e) (ec99905_9724_1_216 e)

@[reducible] noncomputable def ec99905_9724_1_218 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_82 (ec99905_9724_1_66 e) (ec99905_9724_1_217 e)

@[reducible] noncomputable def ec99905_9724_1_220 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_86) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_86 (ec99905_9724_1_67 e) (ec99905_9724_1_218 e)

@[reducible] noncomputable def ec99905_9724_1_223 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_89) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) ec99905_9724_1_89 (ec99905_9724_1_16 e) (ec99905_9724_1_220 e)

@[reducible] noncomputable def ec99905_9724_1_224 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)

@[reducible] noncomputable def ec99905_9818_1_2 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_9818_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) (nat_lit 1)

@[reducible] noncomputable def ec99905_9818_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_3

@[reducible] noncomputable def ec99905_9818_1_11 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_2 e)

@[reducible] noncomputable def ec99905_9818_1_12 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_5 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_9818_1_14 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_5 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_9818_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_10

@[reducible] noncomputable def ec99905_9818_1_18 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_14 e)

@[reducible] noncomputable def ec99905_9818_1_20 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_12 e)

@[reducible] noncomputable def ec99905_9818_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_15

@[reducible] noncomputable def ec99905_9818_1_22 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) (nat_lit 1) ec99905_9818_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26731083214500))

@[reducible] noncomputable def ec99905_9818_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_21

@[reducible] noncomputable def ec99905_9818_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_23

@[reducible] noncomputable def ec99905_9818_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_25

@[reducible] noncomputable def ec99905_9818_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_26

@[reducible] noncomputable def ec99905_9818_1_30 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_24 (ec99905_9818_1_14 e)

@[reducible] noncomputable def ec99905_9818_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_29

@[reducible] noncomputable def ec99905_9818_1_32 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9818_1_33 :
    Real :=
  Real.exp ec99905_9818_1_32

@[reducible] noncomputable def ec99905_9818_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_31

@[reducible] noncomputable def ec99905_9818_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9818_1_33

@[reducible] noncomputable def ec99905_9818_1_37 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_24 (ec99905_9818_1_12 e) ec99905_9818_1_9

@[reducible] noncomputable def ec99905_9818_1_38 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_30 e ec99905_9818_1_9

@[reducible] noncomputable def ec99905_9818_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_35

@[reducible] noncomputable def ec99905_9818_1_40 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_30 e ec99905_9818_1_8

@[reducible] noncomputable def ec99905_9818_1_42 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_9818_1_37 e)

@[reducible] noncomputable def ec99905_9818_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_38 e)

@[reducible] noncomputable def ec99905_9818_1_45 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_37 e)

@[reducible] noncomputable def ec99905_9818_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_39

@[reducible] noncomputable def ec99905_9818_1_47 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_40 e)

@[reducible] noncomputable def ec99905_9818_1_48 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_42 e)

@[reducible] noncomputable def ec99905_9818_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_46

@[reducible] noncomputable def ec99905_9818_1_61 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_16 (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)

@[reducible] noncomputable def ec99905_9818_1_64 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_16 (ec99905_9818_1_40 e) (ec99905_9818_1_2 e)

@[reducible] noncomputable def ec99905_9818_1_67 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_61 e)

@[reducible] noncomputable def ec99905_9818_1_68 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_64 e)

@[reducible] noncomputable def ec99905_9818_1_72 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_3 ec99905_9818_1_36 ec99905_9818_1_22

@[reducible] noncomputable def ec99905_9818_1_93 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_10 ec99905_9818_1_32 ec99905_9818_1_72

@[reducible] noncomputable def ec99905_9818_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_15 (ec99905_9818_1_48 e) ec99905_9818_1_93

@[reducible] noncomputable def ec99905_9818_1_118 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_21) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_21 (ec99905_9818_1_37 e) (ec99905_9818_1_109 e)

@[reducible] noncomputable def ec99905_9818_1_121 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_23 (ec99905_9818_1_67 e) (ec99905_9818_1_118 e)

@[reducible] noncomputable def ec99905_9818_1_125 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_25 (ec99905_9818_1_44 e) (ec99905_9818_1_121 e)

@[reducible] noncomputable def ec99905_9818_1_126 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_26 (ec99905_9818_1_11 e) (ec99905_9818_1_125 e)

@[reducible] noncomputable def ec99905_9818_1_130 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_29 (ec99905_9818_1_68 e) (ec99905_9818_1_126 e)

@[reducible] noncomputable def ec99905_9818_1_131 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_31 (ec99905_9818_1_47 e) (ec99905_9818_1_130 e)

@[reducible] noncomputable def ec99905_9818_1_132 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_35) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_35 (ec99905_9818_1_45 e) (ec99905_9818_1_131 e)

@[reducible] noncomputable def ec99905_9818_1_133 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_39) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_39 (ec99905_9818_1_20 e) (ec99905_9818_1_132 e)

@[reducible] noncomputable def ec99905_9818_1_135 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_46 (ec99905_9818_1_18 e) (ec99905_9818_1_133 e)

@[reducible] noncomputable def ec99905_9818_1_141 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)

/-! ## Terminal compilation -/

@[reducible] noncomputable def ec99905_10398_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400020) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553862148) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_16 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_20 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_23 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_10398_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_37 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_50 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_10398_1_19

@[reducible] noncomputable def ec99905_10398_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) ec99905_10398_1_14

@[reducible] noncomputable def ec99905_10398_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_10398_1_36

@[reducible] noncomputable def ec99905_10398_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_10398_1_2

@[reducible] noncomputable def ec99905_10398_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_10398_1_28

@[reducible] noncomputable def ec99905_10398_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_10

@[reducible] noncomputable def ec99905_10398_1_61 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_10398_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_19

@[reducible] noncomputable def ec99905_10398_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) ec99905_10398_1_12

@[reducible] noncomputable def ec99905_10398_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_18

@[reducible] noncomputable def ec99905_10398_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) ec99905_10398_1_8

@[reducible] noncomputable def ec99905_10398_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_26

@[reducible] noncomputable def ec99905_10398_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_41

@[reducible] noncomputable def ec99905_10398_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec99905_10398_1_9

@[reducible] noncomputable def ec99905_10398_1_70 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec99905_10398_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec99905_10398_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec99905_10398_1_9

@[reducible] noncomputable def ec99905_10398_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_10398_1_34

@[reducible] noncomputable def ec99905_10398_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_10398_1_39

@[reducible] noncomputable def ec99905_10398_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_4

@[reducible] noncomputable def ec99905_10398_1_76 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec99905_10398_1_2 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_10398_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec99905_10398_1_2

@[reducible] noncomputable def ec99905_10398_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_42

@[reducible] noncomputable def ec99905_10398_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_10398_1_15

@[reducible] noncomputable def ec99905_10398_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec99905_10398_1_24

@[reducible] noncomputable def ec99905_10398_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) ec99905_10398_1_21

@[reducible] noncomputable def ec99905_10398_1_88 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_17 (ec99905_10398_1_23 e)

@[reducible] noncomputable def ec99905_10398_1_91 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_17 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_10398_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec99905_10398_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69

@[reducible] noncomputable def ec99905_10398_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_65

@[reducible] noncomputable def ec99905_10398_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) ec99905_10398_1_80

@[reducible] noncomputable def ec99905_10398_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_67

@[reducible] noncomputable def ec99905_10398_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_75

@[reducible] noncomputable def ec99905_10398_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) ec99905_10398_1_64

@[reducible] noncomputable def ec99905_10398_1_108 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.log (ec99905_10398_1_91 e)

@[reducible] noncomputable def ec99905_10398_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_63

@[reducible] noncomputable def ec99905_10398_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_59

@[reducible] noncomputable def ec99905_10398_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_68

@[reducible] noncomputable def ec99905_10398_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_10398_1_57

@[reducible] noncomputable def ec99905_10398_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_10398_1_78

@[reducible] noncomputable def ec99905_10398_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_10398_1_58

@[reducible] noncomputable def ec99905_10398_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) ec99905_10398_1_66

@[reducible] noncomputable def ec99905_10398_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_77

@[reducible] noncomputable def ec99905_10398_1_127 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_63) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_10398_1_63

@[reducible] noncomputable def ec99905_10398_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec99905_10398_1_79

@[reducible] noncomputable def ec99905_10398_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_10398_1_73

@[reducible] noncomputable def ec99905_10398_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) ec99905_10398_1_51

@[reducible] noncomputable def ec99905_10398_1_137 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)

@[reducible] noncomputable def ec99905_10398_1_143 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_17 (ec99905_10398_1_61 e)

@[reducible] noncomputable def ec99905_10398_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_164 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_10398_1_88 e)

@[reducible] noncomputable def ec99905_10398_1_171 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_91 e)

@[reducible] noncomputable def ec99905_10398_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec99905_10398_1_128

@[reducible] noncomputable def ec99905_10398_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_125

@[reducible] noncomputable def ec99905_10398_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_113

@[reducible] noncomputable def ec99905_10398_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_96

@[reducible] noncomputable def ec99905_10398_1_192 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109

@[reducible] noncomputable def ec99905_10398_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_110

@[reducible] noncomputable def ec99905_10398_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) ec99905_10398_1_97

@[reducible] noncomputable def ec99905_10398_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_100

@[reducible] noncomputable def ec99905_10398_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) ec99905_10398_1_124

@[reducible] noncomputable def ec99905_10398_1_225 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec99905_10398_1_143 e)

@[reducible] noncomputable def ec99905_10398_1_227 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_171 e)

@[reducible] noncomputable def ec99905_10398_1_228 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_10398_1_143 e)

@[reducible] noncomputable def ec99905_10398_1_232 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec99905_10398_1_137 e)

@[reducible] noncomputable def ec99905_10398_1_233 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)

@[reducible] noncomputable def ec99905_10398_1_235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_10398_1_137 e)

@[reducible] noncomputable def ec99905_10398_1_240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400020) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400020) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400020))

@[reducible] noncomputable def ec99905_10398_1_241 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_233 e)

@[reducible] noncomputable def ec99905_10398_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_10398_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec99905_10398_1_249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 92))

@[reducible] noncomputable def ec99905_10398_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_193

@[reducible] noncomputable def ec99905_10398_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

@[reducible] noncomputable def ec99905_10398_1_257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_10398_1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264670000))

@[reducible] noncomputable def ec99905_10398_1_263 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  ec99905_10398_1_16 ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec99905_10398_1_264 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6549405704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6549405704) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6549405704))

@[reducible] noncomputable def ec99905_10398_1_265 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94447329657392904297472))

@[reducible] noncomputable def ec99905_10398_1_266 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  ec99905_10398_1_20 ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec99905_10398_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec99905_10398_1_179

@[reducible] noncomputable def ec99905_10398_1_276 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80012) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80012))

@[reducible] noncomputable def ec99905_10398_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_212

@[reducible] noncomputable def ec99905_10398_1_278 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99905_10398_1_37 ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_10398_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 259498800))

@[reducible] noncomputable def ec99905_10398_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80804))

@[reducible] noncomputable def ec99905_10398_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553862148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553862148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553862148) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6553862148))

@[reducible] noncomputable def ec99905_10398_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_181

@[reducible] noncomputable def ec99905_10398_1_293 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 802640))

@[reducible] noncomputable def ec99905_10398_1_301 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10398_1_233 e)

@[reducible] noncomputable def ec99905_10398_1_310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_291

@[reducible] noncomputable def ec99905_10398_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec99905_10398_1_270

@[reducible] noncomputable def ec99905_10398_1_337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_251

@[reducible] noncomputable def ec99905_10398_1_347 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_241 e ec99905_10398_1_46

@[reducible] noncomputable def ec99905_10398_1_359 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec99905_10398_1_322

@[reducible] noncomputable def ec99905_10398_1_362 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_117 (ec99905_10398_1_143 e)

@[reducible] noncomputable def ec99905_10398_1_377 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_10398_1_56 (ec99905_10398_1_61 e)

@[reducible] noncomputable def ec99905_10398_1_388 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_303 (ec99905_10398_1_88 e)

@[reducible] noncomputable def ec99905_10398_1_392 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_10398_1_412 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_17 (ec99905_10398_1_377 e)

@[reducible] noncomputable def ec99905_10398_1_422 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_362 e ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_429 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_10398_1_71))))

@[reducible] noncomputable def ec99905_10398_1_434 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_412 e)

@[reducible] noncomputable def ec99905_10398_1_440 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_388 e ec99905_10398_1_81

@[reducible] noncomputable def ec99905_10398_1_452 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_117 ec99905_10398_1_169 (ec99905_10398_1_143 e)

@[reducible] noncomputable def ec99905_10398_1_460 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec99905_10398_1_429

@[reducible] noncomputable def ec99905_10398_1_463 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10398_1_429

@[reducible] noncomputable def ec99905_10398_1_464 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_388 e ec99905_10398_1_62

@[reducible] noncomputable def ec99905_10398_1_465 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8241876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8241876) (nat_lit 1) ec99905_10398_1_392 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8241876))

@[reducible] noncomputable def ec99905_10398_1_466 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_10398_1_464 e)

@[reducible] noncomputable def ec99905_10398_1_467 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) ec99905_10398_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) ec99905_10398_1_8 ec99905_10398_1_156 ec99905_10398_1_293

@[reducible] noncomputable def ec99905_10398_1_469 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_19) :=
  ec99905_10398_1_50 ec99905_10398_1_172 ec99905_10398_1_278

@[reducible] noncomputable def ec99905_10398_1_470 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6549405704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) ec99905_10398_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6549405704) ec99905_10398_1_12 ec99905_10398_1_156 ec99905_10398_1_264

@[reducible] noncomputable def ec99905_10398_1_471 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_10398_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec99905_10398_1_36 ec99905_10398_1_159 ec99905_10398_1_248

@[reducible] noncomputable def ec99905_10398_1_473 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99905_10398_1_37 ec99905_10398_1_396 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_10398_1_474 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) (nat_lit 1) ec99905_10398_1_392 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8201476))

@[reducible] noncomputable def ec99905_10398_1_481 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_303 (ec99905_10398_1_143 e) ec99905_10398_1_72

@[reducible] noncomputable def ec99905_10398_1_488 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_452 e)

@[reducible] noncomputable def ec99905_10398_1_489 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec99905_10398_1_440 e)

@[reducible] noncomputable def ec99905_10398_1_491 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_464 e)

@[reducible] noncomputable def ec99905_10398_1_502 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e)

@[reducible] noncomputable def ec99905_10398_1_505 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) ec99905_10398_1_21) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80012) ec99905_10398_1_21 (ec99905_10398_1_233 e) ec99905_10398_1_276

@[reducible] noncomputable def ec99905_10398_1_512 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_466 e)

@[reducible] noncomputable def ec99905_10398_1_522 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_481 e)

@[reducible] noncomputable def ec99905_10398_1_525 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_10398_1_481 e)

@[reducible] noncomputable def ec99905_10398_1_542 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_16 (ec99905_10398_1_440 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec99905_10398_1_544 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_10398_1_377 e) ec99905_10398_1_52

@[reducible] noncomputable def ec99905_10398_1_560 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_412 e) ec99905_10398_1_159

@[reducible] noncomputable def ec99905_10398_1_562 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_37 (ec99905_10398_1_481 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_10398_1_575 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471

@[reducible] noncomputable def ec99905_10398_1_579 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_37 (ec99905_10398_1_512 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_10398_1_589 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_117 (ec99905_10398_1_481 e)

@[reducible] noncomputable def ec99905_10398_1_590 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201876) (nat_lit 1) (ec99905_10398_1_522 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8201876))

@[reducible] noncomputable def ec99905_10398_1_591 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_17 (ec99905_10398_1_544 e)

@[reducible] noncomputable def ec99905_10398_1_592 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_117 ec99905_10398_1_396 (ec99905_10398_1_88 e)

@[reducible] noncomputable def ec99905_10398_1_604 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_362 e ec99905_10398_1_396

@[reducible] noncomputable def ec99905_10398_1_605 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_481 e) (ec99905_10398_1_143 e)

@[reducible] noncomputable def ec99905_10398_1_609 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_591 e)

@[reducible] noncomputable def ec99905_10398_1_616 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec99905_10398_1_9) :=
  ec99905_10398_1_70 ec99905_10398_1_396 ec99905_10398_1_266

@[reducible] noncomputable def ec99905_10398_1_618 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8241876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8241876) ec99905_10398_1_26 ec99905_10398_1_86 ec99905_10398_1_465

@[reducible] noncomputable def ec99905_10398_1_626 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) ec99905_10398_1_42 ec99905_10398_1_86 ec99905_10398_1_474

@[reducible] noncomputable def ec99905_10398_1_627 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_10398_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_76 (ec99905_10398_1_412 e) ec99905_10398_1_263

@[reducible] noncomputable def ec99905_10398_1_628 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_241 e (ec99905_10398_1_502 e)

@[reducible] noncomputable def ec99905_10398_1_629 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_37 (ec99905_10398_1_592 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_10398_1_631 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec99905_10398_1_591 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_10398_1_634 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_18 ec99905_10398_1_429 ec99905_10398_1_262

@[reducible] noncomputable def ec99905_10398_1_636 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_20 (ec99905_10398_1_592 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec99905_10398_1_638 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_4 ec99905_10398_1_429 ec99905_10398_1_286

@[reducible] noncomputable def ec99905_10398_1_639 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_37 (ec99905_10398_1_591 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_10398_1_642 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_10398_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_10398_1_39 ec99905_10398_1_429 ec99905_10398_1_245

@[reducible] noncomputable def ec99905_10398_1_643 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_362 e (ec99905_10398_1_440 e)

@[reducible] noncomputable def ec99905_10398_1_645 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_589 e ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_646 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_10398_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_10398_1_34 (ec99905_10398_1_452 e) ec99905_10398_1_252

@[reducible] noncomputable def ec99905_10398_1_650 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec99905_10398_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec99905_10398_1_24 (ec99905_10398_1_452 e) ec99905_10398_1_249

@[reducible] noncomputable def ec99905_10398_1_651 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_127 (ec99905_10398_1_143 e) ec99905_10398_1_469

@[reducible] noncomputable def ec99905_10398_1_655 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_643 e)

@[reducible] noncomputable def ec99905_10398_1_656 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10398_1_643 e)

@[reducible] noncomputable def ec99905_10398_1_659 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_116 (ec99905_10398_1_481 e) (ec99905_10398_1_143 e)

@[reducible] noncomputable def ec99905_10398_1_661 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec99905_10398_1_643 e)

@[reducible] noncomputable def ec99905_10398_1_662 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_643 e)

@[reducible] noncomputable def ec99905_10398_1_663 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) ec99905_10398_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) ec99905_10398_1_14 (ec99905_10398_1_502 e) ec99905_10398_1_289

@[reducible] noncomputable def ec99905_10398_1_667 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Prop :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10398_1_656 e)

@[reducible] noncomputable def ec99905_10398_1_671 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_10398_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_10398_1_15 (ec99905_10398_1_491 e) ec99905_10398_1_257

@[reducible] noncomputable def ec99905_10398_1_672 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_655 e)

@[reducible] noncomputable def ec99905_10398_1_676 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_10398_1_95 ec99905_10398_1_616

@[reducible] noncomputable def ec99905_10398_1_684 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_50 (ec99905_10398_1_143 e) (ec99905_10398_1_562 e)

@[reducible] noncomputable def ec99905_10398_1_695 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642

@[reducible] noncomputable def ec99905_10398_1_729 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_117 (ec99905_10398_1_659 e)

@[reducible] noncomputable def ec99905_10398_1_734 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec99905_10398_1_9) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_70 (ec99905_10398_1_88 e) (ec99905_10398_1_636 e)

@[reducible] noncomputable def ec99905_10398_1_740 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_41 (ec99905_10398_1_592 e) ec99905_10398_1_265

@[reducible] noncomputable def ec99905_10398_1_741 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_192 (ec99905_10398_1_651 e)

@[reducible] noncomputable def ec99905_10398_1_748 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_117 ec99905_10398_1_393 (ec99905_10398_1_440 e)

@[reducible] noncomputable def ec99905_10398_1_756 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_589 e ec99905_10398_1_396

@[reducible] noncomputable def ec99905_10398_1_766 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_10398_1_57) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec99905_10398_1_57 ec99905_10398_1_159 (ec99905_10398_1_627 e)

@[reducible] noncomputable def ec99905_10398_1_772 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_592 e) ec99905_10398_1_396

@[reducible] noncomputable def ec99905_10398_1_774 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) ec99905_10398_1_66) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) ec99905_10398_1_66 ec99905_10398_1_429 ec99905_10398_1_467

@[reducible] noncomputable def ec99905_10398_1_775 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) ec99905_10398_1_77 (ec99905_10398_1_233 e) ec99905_10398_1_626

@[reducible] noncomputable def ec99905_10398_1_778 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8241876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_67) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8241876) ec99905_10398_1_67 (ec99905_10398_1_233 e) ec99905_10398_1_618

@[reducible] noncomputable def ec99905_10398_1_781 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_729 e ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_790 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_10398_1_73) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_10398_1_73 (ec99905_10398_1_143 e) (ec99905_10398_1_646 e)

@[reducible] noncomputable def ec99905_10398_1_794 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_95 (ec99905_10398_1_734 e)

@[reducible] noncomputable def ec99905_10398_1_799 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_589 e (ec99905_10398_1_440 e)

@[reducible] noncomputable def ec99905_10398_1_806 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201876) ec99905_10398_1_10 ec99905_10398_1_392 (ec99905_10398_1_590 e)

@[reducible] noncomputable def ec99905_10398_1_807 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) ec99905_10398_1_51) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) ec99905_10398_1_51 (ec99905_10398_1_137 e) (ec99905_10398_1_663 e)

@[reducible] noncomputable def ec99905_10398_1_808 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_10398_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_10398_1_78 (ec99905_10398_1_137 e) (ec99905_10398_1_671 e)

@[reducible] noncomputable def ec99905_10398_1_809 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_799 e)

@[reducible] noncomputable def ec99905_10398_1_815 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec99905_10398_1_799 e)

@[reducible] noncomputable def ec99905_10398_1_819 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_116 (ec99905_10398_1_592 e) ec99905_10398_1_396

@[reducible] noncomputable def ec99905_10398_1_820 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) ec99905_10398_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80012) ec99905_10398_1_80 (ec99905_10398_1_502 e) (ec99905_10398_1_505 e)

@[reducible] noncomputable def ec99905_10398_1_827 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_50 (ec99905_10398_1_464 e) (ec99905_10398_1_579 e)

@[reducible] noncomputable def ec99905_10398_1_835 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)

@[reducible] noncomputable def ec99905_10398_1_839 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_50 ec99905_10398_1_396 (ec99905_10398_1_629 e)

@[reducible] noncomputable def ec99905_10398_1_851 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_50 (ec99905_10398_1_412 e) (ec99905_10398_1_639 e)

@[reducible] noncomputable def ec99905_10398_1_853 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_10398_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_10398_1_28 (ec99905_10398_1_412 e) (ec99905_10398_1_631 e)

@[reducible] noncomputable def ec99905_10398_1_866 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e)

@[reducible] noncomputable def ec99905_10398_1_868 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_362 e (ec99905_10398_1_748 e)

@[reducible] noncomputable def ec99905_10398_1_870 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_672 e ec99905_10398_1_463

@[reducible] noncomputable def ec99905_10398_1_872 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_672 e ec99905_10398_1_460

@[reducible] noncomputable def ec99905_10398_1_873 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e)

@[reducible] noncomputable def ec99905_10398_1_880 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_127 (ec99905_10398_1_819 e)

@[reducible] noncomputable def ec99905_10398_1_890 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e)

@[reducible] noncomputable def ec99905_10398_1_897 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_65 (ec99905_10398_1_434 e) ec99905_10398_1_634

@[reducible] noncomputable def ec99905_10398_1_910 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) ec99905_10398_1_125 ec99905_10398_1_156 (ec99905_10398_1_775 e)

@[reducible] noncomputable def ec99905_10398_1_911 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_75 (ec99905_10398_1_488 e) ec99905_10398_1_638

@[reducible] noncomputable def ec99905_10398_1_913 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201876) ec99905_10398_1_59 ec99905_10398_1_86 (ec99905_10398_1_806 e)

@[reducible] noncomputable def ec99905_10398_1_919 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_748 e) ec99905_10398_1_396

@[reducible] noncomputable def ec99905_10398_1_942 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_127 (ec99905_10398_1_171 e) (ec99905_10398_1_827 e)

@[reducible] noncomputable def ec99905_10398_1_943 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_68 ec99905_10398_1_396 (ec99905_10398_1_740 e)

@[reducible] noncomputable def ec99905_10398_1_952 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_116 (ec99905_10398_1_748 e) ec99905_10398_1_396

@[reducible] noncomputable def ec99905_10398_1_957 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_127 ec99905_10398_1_159 (ec99905_10398_1_851 e)

@[reducible] noncomputable def ec99905_10398_1_961 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_10398_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_10398_1_58 ec99905_10398_1_159 (ec99905_10398_1_853 e)

@[reducible] noncomputable def ec99905_10398_1_967 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_50 (ec99905_10398_1_748 e) ec99905_10398_1_473

@[reducible] noncomputable def ec99905_10398_1_968 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec99905_10398_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec99905_10398_1_79 (ec99905_10398_1_591 e) (ec99905_10398_1_650 e)

@[reducible] noncomputable def ec99905_10398_1_983 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_589 e (ec99905_10398_1_748 e)

@[reducible] noncomputable def ec99905_10398_1_984 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_117 (ec99905_10398_1_952 e)

@[reducible] noncomputable def ec99905_10398_1_985 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8241876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_100) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8241876) ec99905_10398_1_100 ec99905_10398_1_429 (ec99905_10398_1_778 e)

@[reducible] noncomputable def ec99905_10398_1_987 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_10398_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_76 (ec99905_10398_1_748 e) (ec99905_10398_1_542 e)

@[reducible] noncomputable def ec99905_10398_1_994 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_192 (ec99905_10398_1_942 e)

@[reducible] noncomputable def ec99905_10398_1_1000 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_192 (ec99905_10398_1_957 e)

@[reducible] noncomputable def ec99905_10398_1_1007 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)

@[reducible] noncomputable def ec99905_10398_1_1012 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_110) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201876) ec99905_10398_1_110 (ec99905_10398_1_233 e) (ec99905_10398_1_913 e)

@[reducible] noncomputable def ec99905_10398_1_1013 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_984 e ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_1020 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_113) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_113 (ec99905_10398_1_88 e) (ec99905_10398_1_943 e)

@[reducible] noncomputable def ec99905_10398_1_1021 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e)

@[reducible] noncomputable def ec99905_10398_1_1024 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_127 (ec99905_10398_1_659 e) (ec99905_10398_1_684 e)

@[reducible] noncomputable def ec99905_10398_1_1025 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_984 e (ec99905_10398_1_143 e)

@[reducible] noncomputable def ec99905_10398_1_1035 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec99905_10398_1_128) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec99905_10398_1_128 ec99905_10398_1_172 (ec99905_10398_1_968 e)

@[reducible] noncomputable def ec99905_10398_1_1046 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_192 (ec99905_10398_1_1024 e)

@[reducible] noncomputable def ec99905_10398_1_1051 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_868 e) (ec99905_10398_1_604 e)

@[reducible] noncomputable def ec99905_10398_1_1056 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_96 (ec99905_10398_1_488 e) (ec99905_10398_1_897 e)

@[reducible] noncomputable def ec99905_10398_1_1057 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) ec99905_10398_1_124) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) ec99905_10398_1_124 (ec99905_10398_1_655 e) ec99905_10398_1_774

@[reducible] noncomputable def ec99905_10398_1_1058 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_181) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) ec99905_10398_1_181 ec99905_10398_1_429 (ec99905_10398_1_910 e)

@[reducible] noncomputable def ec99905_10398_1_1060 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (ec99905_10398_1_748 e)) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (ec99905_10398_1_748 e) e)

@[reducible] noncomputable def ec99905_10398_1_1061 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_362 e (ec99905_10398_1_1013 e)

@[reducible] noncomputable def ec99905_10398_1_1063 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_17 (ec99905_10398_1_1060 e)

@[reducible] noncomputable def ec99905_10398_1_1066 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) ec99905_10398_1_97) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80012) ec99905_10398_1_97 (ec99905_10398_1_655 e) (ec99905_10398_1_820 e)

@[reducible] noncomputable def ec99905_10398_1_1067 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_984 e (ec99905_10398_1_481 e)

@[reducible] noncomputable def ec99905_10398_1_1068 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1063 e)

@[reducible] noncomputable def ec99905_10398_1_1070 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Prop :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10398_1_1068 e)

@[reducible] noncomputable def ec99905_10398_1_1076 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1068 e)

@[reducible] noncomputable def ec99905_10398_1_1082 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)

@[reducible] noncomputable def ec99905_10398_1_1096 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec99905_10398_1_179) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec99905_10398_1_179 (ec99905_10398_1_143 e) (ec99905_10398_1_1035 e)

@[reducible] noncomputable def ec99905_10398_1_1104 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e)

@[reducible] noncomputable def ec99905_10398_1_1108 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8241876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8241876) ec99905_10398_1_212 (ec99905_10398_1_502 e) (ec99905_10398_1_985 e)

@[reducible] noncomputable def ec99905_10398_1_1113 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_984 e (ec99905_10398_1_645 e)

@[reducible] noncomputable def ec99905_10398_1_1114 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_193) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201876) ec99905_10398_1_193 ec99905_10398_1_429 (ec99905_10398_1_1012 e)

@[reducible] noncomputable def ec99905_10398_1_1118 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_729 e (ec99905_10398_1_952 e)

@[reducible] noncomputable def ec99905_10398_1_1125 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_188) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_188 (ec99905_10398_1_481 e) (ec99905_10398_1_1020 e)

@[reducible] noncomputable def ec99905_10398_1_1126 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_880 e (ec99905_10398_1_839 e)

@[reducible] noncomputable def ec99905_10398_1_1146 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_983 e) (ec99905_10398_1_756 e)

@[reducible] noncomputable def ec99905_10398_1_1154 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_729 e (ec99905_10398_1_1013 e)

@[reducible] noncomputable def ec99905_10398_1_1155 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_101 (ec99905_10398_1_809 e) (ec99905_10398_1_911 e)

@[reducible] noncomputable def ec99905_10398_1_1157 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_192 (ec99905_10398_1_1126 e)

@[reducible] noncomputable def ec99905_10398_1_1164 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_291) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) ec99905_10398_1_291 (ec99905_10398_1_502 e) (ec99905_10398_1_1058 e)

@[reducible] noncomputable def ec99905_10398_1_1165 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8241876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_277) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8241876) ec99905_10398_1_277 (ec99905_10398_1_137 e) (ec99905_10398_1_1108 e)

@[reducible] noncomputable def ec99905_10398_1_1176 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec99905_10398_1_1060 e) (ec99905_10398_1_544 e)

@[reducible] noncomputable def ec99905_10398_1_1178 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_609 e) (ec99905_10398_1_1076 e)

@[reducible] noncomputable def ec99905_10398_1_1182 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_303 (ec99905_10398_1_1063 e) (ec99905_10398_1_544 e)

@[reducible] noncomputable def ec99905_10398_1_1183 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec99905_10398_1_270) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec99905_10398_1_270 (ec99905_10398_1_412 e) (ec99905_10398_1_1096 e)

@[reducible] noncomputable def ec99905_10398_1_1184 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_17 (ec99905_10398_1_1176 e)

@[reducible] noncomputable def ec99905_10398_1_1185 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_117 (ec99905_10398_1_591 e) (ec99905_10398_1_1068 e)

@[reducible] noncomputable def ec99905_10398_1_1187 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.log (ec99905_10398_1_1184 e)

@[reducible] noncomputable def ec99905_10398_1_1188 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1182 e)

@[reducible] noncomputable def ec99905_10398_1_1191 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1185 e)

@[reducible] noncomputable def ec99905_10398_1_1192 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1184 e)

@[reducible] noncomputable def ec99905_10398_1_1196 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1192 e)

@[reducible] noncomputable def ec99905_10398_1_1198 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_189) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_189 (ec99905_10398_1_655 e) (ec99905_10398_1_1056 e)

@[reducible] noncomputable def ec99905_10398_1_1200 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1192 e)

@[reducible] noncomputable def ec99905_10398_1_1207 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_10398_1_1200 e)

@[reducible] noncomputable def ec99905_10398_1_1221 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_251) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201876) ec99905_10398_1_251 (ec99905_10398_1_502 e) (ec99905_10398_1_1114 e)

@[reducible] noncomputable def ec99905_10398_1_1227 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_127 (ec99905_10398_1_952 e) (ec99905_10398_1_967 e)

@[reducible] noncomputable def ec99905_10398_1_1229 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_310) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) ec99905_10398_1_310 (ec99905_10398_1_137 e) (ec99905_10398_1_1164 e)

@[reducible] noncomputable def ec99905_10398_1_1235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553862148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553862148) ec99905_10398_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553862148) ec99905_10398_1_13 (ec99905_10398_1_1192 e) ec99905_10398_1_290

@[reducible] noncomputable def ec99905_10398_1_1236 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_303 (ec99905_10398_1_1187 e) ec99905_10398_1_52

@[reducible] noncomputable def ec99905_10398_1_1241 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1236 e)

@[reducible] noncomputable def ec99905_10398_1_1242 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_192 (ec99905_10398_1_1227 e)

@[reducible] noncomputable def ec99905_10398_1_1249 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec99905_10398_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec99905_10398_1_322 ec99905_10398_1_159 (ec99905_10398_1_1183 e)

@[reducible] noncomputable def ec99905_10398_1_1258 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6549405704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) ec99905_10398_1_64) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6549405704) ec99905_10398_1_64 (ec99905_10398_1_1192 e) ec99905_10398_1_470

@[reducible] noncomputable def ec99905_10398_1_1259 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)

@[reducible] noncomputable def ec99905_10398_1_1261 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_337) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201876) ec99905_10398_1_337 (ec99905_10398_1_137 e) (ec99905_10398_1_1221 e)

@[reducible] noncomputable def ec99905_10398_1_1263 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400020) ec99905_10398_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400020) ec99905_10398_1_0 (ec99905_10398_1_1241 e) ec99905_10398_1_240

@[reducible] noncomputable def ec99905_10398_1_1268 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_116 (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)

@[reducible] noncomputable def ec99905_10398_1_1272 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end


