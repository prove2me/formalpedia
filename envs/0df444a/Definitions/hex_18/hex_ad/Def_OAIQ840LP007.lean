-- Prove2me | Definitions.hex_18.hex_ad.Def_OAIQ840LP007
-- name    : OAIQ840LP007
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T14:33:40.510298+00:00
-- url     : https://prove2.me/theorems/18ad5bc5-9a50-5d58-9e9d-ecc4b6c8dec2
-- title:
--   Definitions bundle OAIQ840LP007 of the split of OpenAI, The conjectures of Leopoldt and Gross-Kuz'min
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure`, `OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials`, `OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt` and `OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog`, carved from OpenAI's openai/math development (OpenAI, *The conjectures of Leopoldt and Gross-Kuz'min*, OpenAI Math Release, December 11, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2083 declarations of OpenAI's Lean: 2083 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.Mobile.Layout.Port`, `OAI.NumberTheory.Transcendence.Mobile.Layout.dye`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_109`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_11`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_117`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_12`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_122`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_126`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_128`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_13`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_130`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_131`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_132`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_133`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_135`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_137`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_15`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_18`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_19`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_21`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_22`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_23`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_24`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_25`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_27`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_28`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_3`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_30`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_31`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_35`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_37`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_38`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_39`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_4`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_41`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_43`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_44`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_45`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_46`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1245_1_47` and 2043 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Mobile_Endpoint`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Endpoint.lean), [`Transcendence_Mobile_Good`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Good.lean), [`Transcendence_Mobile_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Scales.lean), [`Transcendence_Mobile_Steps`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Steps.lean), [`Transcendence_Mobile_Trail`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Trail.lean).
--
--   **Imports.** It imports the bundles `OAIQ840LP003` and `OAIQ840LP004` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ840LP010` and `OAIQ840LP012`; the statements `OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_1937` and `OAI.NumberTheory.Transcendence.Mobile.Layout.gas_le`; the proofs of `OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le`, `OAI.NumberTheory.Transcendence.Mobile.Layout.gas_le` and `OAI.NumberTheory.Transcendence.Mobile.Layout.one_le_quota`.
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
import Definitions.hex_71.hex_c8.Def_OAIQ840LP003
import Definitions.hex_08.hex_9f.Def_OAIQ840LP004

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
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

abbrev Port (d) := e.Y d × e.M d

/-! ## Endpoint transformations -/

/-! ## Defeat predicate -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Trail
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trails

If a machine has bounded instructions and we want to come close to a
down gate, we can perturb the instructions through several machines,
possibly changing gauges a few times, and end with a machine that
has an *exactly* down gate. `Trail` is the operational form of the
conclusion: there's a set of nearby instructions ending with a
down gate.

Other operations (mixers in the resampling procedure) are done at
the whole gate level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {m m' : e.Machine K} {a r p R t r' p' : ℝ} {G : Strategy e.setup}

/-- Precision cost for a gauge change. -/
def dye (e : Layout) (a : ℝ) :=
  2 * e.toll a 1 + 2 * e.bits

/-- Precision cost for the product. -/
def gas (e : Layout) (a : ℝ) :=
  e.recipe.length * (a + e.bits + 2)

/-! ## Whole gate operations -/

/-! ## Paths and locality helpers -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

@[reducible] noncomputable def ec99905_10398_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553862148) ec99905_10398_1_13

@[reducible] noncomputable def ec99905_10398_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400020) ec99905_10398_1_0

@[reducible] noncomputable def ec99905_10398_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553862148) ec99905_10398_1_53

@[reducible] noncomputable def ec99905_10398_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400020) ec99905_10398_1_54

@[reducible] noncomputable def ec99905_10398_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_101

@[reducible] noncomputable def ec99905_10398_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_188

@[reducible] noncomputable def ec99905_10398_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_202

@[reducible] noncomputable def ec99905_10398_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_189

@[reducible] noncomputable def ec99905_10398_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_258

@[reducible] noncomputable def ec99905_10398_1_313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_256

@[reducible] noncomputable def ec99905_10398_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_277

@[reducible] noncomputable def ec99905_10398_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_238

@[reducible] noncomputable def ec99905_10398_1_343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_308

@[reducible] noncomputable def ec99905_10398_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_310

@[reducible] noncomputable def ec99905_10398_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_334

@[reducible] noncomputable def ec99905_10398_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_337

@[reducible] noncomputable def ec99905_10398_1_356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_314

@[reducible] noncomputable def ec99905_10398_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_313

@[reducible] noncomputable def ec99905_10398_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_353

@[reducible] noncomputable def ec99905_10398_1_373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_355

@[reducible] noncomputable def ec99905_10398_1_375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_356

@[reducible] noncomputable def ec99905_10398_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_345

@[reducible] noncomputable def ec99905_10398_1_382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_363

@[reducible] noncomputable def ec99905_10398_1_383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_343

@[reducible] noncomputable def ec99905_10398_1_394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_371

@[reducible] noncomputable def ec99905_10398_1_395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_383

@[reducible] noncomputable def ec99905_10398_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_373

@[reducible] noncomputable def ec99905_10398_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_382

@[reducible] noncomputable def ec99905_10398_1_403 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_378

@[reducible] noncomputable def ec99905_10398_1_410 :
    Real :=
  Real.exp ec99905_10398_1_392

@[reducible] noncomputable def ec99905_10398_1_424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_399

@[reducible] noncomputable def ec99905_10398_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_395

@[reducible] noncomputable def ec99905_10398_1_431 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_394

@[reducible] noncomputable def ec99905_10398_1_433 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_410

@[reducible] noncomputable def ec99905_10398_1_443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_424

@[reducible] noncomputable def ec99905_10398_1_453 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_431

@[reducible] noncomputable def ec99905_10398_1_458 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_426

@[reducible] noncomputable def ec99905_10398_1_477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_458

@[reducible] noncomputable def ec99905_10398_1_486 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_443

@[reducible] noncomputable def ec99905_10398_1_504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_453

@[reducible] noncomputable def ec99905_10398_1_520 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_486

@[reducible] noncomputable def ec99905_10398_1_535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_477

@[reducible] noncomputable def ec99905_10398_1_536 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_504

@[reducible] noncomputable def ec99905_10398_1_547 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_536

@[reducible] noncomputable def ec99905_10398_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_520

@[reducible] noncomputable def ec99905_10398_1_554 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_535

@[reducible] noncomputable def ec99905_10398_1_569 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_554

@[reducible] noncomputable def ec99905_10398_1_574 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_547

@[reducible] noncomputable def ec99905_10398_1_576 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_551

@[reducible] noncomputable def ec99905_10398_1_597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_569

@[reducible] noncomputable def ec99905_10398_1_598 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_574

@[reducible] noncomputable def ec99905_10398_1_599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_576

@[reducible] noncomputable def ec99905_10398_1_611 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_598

@[reducible] noncomputable def ec99905_10398_1_619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_597

@[reducible] noncomputable def ec99905_10398_1_622 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_599

@[reducible] noncomputable def ec99905_10398_1_635 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_619

@[reducible] noncomputable def ec99905_10398_1_637 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_622

@[reducible] noncomputable def ec99905_10398_1_641 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_611

@[reducible] noncomputable def ec99905_10398_1_649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_637

@[reducible] noncomputable def ec99905_10398_1_653 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_635

@[reducible] noncomputable def ec99905_10398_1_654 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_641

@[reducible] noncomputable def ec99905_10398_1_665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_649

@[reducible] noncomputable def ec99905_10398_1_669 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_653

@[reducible] noncomputable def ec99905_10398_1_1276 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_10398_1_1268 e)

@[reducible] noncomputable def ec99905_10398_1_1283 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e)

@[reducible] noncomputable def ec99905_10398_1_1293 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1276 e)

@[reducible] noncomputable def ec99905_10398_1_1297 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_37 (ec99905_10398_1_1268 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_10398_1_1301 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8241876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_314) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8241876) ec99905_10398_1_314 (ec99905_10398_1_655 e) (ec99905_10398_1_1165 e)

@[reducible] noncomputable def ec99905_10398_1_1308 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1067 e) (ec99905_10398_1_1025 e)

@[reducible] noncomputable def ec99905_10398_1_1315 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_345) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) ec99905_10398_1_345 (ec99905_10398_1_655 e) (ec99905_10398_1_1229 e)

@[reducible] noncomputable def ec99905_10398_1_1319 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8241876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_356) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8241876) ec99905_10398_1_356 ec99905_10398_1_433 (ec99905_10398_1_1301 e)

@[reducible] noncomputable def ec99905_10398_1_1320 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_355) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201876) ec99905_10398_1_355 (ec99905_10398_1_655 e) (ec99905_10398_1_1261 e)

@[reducible] noncomputable def ec99905_10398_1_1324 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_238) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_238 (ec99905_10398_1_1068 e) (ec99905_10398_1_1125 e)

@[reducible] noncomputable def ec99905_10398_1_1331 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e)

@[reducible] noncomputable def ec99905_10398_1_1341 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_378) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) ec99905_10398_1_378 ec99905_10398_1_433 (ec99905_10398_1_1315 e)

@[reducible] noncomputable def ec99905_10398_1_1347 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_334) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_334 (ec99905_10398_1_143 e) (ec99905_10398_1_1324 e)

@[reducible] noncomputable def ec99905_10398_1_1349 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) ec99905_10398_1_373) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201876) ec99905_10398_1_373 ec99905_10398_1_433 (ec99905_10398_1_1320 e)

@[reducible] noncomputable def ec99905_10398_1_1353 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e)

@[reducible] noncomputable def ec99905_10398_1_1371 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_202) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_202 (ec99905_10398_1_1191 e) (ec99905_10398_1_1155 e)

@[reducible] noncomputable def ec99905_10398_1_1376 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e)

@[reducible] noncomputable def ec99905_10398_1_1390 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_258) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_258 (ec99905_10398_1_1191 e) (ec99905_10398_1_1198 e)

@[reducible] noncomputable def ec99905_10398_1_1392 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_50 (ec99905_10398_1_1118 e) (ec99905_10398_1_1297 e)

@[reducible] noncomputable def ec99905_10398_1_1394 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553862148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553862148) ec99905_10398_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553862148) ec99905_10398_1_53 (ec99905_10398_1_1200 e) (ec99905_10398_1_1235 e)

@[reducible] noncomputable def ec99905_10398_1_1397 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)

@[reducible] noncomputable def ec99905_10398_1_1408 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400020) ec99905_10398_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400020) ec99905_10398_1_54 (ec99905_10398_1_1200 e) (ec99905_10398_1_1263 e)

@[reducible] noncomputable def ec99905_10398_1_1409 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_256) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_256 (ec99905_10398_1_609 e) (ec99905_10398_1_1371 e)

@[reducible] noncomputable def ec99905_10398_1_1415 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e)

@[reducible] noncomputable def ec99905_10398_1_1420 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_308) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_308 (ec99905_10398_1_609 e) (ec99905_10398_1_1390 e)

@[reducible] noncomputable def ec99905_10398_1_1423 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_880 e (ec99905_10398_1_1392 e)

@[reducible] noncomputable def ec99905_10398_1_1432 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_192 (ec99905_10398_1_1423 e)

@[reducible] noncomputable def ec99905_10398_1_1446 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_313) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_313 (ec99905_10398_1_1076 e) (ec99905_10398_1_1409 e)

@[reducible] noncomputable def ec99905_10398_1_1448 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_353) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_353 (ec99905_10398_1_1293 e) (ec99905_10398_1_1347 e)

@[reducible] noncomputable def ec99905_10398_1_1451 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_363 ec99905_10398_1_46 (ec99905_10398_1_1446 e)

@[reducible] noncomputable def ec99905_10398_1_1452 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_343) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_343 (ec99905_10398_1_1076 e) (ec99905_10398_1_1420 e)

@[reducible] noncomputable def ec99905_10398_1_1455 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_383 ec99905_10398_1_46 (ec99905_10398_1_1452 e)

@[reducible] noncomputable def ec99905_10398_1_1457 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_382 ec99905_10398_1_433 (ec99905_10398_1_1451 e)

@[reducible] noncomputable def ec99905_10398_1_1460 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_399) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_399 ec99905_10398_1_47 (ec99905_10398_1_1457 e)

@[reducible] noncomputable def ec99905_10398_1_1461 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_395) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_395 ec99905_10398_1_433 (ec99905_10398_1_1455 e)

@[reducible] noncomputable def ec99905_10398_1_1464 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_424) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_424 ec99905_10398_1_45 (ec99905_10398_1_1460 e)

@[reducible] noncomputable def ec99905_10398_1_1465 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_426) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_426 ec99905_10398_1_47 (ec99905_10398_1_1461 e)

@[reducible] noncomputable def ec99905_10398_1_1469 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_458) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_458 ec99905_10398_1_45 (ec99905_10398_1_1465 e)

@[reducible] noncomputable def ec99905_10398_1_1471 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_443) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_443 ec99905_10398_1_392 (ec99905_10398_1_1464 e)

@[reducible] noncomputable def ec99905_10398_1_1474 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_477) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_477 ec99905_10398_1_392 (ec99905_10398_1_1469 e)

@[reducible] noncomputable def ec99905_10398_1_1476 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_486) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_486 (ec99905_10398_1_522 e) (ec99905_10398_1_1471 e)

@[reducible] noncomputable def ec99905_10398_1_1478 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_371) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_371 (ec99905_10398_1_1268 e) (ec99905_10398_1_1448 e)

@[reducible] noncomputable def ec99905_10398_1_1479 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_535) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_535 (ec99905_10398_1_233 e) (ec99905_10398_1_1474 e)

@[reducible] noncomputable def ec99905_10398_1_1480 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_520) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_520 (ec99905_10398_1_233 e) (ec99905_10398_1_1476 e)

@[reducible] noncomputable def ec99905_10398_1_1483 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_554) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_554 (ec99905_10398_1_227 e) (ec99905_10398_1_1479 e)

@[reducible] noncomputable def ec99905_10398_1_1486 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_551) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_551 (ec99905_10398_1_227 e) (ec99905_10398_1_1480 e)

@[reducible] noncomputable def ec99905_10398_1_1491 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_569) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_569 (ec99905_10398_1_502 e) (ec99905_10398_1_1483 e)

@[reducible] noncomputable def ec99905_10398_1_1492 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_394) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_394 (ec99905_10398_1_1067 e) (ec99905_10398_1_1478 e)

@[reducible] noncomputable def ec99905_10398_1_1494 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_576) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_576 (ec99905_10398_1_502 e) (ec99905_10398_1_1486 e)

@[reducible] noncomputable def ec99905_10398_1_1498 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_431) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_431 (ec99905_10398_1_1025 e) (ec99905_10398_1_1492 e)

@[reducible] noncomputable def ec99905_10398_1_1501 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_597) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_597 (ec99905_10398_1_1241 e) (ec99905_10398_1_1491 e)

@[reducible] noncomputable def ec99905_10398_1_1502 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_599) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_599 (ec99905_10398_1_1241 e) (ec99905_10398_1_1494 e)

@[reducible] noncomputable def ec99905_10398_1_1503 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_453) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_453 (ec99905_10398_1_983 e) (ec99905_10398_1_1498 e)

@[reducible] noncomputable def ec99905_10398_1_1505 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_504) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_504 (ec99905_10398_1_756 e) (ec99905_10398_1_1503 e)

@[reducible] noncomputable def ec99905_10398_1_1510 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_619) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_619 (ec99905_10398_1_1200 e) (ec99905_10398_1_1501 e)

@[reducible] noncomputable def ec99905_10398_1_1511 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_622) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_622 (ec99905_10398_1_1200 e) (ec99905_10398_1_1502 e)

@[reducible] noncomputable def ec99905_10398_1_1512 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_635) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_635 (ec99905_10398_1_491 e) (ec99905_10398_1_1510 e)

@[reducible] noncomputable def ec99905_10398_1_1513 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_536) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_536 (ec99905_10398_1_1118 e) (ec99905_10398_1_1505 e)

@[reducible] noncomputable def ec99905_10398_1_1515 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_637) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_637 (ec99905_10398_1_491 e) (ec99905_10398_1_1511 e)

@[reducible] noncomputable def ec99905_10398_1_1517 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_653) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_653 (ec99905_10398_1_137 e) (ec99905_10398_1_1512 e)

@[reducible] noncomputable def ec99905_10398_1_1520 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_649) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_649 (ec99905_10398_1_137 e) (ec99905_10398_1_1515 e)

@[reducible] noncomputable def ec99905_10398_1_1525 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)

@[reducible] noncomputable def ec99905_10398_1_1537 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_547) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_547 (ec99905_10398_1_868 e) (ec99905_10398_1_1513 e)

@[reducible] noncomputable def ec99905_10398_1_1538 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)

@[reducible] noncomputable def ec99905_10398_1_1554 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_574) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_574 (ec99905_10398_1_604 e) (ec99905_10398_1_1537 e)

@[reducible] noncomputable def ec99905_10398_1_1558 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_598) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_598 (ec99905_10398_1_819 e) (ec99905_10398_1_1554 e)

@[reducible] noncomputable def ec99905_10398_1_1562 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_611) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_611 (ec99905_10398_1_799 e) (ec99905_10398_1_1558 e)

@[reducible] noncomputable def ec99905_10398_1_1563 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) ec99905_10398_1_641) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) ec99905_10398_1_641 (ec99905_10398_1_643 e) (ec99905_10398_1_1562 e)

@[reducible] noncomputable def ec99905_10398_1_1567 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

@[reducible] noncomputable def ec99905_10578_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_4 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_10578_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_8 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_10578_1_9 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_10578_1_1

@[reducible] noncomputable def ec99905_10578_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_0

@[reducible] noncomputable def ec99905_10578_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_10578_1_6

@[reducible] noncomputable def ec99905_10578_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_10578_1_5

@[reducible] noncomputable def ec99905_10578_1_31 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_10578_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_10578_1_11

@[reducible] noncomputable def ec99905_10578_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec99905_10578_1_2

@[reducible] noncomputable def ec99905_10578_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_10578_1_10

@[reducible] noncomputable def ec99905_10578_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_10578_1_14

@[reducible] noncomputable def ec99905_10578_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_10578_1_16

@[reducible] noncomputable def ec99905_10578_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10578_1_13

@[reducible] noncomputable def ec99905_10578_1_43 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10578_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10578_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_10578_1_13

@[reducible] noncomputable def ec99905_10578_1_45 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_12 (ec99905_10578_1_8 e)

@[reducible] noncomputable def ec99905_10578_1_51 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_12 (ec99905_10578_1_4 e)

@[reducible] noncomputable def ec99905_10578_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_27

@[reducible] noncomputable def ec99905_10578_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_10578_1_37

@[reducible] noncomputable def ec99905_10578_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10578_1_40

@[reducible] noncomputable def ec99905_10578_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_10578_1_32

@[reducible] noncomputable def ec99905_10578_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_10578_1_26

@[reducible] noncomputable def ec99905_10578_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_10578_1_38

@[reducible] noncomputable def ec99905_10578_1_65 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10578_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10578_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_10578_1_40

@[reducible] noncomputable def ec99905_10578_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_10578_1_30

@[reducible] noncomputable def ec99905_10578_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_12 (ec99905_10578_1_31 e)

@[reducible] noncomputable def ec99905_10578_1_75 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_45 e)

@[reducible] noncomputable def ec99905_10578_1_90 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_51 e)

@[reducible] noncomputable def ec99905_10578_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_57

@[reducible] noncomputable def ec99905_10578_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10578_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10578_1_59

@[reducible] noncomputable def ec99905_10578_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_10578_1_61

@[reducible] noncomputable def ec99905_10578_1_120 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_10578_1_90 e)

@[reducible] noncomputable def ec99905_10578_1_123 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_70 e)

@[reducible] noncomputable def ec99905_10578_1_124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640))

@[reducible] noncomputable def ec99905_10578_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216))

@[reducible] noncomputable def ec99905_10578_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_101

@[reducible] noncomputable def ec99905_10578_1_137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

@[reducible] noncomputable def ec99905_10578_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 181337028267787005633177600))

@[reducible] noncomputable def ec99905_10578_1_142 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99905_10578_1_9 ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_10578_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_10578_1_149 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_123 e)

@[reducible] noncomputable def ec99905_10578_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec99905_10578_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_10578_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_135

@[reducible] noncomputable def ec99905_10578_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99905_10578_1_9 ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_10578_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec99905_10578_1_171 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_67 (ec99905_10578_1_45 e)

@[reducible] noncomputable def ec99905_10578_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_162

@[reducible] noncomputable def ec99905_10578_1_187 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_56 ec99905_10578_1_36 (ec99905_10578_1_31 e)

@[reducible] noncomputable def ec99905_10578_1_190 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_56 ec99905_10578_1_41 (ec99905_10578_1_31 e)

@[reducible] noncomputable def ec99905_10578_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_179

@[reducible] noncomputable def ec99905_10578_1_194 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10578_1_51 e)

@[reducible] noncomputable def ec99905_10578_1_198 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_171 e ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_192

@[reducible] noncomputable def ec99905_10578_1_201 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_12 (ec99905_10578_1_190 e)

@[reducible] noncomputable def ec99905_10578_1_202 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_12 (ec99905_10578_1_187 e)

@[reducible] noncomputable def ec99905_10578_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_200

@[reducible] noncomputable def ec99905_10578_1_210 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_202 e)

@[reducible] noncomputable def ec99905_10578_1_212 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_67 ec99905_10578_1_89 (ec99905_10578_1_70 e)

@[reducible] noncomputable def ec99905_10578_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_208

@[reducible] noncomputable def ec99905_10578_1_214 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_194 e (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))

@[reducible] noncomputable def ec99905_10578_1_217 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_67 ec99905_10578_1_84 (ec99905_10578_1_70 e)

@[reducible] noncomputable def ec99905_10578_1_224 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_194 e ec99905_10578_1_33

@[reducible] noncomputable def ec99905_10578_1_229 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_10578_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) ec99905_10578_1_10 (ec99905_10578_1_90 e) ec99905_10578_1_128

@[reducible] noncomputable def ec99905_10578_1_230 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_10578_1_224 e)

@[reducible] noncomputable def ec99905_10578_1_231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_10578_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec99905_10578_1_6 ec99905_10578_1_50 ec99905_10578_1_154

@[reducible] noncomputable def ec99905_10578_1_232 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_10578_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_10578_1_11 ec99905_10578_1_82 ec99905_10578_1_124

@[reducible] noncomputable def ec99905_10578_1_233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_10578_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec99905_10578_1_1 ec99905_10578_1_50 ec99905_10578_1_169

@[reducible] noncomputable def ec99905_10578_1_235 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10578_1_13) :=
  ec99905_10578_1_43 ec99905_10578_1_71 ec99905_10578_1_142

@[reducible] noncomputable def ec99905_10578_1_237 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_224 e)

@[reducible] noncomputable def ec99905_10578_1_238 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_217 e)

@[reducible] noncomputable def ec99905_10578_1_239 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_212 e)

@[reducible] noncomputable def ec99905_10578_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_213

@[reducible] noncomputable def ec99905_10578_1_241 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_230 e)

@[reducible] noncomputable def ec99905_10578_1_246 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_67 (ec99905_10578_1_201 e)

@[reducible] noncomputable def ec99905_10578_1_248 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_56 (ec99905_10578_1_190 e) (ec99905_10578_1_8 e)

@[reducible] noncomputable def ec99905_10578_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_240

@[reducible] noncomputable def ec99905_10578_1_252 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) (nat_lit 1) (ec99905_10578_1_217 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804))

@[reducible] noncomputable def ec99905_10578_1_253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_251

@[reducible] noncomputable def ec99905_10578_1_254 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_202 e) ec99905_10578_1_92

@[reducible] noncomputable def ec99905_10578_1_255 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_10578_1_187 e) ec99905_10578_1_42

@[reducible] noncomputable def ec99905_10578_1_256 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_12 (ec99905_10578_1_248 e)

@[reducible] noncomputable def ec99905_10578_1_262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_253

@[reducible] noncomputable def ec99905_10578_1_263 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_10578_1_28 ec99905_10578_1_231

@[reducible] noncomputable def ec99905_10578_1_266 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_256 e)

@[reducible] noncomputable def ec99905_10578_1_268 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_12 (ec99905_10578_1_255 e)

@[reducible] noncomputable def ec99905_10578_1_270 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_246 e (ec99905_10578_1_45 e)

@[reducible] noncomputable def ec99905_10578_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_262

@[reducible] noncomputable def ec99905_10578_1_272 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_246 e ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_274 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_268 e)

@[reducible] noncomputable def ec99905_10578_1_277 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_270 e)

@[reducible] noncomputable def ec99905_10578_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_271

@[reducible] noncomputable def ec99905_10578_1_282 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_171 e (ec99905_10578_1_217 e)

@[reducible] noncomputable def ec99905_10578_1_283 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_67 (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)

@[reducible] noncomputable def ec99905_10578_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_10578_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_10578_1_16 ec99905_10578_1_207 ec99905_10578_1_144

@[reducible] noncomputable def ec99905_10578_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_278

@[reducible] noncomputable def ec99905_10578_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_0 ec99905_10578_1_207 ec99905_10578_1_139

@[reducible] noncomputable def ec99905_10578_1_287 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_282 e)

@[reducible] noncomputable def ec99905_10578_1_288 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_10578_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_10578_1_14 (ec99905_10578_1_212 e) ec99905_10578_1_137

@[reducible] noncomputable def ec99905_10578_1_289 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10578_1_40) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_65 (ec99905_10578_1_70 e) ec99905_10578_1_235

@[reducible] noncomputable def ec99905_10578_1_290 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_283 e)

@[reducible] noncomputable def ec99905_10578_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_285

@[reducible] noncomputable def ec99905_10578_1_292 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec99905_10578_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec99905_10578_1_2 (ec99905_10578_1_70 e) (ec99905_10578_1_252 e)

@[reducible] noncomputable def ec99905_10578_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_291

@[reducible] noncomputable def ec99905_10578_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_293

@[reducible] noncomputable def ec99905_10578_1_299 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_10578_1_39 ec99905_10578_1_284

@[reducible] noncomputable def ec99905_10578_1_302 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_294

@[reducible] noncomputable def ec99905_10578_1_303 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_171 e (ec99905_10578_1_272 e)

@[reducible] noncomputable def ec99905_10578_1_305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_302

@[reducible] noncomputable def ec99905_10578_1_309 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_103 (ec99905_10578_1_289 e)

@[reducible] noncomputable def ec99905_10578_1_314 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_10578_1_35 (ec99905_10578_1_292 e)

@[reducible] noncomputable def ec99905_10578_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_305

@[reducible] noncomputable def ec99905_10578_1_318 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10578_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_43 (ec99905_10578_1_268 e) ec99905_10578_1_166

@[reducible] noncomputable def ec99905_10578_1_320 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_10578_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_10578_1_5 (ec99905_10578_1_268 e) ec99905_10578_1_157

@[reducible] noncomputable def ec99905_10578_1_322 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_10578_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec99905_10578_1_26 (ec99905_10578_1_202 e) ec99905_10578_1_233

@[reducible] noncomputable def ec99905_10578_1_325 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_10578_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_10578_1_32 ec99905_10578_1_207 ec99905_10578_1_232

@[reducible] noncomputable def ec99905_10578_1_333 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_10578_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_10578_1_38 (ec99905_10578_1_70 e) (ec99905_10578_1_288 e)

@[reducible] noncomputable def ec99905_10578_1_341 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_10578_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) ec99905_10578_1_37 (ec99905_10578_1_237 e) (ec99905_10578_1_229 e)

@[reducible] noncomputable def ec99905_10578_1_351 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e)

@[reducible] noncomputable def ec99905_10578_1_361 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e)

@[reducible] noncomputable def ec99905_10578_1_370 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e)

@[reducible] noncomputable def ec99905_10578_1_373 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_12 (ec99905_10578_1_56 (ec99905_10578_1_255 e) (ec99905_10578_1_248 e))

@[reducible] noncomputable def ec99905_10578_1_377 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_373 e)

@[reducible] noncomputable def ec99905_10578_1_381 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_67 (ec99905_10578_1_268 e) (ec99905_10578_1_256 e)

@[reducible] noncomputable def ec99905_10578_1_384 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_381 e)

@[reducible] noncomputable def ec99905_10578_1_391 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_10578_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_10578_1_30 (ec99905_10578_1_202 e) (ec99905_10578_1_320 e)

@[reducible] noncomputable def ec99905_10578_1_392 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10578_1_40) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_65 (ec99905_10578_1_202 e) (ec99905_10578_1_318 e)

@[reducible] noncomputable def ec99905_10578_1_397 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_27 (ec99905_10578_1_277 e) ec99905_10578_1_286

@[reducible] noncomputable def ec99905_10578_1_408 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e)

@[reducible] noncomputable def ec99905_10578_1_413 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_103 (ec99905_10578_1_392 e)

@[reducible] noncomputable def ec99905_10578_1_416 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_10578_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_10578_1_61 (ec99905_10578_1_237 e) ec99905_10578_1_325

@[reducible] noncomputable def ec99905_10578_1_427 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_57) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_57 ec99905_10578_1_22 (ec99905_10578_1_397 e)

@[reducible] noncomputable def ec99905_10578_1_434 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e)

@[reducible] noncomputable def ec99905_10578_1_446 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_101 ec99905_10578_1_24 (ec99905_10578_1_427 e)

@[reducible] noncomputable def ec99905_10578_1_479 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_135) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_135 (ec99905_10578_1_287 e) (ec99905_10578_1_446 e)

@[reducible] noncomputable def ec99905_10578_1_496 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_162) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_162 (ec99905_10578_1_238 e) (ec99905_10578_1_479 e)

@[reducible] noncomputable def ec99905_10578_1_516 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_179) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_179 (ec99905_10578_1_290 e) (ec99905_10578_1_496 e)

@[reducible] noncomputable def ec99905_10578_1_522 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_192) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_192 (ec99905_10578_1_123 e) (ec99905_10578_1_516 e)

@[reducible] noncomputable def ec99905_10578_1_526 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_200) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_200 (ec99905_10578_1_241 e) (ec99905_10578_1_522 e)

@[reducible] noncomputable def ec99905_10578_1_528 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_208) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_208 (ec99905_10578_1_75 e) (ec99905_10578_1_526 e)

@[reducible] noncomputable def ec99905_10578_1_533 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_213) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_213 ec99905_10578_1_20 (ec99905_10578_1_528 e)

@[reducible] noncomputable def ec99905_10578_1_536 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_240) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_240 ec99905_10578_1_19 (ec99905_10578_1_533 e)

@[reducible] noncomputable def ec99905_10578_1_538 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_251) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_251 ec99905_10578_1_21 (ec99905_10578_1_536 e)

@[reducible] noncomputable def ec99905_10578_1_541 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_253) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_253 (ec99905_10578_1_90 e) (ec99905_10578_1_538 e)

@[reducible] noncomputable def ec99905_10578_1_544 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_262) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_262 ec99905_10578_1_23 (ec99905_10578_1_541 e)

@[reducible] noncomputable def ec99905_10578_1_547 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_271) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_271 (ec99905_10578_1_224 e) (ec99905_10578_1_544 e)

@[reducible] noncomputable def ec99905_10578_1_551 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_278) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_278 (ec99905_10578_1_384 e) (ec99905_10578_1_547 e)

@[reducible] noncomputable def ec99905_10578_1_552 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_285 (ec99905_10578_1_377 e) (ec99905_10578_1_551 e)

@[reducible] noncomputable def ec99905_10578_1_553 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_291) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_291 (ec99905_10578_1_274 e) (ec99905_10578_1_552 e)

@[reducible] noncomputable def ec99905_10578_1_555 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_293) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_293 (ec99905_10578_1_266 e) (ec99905_10578_1_553 e)

@[reducible] noncomputable def ec99905_10578_1_557 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_294) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_294 (ec99905_10578_1_210 e) (ec99905_10578_1_555 e)

@[reducible] noncomputable def ec99905_10578_1_559 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_302) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_302 (ec99905_10578_1_237 e) (ec99905_10578_1_557 e)

@[reducible] noncomputable def ec99905_10578_1_560 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_305) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_305 (ec99905_10578_1_239 e) (ec99905_10578_1_559 e)

@[reducible] noncomputable def ec99905_10578_1_561 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)

@[reducible] noncomputable def ec99905_11045_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) (nat_lit 1)

@[reducible] noncomputable def ec99905_11045_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)

@[reducible] noncomputable def ec99905_11045_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) ec99905_11045_1_5

@[reducible] noncomputable def ec99905_11045_1_11 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_11045_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_6

@[reducible] noncomputable def ec99905_11045_1_13 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_1 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_11045_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_12

@[reducible] noncomputable def ec99905_11045_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) ec99905_11045_1_8

@[reducible] noncomputable def ec99905_11045_1_19 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_1 (ec99905_11045_1_11 e)

@[reducible] noncomputable def ec99905_11045_1_20 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_11045_1_13 e)

@[reducible] noncomputable def ec99905_11045_1_22 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_11045_1_19 e)

@[reducible] noncomputable def ec99905_11045_1_23 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_0 (ec99905_11045_1_13 e)

@[reducible] noncomputable def ec99905_11045_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_15

@[reducible] noncomputable def ec99905_11045_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) ec99905_11045_1_17

@[reducible] noncomputable def ec99905_11045_1_27 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_11045_1_23 e)

@[reducible] noncomputable def ec99905_11045_1_28 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) (nat_lit 1) ec99905_11045_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40))

@[reducible] noncomputable def ec99905_11045_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) ec99905_11045_1_26

@[reducible] noncomputable def ec99905_11045_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_24

@[reducible] noncomputable def ec99905_11045_1_31 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_11045_1_23 e)

@[reducible] noncomputable def ec99905_11045_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) ec99905_11045_1_29

@[reducible] noncomputable def ec99905_11045_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_30

@[reducible] noncomputable def ec99905_11045_1_34 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_25 (ec99905_11045_1_11 e)

@[reducible] noncomputable def ec99905_11045_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) ec99905_11045_1_32

@[reducible] noncomputable def ec99905_11045_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_33

@[reducible] noncomputable def ec99905_11045_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_37

@[reducible] noncomputable def ec99905_11045_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_41

@[reducible] noncomputable def ec99905_11045_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_45

@[reducible] noncomputable def ec99905_11045_1_59 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_16 ec99905_11045_1_14 (ec99905_11045_1_23 e)

@[reducible] noncomputable def ec99905_11045_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_11045_1_13 e) ec99905_11045_1_9

@[reducible] noncomputable def ec99905_11045_1_69 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec99905_11045_1_6 (ec99905_11045_1_23 e) ec99905_11045_1_28

@[reducible] noncomputable def ec99905_11045_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_11045_1_63 e)

@[reducible] noncomputable def ec99905_11045_1_72 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_0 (ec99905_11045_1_63 e)

@[reducible] noncomputable def ec99905_11045_1_74 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_11045_1_72 e)

@[reducible] noncomputable def ec99905_11045_1_78 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_11045_1_72 e)

@[reducible] noncomputable def ec99905_11045_1_83 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 840) (nat_lit 1) (ec99905_11045_1_70 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 840))

@[reducible] noncomputable def ec99905_11045_1_97 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) ec99905_11045_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 840) ec99905_11045_1_5 ec99905_11045_1_14 (ec99905_11045_1_83 e)

@[reducible] noncomputable def ec99905_11045_1_98 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_16 (ec99905_11045_1_19 e) (ec99905_11045_1_72 e)

@[reducible] noncomputable def ec99905_11045_1_99 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @ec99905_11045_1_7 (@instHSub Real (@SubNegMonoid.toSub Real (@AddGroup.toSubNegMonoid Real (@AddGroupWithOne.toAddGroup Real ec99905_11045_1_4)))) (ec99905_11045_1_34 e) ec99905_11045_1_36

@[reducible] noncomputable def ec99905_11045_1_103 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_12) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec99905_11045_1_12 ec99905_11045_1_36 (ec99905_11045_1_69 e)

@[reducible] noncomputable def ec99905_11045_1_111 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) ec99905_11045_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 840) ec99905_11045_1_8 (ec99905_11045_1_20 e) (ec99905_11045_1_97 e)

@[reducible] noncomputable def ec99905_11045_1_114 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec99905_11045_1_15 ec99905_11045_1_18 (ec99905_11045_1_103 e)

@[reducible] noncomputable def ec99905_11045_1_117 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_11045_1_59 e) (ec99905_11045_1_99 e)

@[reducible] noncomputable def ec99905_11045_1_119 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) ec99905_11045_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 840) ec99905_11045_1_17 (ec99905_11045_1_31 e) (ec99905_11045_1_111 e)

@[reducible] noncomputable def ec99905_11045_1_128 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) ec99905_11045_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 840) ec99905_11045_1_26 ec99905_11045_1_58 (ec99905_11045_1_119 e)

@[reducible] noncomputable def ec99905_11045_1_130 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec99905_11045_1_24 (ec99905_11045_1_98 e) (ec99905_11045_1_114 e)

@[reducible] noncomputable def ec99905_11045_1_131 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) ec99905_11045_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 840) ec99905_11045_1_29 ec99905_11045_1_44 (ec99905_11045_1_128 e)

@[reducible] noncomputable def ec99905_11045_1_133 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) ec99905_11045_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 840) ec99905_11045_1_32 (ec99905_11045_1_78 e) (ec99905_11045_1_131 e)

@[reducible] noncomputable def ec99905_11045_1_141 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e)

@[reducible] noncomputable def ec99905_11045_1_147 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec99905_11045_1_30 (ec99905_11045_1_117 e) (ec99905_11045_1_130 e)

@[reducible] noncomputable def ec99905_11045_1_150 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_33) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec99905_11045_1_33 (ec99905_11045_1_19 e) (ec99905_11045_1_147 e)

@[reducible] noncomputable def ec99905_11045_1_151 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec99905_11045_1_37 (ec99905_11045_1_72 e) (ec99905_11045_1_150 e)

@[reducible] noncomputable def ec99905_11045_1_152 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec99905_11045_1_41 (ec99905_11045_1_59 e) (ec99905_11045_1_151 e)

@[reducible] noncomputable def ec99905_11045_1_153 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec99905_11045_1_45) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec99905_11045_1_45 (ec99905_11045_1_99 e) (ec99905_11045_1_152 e)

@[reducible] noncomputable def ec99905_11045_1_155 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Good
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The good execution

At a good specialization the gate implements (possibly after changes
of basis, rank and small errors, and using a subset of the samples) a
well-conditioned demonstration, so is not down.

In the amplified variant the sample grid need not be well-conditioned
enough relative to the *ideal execution* precision. Instead we go
through the *localized* machine at much higher precision to clean the
labels and change the grid. Only then do we use the ideal execution,
at the new samples.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} [Big e] {w : e.WorldData} {G : Strategy e.setup}

section Demo

@[reducible] noncomputable def ec12990_1245_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) (nat_lit 1)

@[reducible] noncomputable def ec12990_1245_1_4 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_1245_1_9 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_4 e)

@[reducible] noncomputable def ec12990_1245_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_3

@[reducible] noncomputable def ec12990_1245_1_12 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_5 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_1245_1_13 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_5 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_1245_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_11

@[reducible] noncomputable def ec12990_1245_1_18 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_13 e)

@[reducible] noncomputable def ec12990_1245_1_19 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_12 e)

@[reducible] noncomputable def ec12990_1245_1_21 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Inv.inv Real Real.instInv (ec12990_1245_1_13 e)

@[reducible] noncomputable def ec12990_1245_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_15

@[reducible] noncomputable def ec12990_1245_1_23 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_21 e)

@[reducible] noncomputable def ec12990_1245_1_24 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) (nat_lit 1) ec12990_1245_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 243009847428))

@[reducible] noncomputable def ec12990_1245_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_22

@[reducible] noncomputable def ec12990_1245_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_25

@[reducible] noncomputable def ec12990_1245_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_27

@[reducible] noncomputable def ec12990_1245_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_28

@[reducible] noncomputable def ec12990_1245_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_30

@[reducible] noncomputable def ec12990_1245_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_31

@[reducible] noncomputable def ec12990_1245_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_35

@[reducible] noncomputable def ec12990_1245_1_38 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_26 (ec12990_1245_1_13 e) ec12990_1245_1_10

@[reducible] noncomputable def ec12990_1245_1_39 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_26 (ec12990_1245_1_12 e) ec12990_1245_1_8

@[reducible] noncomputable def ec12990_1245_1_41 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_1245_1_39 e)

@[reducible] noncomputable def ec12990_1245_1_43 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_38 e)

@[reducible] noncomputable def ec12990_1245_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_37

@[reducible] noncomputable def ec12990_1245_1_45 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_39 e)

@[reducible] noncomputable def ec12990_1245_1_46 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_41 e)

@[reducible] noncomputable def ec12990_1245_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_44

@[reducible] noncomputable def ec12990_1245_1_59 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_16 (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)

@[reducible] noncomputable def ec12990_1245_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_59 e)

@[reducible] noncomputable def ec12990_1245_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_3 ec12990_1245_1_36 ec12990_1245_1_24

@[reducible] noncomputable def ec12990_1245_1_80 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec12990_1245_1_59 e) (ec12990_1245_1_13 e)

@[reducible] noncomputable def ec12990_1245_1_82 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_16 (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)

@[reducible] noncomputable def ec12990_1245_1_85 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_82 e)

@[reducible] noncomputable def ec12990_1245_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_11 ec12990_1245_1_32 ec12990_1245_1_67

@[reducible] noncomputable def ec12990_1245_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_15 (ec12990_1245_1_46 e) ec12990_1245_1_92

@[reducible] noncomputable def ec12990_1245_1_117 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_22 (ec12990_1245_1_39 e) (ec12990_1245_1_109 e)

@[reducible] noncomputable def ec12990_1245_1_122 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_25 (ec12990_1245_1_85 e) (ec12990_1245_1_117 e)

@[reducible] noncomputable def ec12990_1245_1_126 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_27 (ec12990_1245_1_63 e) (ec12990_1245_1_122 e)

@[reducible] noncomputable def ec12990_1245_1_128 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_28 (ec12990_1245_1_23 e) (ec12990_1245_1_126 e)

@[reducible] noncomputable def ec12990_1245_1_130 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_30 (ec12990_1245_1_45 e) (ec12990_1245_1_128 e)

@[reducible] noncomputable def ec12990_1245_1_131 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_31 (ec12990_1245_1_19 e) (ec12990_1245_1_130 e)

@[reducible] noncomputable def ec12990_1245_1_132 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_35) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_35 (ec12990_1245_1_43 e) (ec12990_1245_1_131 e)

@[reducible] noncomputable def ec12990_1245_1_133 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_37 (ec12990_1245_1_9 e) (ec12990_1245_1_132 e)

@[reducible] noncomputable def ec12990_1245_1_135 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_44 (ec12990_1245_1_18 e) (ec12990_1245_1_133 e)

@[reducible] noncomputable def ec12990_1245_1_137 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)

@[reducible] noncomputable def ec12990_1337_1_0 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_1337_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_6 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_1337_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_9 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_1337_1_21 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_9 e)

@[reducible] noncomputable def ec12990_1337_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec12990_1337_1_3

@[reducible] noncomputable def ec12990_1337_1_24 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec12990_1337_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_7

@[reducible] noncomputable def ec12990_1337_1_27 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_1 (ec12990_1337_1_0 e)

@[reducible] noncomputable def ec12990_1337_1_30 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_1 (ec12990_1337_1_6 e)

@[reducible] noncomputable def ec12990_1337_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_25

@[reducible] noncomputable def ec12990_1337_1_41 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_27 e)

@[reducible] noncomputable def ec12990_1337_1_42 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_1 (ec12990_1337_1_24 e)

@[reducible] noncomputable def ec12990_1337_1_46 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_30 e)

@[reducible] noncomputable def ec12990_1337_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_36

@[reducible] noncomputable def ec12990_1337_1_48 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_41 e)

@[reducible] noncomputable def ec12990_1337_1_52 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_42 e)

@[reducible] noncomputable def ec12990_1337_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_47

@[reducible] noncomputable def ec12990_1337_1_54 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) (nat_lit 1) ec12990_1337_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2764912037716400))

@[reducible] noncomputable def ec12990_1337_1_57 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) (nat_lit 1) (ec12990_1337_1_42 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804))

@[reducible] noncomputable def ec12990_1337_1_58 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_35 (ec12990_1337_1_27 e)

@[reducible] noncomputable def ec12990_1337_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_53

@[reducible] noncomputable def ec12990_1337_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_59

@[reducible] noncomputable def ec12990_1337_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_37 ec12990_1337_1_19 (ec12990_1337_1_24 e)

@[reducible] noncomputable def ec12990_1337_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_60

@[reducible] noncomputable def ec12990_1337_1_65 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_58 e ec12990_1337_1_32

@[reducible] noncomputable def ec12990_1337_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_64

@[reducible] noncomputable def ec12990_1337_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_1 (ec12990_1337_1_63 e)

@[reducible] noncomputable def ec12990_1337_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_68

@[reducible] noncomputable def ec12990_1337_1_76 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_55 (ec12990_1337_1_27 e) ec12990_1337_1_20

@[reducible] noncomputable def ec12990_1337_1_77 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_35 ec12990_1337_1_40 (ec12990_1337_1_42 e)

@[reducible] noncomputable def ec12990_1337_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_72

@[reducible] noncomputable def ec12990_1337_1_79 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_55 (ec12990_1337_1_30 e) ec12990_1337_1_22

@[reducible] noncomputable def ec12990_1337_1_80 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_1337_1_79 e)

@[reducible] noncomputable def ec12990_1337_1_81 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_7 ec12990_1337_1_44 ec12990_1337_1_54

@[reducible] noncomputable def ec12990_1337_1_84 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_77 e)

@[reducible] noncomputable def ec12990_1337_1_85 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_79 e)

@[reducible] noncomputable def ec12990_1337_1_86 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_76 e)

@[reducible] noncomputable def ec12990_1337_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_78

@[reducible] noncomputable def ec12990_1337_1_89 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_80 e)

@[reducible] noncomputable def ec12990_1337_1_90 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_35 (ec12990_1337_1_70 e)

@[reducible] noncomputable def ec12990_1337_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_87

@[reducible] noncomputable def ec12990_1337_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_91

@[reducible] noncomputable def ec12990_1337_1_95 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_1 (ec12990_1337_1_37 (ec12990_1337_1_63 e) (ec12990_1337_1_0 e))

@[reducible] noncomputable def ec12990_1337_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_93

@[reducible] noncomputable def ec12990_1337_1_98 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_95 e)

@[reducible] noncomputable def ec12990_1337_1_99 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_35 (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)

@[reducible] noncomputable def ec12990_1337_1_100 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_90 e ec12990_1337_1_32

@[reducible] noncomputable def ec12990_1337_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_97

@[reducible] noncomputable def ec12990_1337_1_102 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_90 e (ec12990_1337_1_27 e)

@[reducible] noncomputable def ec12990_1337_1_103 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_99 e)

@[reducible] noncomputable def ec12990_1337_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_101

@[reducible] noncomputable def ec12990_1337_1_105 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_102 e)

@[reducible] noncomputable def ec12990_1337_1_106 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_58 e (ec12990_1337_1_77 e)

@[reducible] noncomputable def ec12990_1337_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_104

@[reducible] noncomputable def ec12990_1337_1_108 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_106 e)

@[reducible] noncomputable def ec12990_1337_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_107

@[reducible] noncomputable def ec12990_1337_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_109

@[reducible] noncomputable def ec12990_1337_1_111 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec12990_1337_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec12990_1337_1_3 (ec12990_1337_1_77 e) (ec12990_1337_1_57 e)

@[reducible] noncomputable def ec12990_1337_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_110

@[reducible] noncomputable def ec12990_1337_1_113 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_58 e (ec12990_1337_1_95 e)

@[reducible] noncomputable def ec12990_1337_1_114 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_113 e)

@[reducible] noncomputable def ec12990_1337_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_112

@[reducible] noncomputable def ec12990_1337_1_116 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_58 e (ec12990_1337_1_100 e)

@[reducible] noncomputable def ec12990_1337_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_115

@[reducible] noncomputable def ec12990_1337_1_118 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e)

@[reducible] noncomputable def ec12990_1337_1_132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_25 ec12990_1337_1_73 ec12990_1337_1_81

@[reducible] noncomputable def ec12990_1337_1_189 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_36 (ec12990_1337_1_108 e) ec12990_1337_1_132

@[reducible] noncomputable def ec12990_1337_1_204 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_47 (ec12990_1337_1_84 e) (ec12990_1337_1_189 e)

@[reducible] noncomputable def ec12990_1337_1_222 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_53 (ec12990_1337_1_52 e) (ec12990_1337_1_204 e)

@[reducible] noncomputable def ec12990_1337_1_235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_59 ec12990_1337_1_75 (ec12990_1337_1_222 e)

@[reducible] noncomputable def ec12990_1337_1_240 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_60 ec12990_1337_1_15 (ec12990_1337_1_235 e)

@[reducible] noncomputable def ec12990_1337_1_245 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_64) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_64 ec12990_1337_1_67 (ec12990_1337_1_240 e)

@[reducible] noncomputable def ec12990_1337_1_250 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_68 ec12990_1337_1_13 (ec12990_1337_1_245 e)

@[reducible] noncomputable def ec12990_1337_1_253 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_72 (ec12990_1337_1_89 e) (ec12990_1337_1_250 e)

@[reducible] noncomputable def ec12990_1337_1_254 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_78 ec12990_1337_1_12 (ec12990_1337_1_253 e)

@[reducible] noncomputable def ec12990_1337_1_259 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_87 (ec12990_1337_1_79 e) (ec12990_1337_1_254 e)

@[reducible] noncomputable def ec12990_1337_1_262 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_91) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_91 ec12990_1337_1_11 (ec12990_1337_1_259 e)

@[reducible] noncomputable def ec12990_1337_1_265 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_93 (ec12990_1337_1_103 e) (ec12990_1337_1_262 e)

@[reducible] noncomputable def ec12990_1337_1_267 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_97) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_97 (ec12990_1337_1_86 e) (ec12990_1337_1_265 e)

@[reducible] noncomputable def ec12990_1337_1_268 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_101 (ec12990_1337_1_21 e) (ec12990_1337_1_267 e)

@[reducible] noncomputable def ec12990_1337_1_272 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_104) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_104 (ec12990_1337_1_114 e) (ec12990_1337_1_268 e)

@[reducible] noncomputable def ec12990_1337_1_273 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_107) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_107 (ec12990_1337_1_41 e) (ec12990_1337_1_272 e)

@[reducible] noncomputable def ec12990_1337_1_274 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_109) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_109 (ec12990_1337_1_98 e) (ec12990_1337_1_273 e)

@[reducible] noncomputable def ec12990_1337_1_276 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_110) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_110 (ec12990_1337_1_85 e) (ec12990_1337_1_274 e)

@[reducible] noncomputable def ec12990_1337_1_277 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_112) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_112 (ec12990_1337_1_46 e) (ec12990_1337_1_276 e)

@[reducible] noncomputable def ec12990_1337_1_278 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_115) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_115 (ec12990_1337_1_105 e) (ec12990_1337_1_277 e)

@[reducible] noncomputable def ec12990_1337_1_281 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)

@[reducible] noncomputable def ec12990_1786_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_5 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Compiler.Setup.degree (OAI.NumberTheory.Transcendence.Mobile.Layout.setup e)

@[reducible] noncomputable def ec12990_1786_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_14 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_1786_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_25 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_1786_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_27 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_28 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_1786_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec12990_1786_1_26

@[reducible] noncomputable def ec12990_1786_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_3

@[reducible] noncomputable def ec12990_1786_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_1786_1_20

@[reducible] noncomputable def ec12990_1786_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_24

@[reducible] noncomputable def ec12990_1786_1_47 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_28 e)

@[reducible] noncomputable def ec12990_1786_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_1786_1_30

@[reducible] noncomputable def ec12990_1786_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_1786_1_9

@[reducible] noncomputable def ec12990_1786_1_51 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec12990_1786_1_52 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec12990_1786_1_28 e)

@[reducible] noncomputable def ec12990_1786_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec12990_1786_1_13

@[reducible] noncomputable def ec12990_1786_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec12990_1786_1_18

@[reducible] noncomputable def ec12990_1786_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_1786_1_29

@[reducible] noncomputable def ec12990_1786_1_59 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec12990_1786_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec12990_1786_1_13

@[reducible] noncomputable def ec12990_1786_1_60 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_28 e)

@[reducible] noncomputable def ec12990_1786_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_11

@[reducible] noncomputable def ec12990_1786_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_4

@[reducible] noncomputable def ec12990_1786_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec12990_1786_1_0

@[reducible] noncomputable def ec12990_1786_1_66 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_47 e)

@[reducible] noncomputable def ec12990_1786_1_71 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_12 (ec12990_1786_1_5 e)

@[reducible] noncomputable def ec12990_1786_1_72 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_12 (ec12990_1786_1_25 e)

@[reducible] noncomputable def ec12990_1786_1_76 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_12 (ec12990_1786_1_14 e)

@[reducible] noncomputable def ec12990_1786_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_62

@[reducible] noncomputable def ec12990_1786_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec12990_1786_1_63

@[reducible] noncomputable def ec12990_1786_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_46

@[reducible] noncomputable def ec12990_1786_1_83 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec12990_1786_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec12990_1786_1_53

@[reducible] noncomputable def ec12990_1786_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_1786_1_45

@[reducible] noncomputable def ec12990_1786_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_1786_1_48

@[reducible] noncomputable def ec12990_1786_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec12990_1786_1_53

@[reducible] noncomputable def ec12990_1786_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_44

@[reducible] noncomputable def ec12990_1786_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec12990_1786_1_41

@[reducible] noncomputable def ec12990_1786_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_61

@[reducible] noncomputable def ec12990_1786_1_108 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_12 (ec12990_1786_1_51 e)

@[reducible] noncomputable def ec12990_1786_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_76 e)

@[reducible] noncomputable def ec12990_1786_1_117 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_71 e)

@[reducible] noncomputable def ec12990_1786_1_122 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_72 e)

@[reducible] noncomputable def ec12990_1786_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec12990_1786_1_80

@[reducible] noncomputable def ec12990_1786_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_79

@[reducible] noncomputable def ec12990_1786_1_136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89

@[reducible] noncomputable def ec12990_1786_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_82

@[reducible] noncomputable def ec12990_1786_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_93

@[reducible] noncomputable def ec12990_1786_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_1786_1_87

@[reducible] noncomputable def ec12990_1786_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_98

@[reducible] noncomputable def ec12990_1786_1_152 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_1786_1_112 e)

@[reducible] noncomputable def ec12990_1786_1_155 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_108 e)

@[reducible] noncomputable def ec12990_1786_1_157 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1786_1_122 e)

@[reducible] noncomputable def ec12990_1786_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_148

@[reducible] noncomputable def ec12990_1786_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_138

@[reducible] noncomputable def ec12990_1786_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348856993627680))

@[reducible] noncomputable def ec12990_1786_1_170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec12990_1786_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec12990_1786_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_132

@[reducible] noncomputable def ec12990_1786_1_176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec12990_1786_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec12990_1786_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_142

@[reducible] noncomputable def ec12990_1786_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348857124679680))

@[reducible] noncomputable def ec12990_1786_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec12990_1786_1_181 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032710798190703894855680))

@[reducible] noncomputable def ec12990_1786_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032710798190703894930080))

@[reducible] noncomputable def ec12990_1786_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec12990_1786_1_27 ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec12990_1786_1_186 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e)

@[reducible] noncomputable def ec12990_1786_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_178

@[reducible] noncomputable def ec12990_1786_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_165

@[reducible] noncomputable def ec12990_1786_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_163

@[reducible] noncomputable def ec12990_1786_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_174

@[reducible] noncomputable def ec12990_1786_1_206 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_71 e) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_197

@[reducible] noncomputable def ec12990_1786_1_213 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_186 e ec12990_1786_1_34

@[reducible] noncomputable def ec12990_1786_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_195

@[reducible] noncomputable def ec12990_1786_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_201

@[reducible] noncomputable def ec12990_1786_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_199

@[reducible] noncomputable def ec12990_1786_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_217

@[reducible] noncomputable def ec12990_1786_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_222

@[reducible] noncomputable def ec12990_1786_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_212

@[reducible] noncomputable def ec12990_1786_1_235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_92 ec12990_1786_1_56 (ec12990_1786_1_51 e)

@[reducible] noncomputable def ec12990_1786_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_224

@[reducible] noncomputable def ec12990_1786_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_232

@[reducible] noncomputable def ec12990_1786_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_236

@[reducible] noncomputable def ec12990_1786_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_233

@[reducible] noncomputable def ec12990_1786_1_255 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_95 (ec12990_1786_1_71 e) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_234

@[reducible] noncomputable def ec12990_1786_1_260 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_12 (ec12990_1786_1_235 e)

@[reducible] noncomputable def ec12990_1786_1_265 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec12990_1786_1_255 e)

@[reducible] noncomputable def ec12990_1786_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_248

@[reducible] noncomputable def ec12990_1786_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_245

@[reducible] noncomputable def ec12990_1786_1_269 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_255 e)

@[reducible] noncomputable def ec12990_1786_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_246

@[reducible] noncomputable def ec12990_1786_1_272 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_256

@[reducible] noncomputable def ec12990_1786_1_273 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_260 e)

@[reducible] noncomputable def ec12990_1786_1_275 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_187 (ec12990_1786_1_76 e) ec12990_1786_1_50

@[reducible] noncomputable def ec12990_1786_1_281 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_187 (ec12990_1786_1_72 e) ec12990_1786_1_42

@[reducible] noncomputable def ec12990_1786_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_271

@[reducible] noncomputable def ec12990_1786_1_283 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_96 ec12990_1786_1_107 (ec12990_1786_1_108 e)

@[reducible] noncomputable def ec12990_1786_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_272

@[reducible] noncomputable def ec12990_1786_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_266

@[reducible] noncomputable def ec12990_1786_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_268

@[reducible] noncomputable def ec12990_1786_1_291 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_11 ec12990_1786_1_113 ec12990_1786_1_167

@[reducible] noncomputable def ec12990_1786_1_293 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_1786_1_281 e)

@[reducible] noncomputable def ec12990_1786_1_297 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_275 e)

@[reducible] noncomputable def ec12990_1786_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_285

@[reducible] noncomputable def ec12990_1786_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_290

@[reducible] noncomputable def ec12990_1786_1_300 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_283 e)

@[reducible] noncomputable def ec12990_1786_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_282

@[reducible] noncomputable def ec12990_1786_1_302 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_284

@[reducible] noncomputable def ec12990_1786_1_303 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_281 e)

@[reducible] noncomputable def ec12990_1786_1_305 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_96 (ec12990_1786_1_255 e)

@[reducible] noncomputable def ec12990_1786_1_306 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_293 e)

@[reducible] noncomputable def ec12990_1786_1_308 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_92 (ec12990_1786_1_235 e) (ec12990_1786_1_14 e)

@[reducible] noncomputable def ec12990_1786_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_302

@[reducible] noncomputable def ec12990_1786_1_310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_301

@[reducible] noncomputable def ec12990_1786_1_312 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_303 e)

@[reducible] noncomputable def ec12990_1786_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_299

@[reducible] noncomputable def ec12990_1786_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_298

@[reducible] noncomputable def ec12990_1786_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_310

@[reducible] noncomputable def ec12990_1786_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_316

@[reducible] noncomputable def ec12990_1786_1_323 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_96 ec12990_1786_1_253 (ec12990_1786_1_28 e)

@[reducible] noncomputable def ec12990_1786_1_326 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_66 e ec12990_1786_1_287

@[reducible] noncomputable def ec12990_1786_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_309

@[reducible] noncomputable def ec12990_1786_1_330 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_12 (ec12990_1786_1_308 e)

@[reducible] noncomputable def ec12990_1786_1_332 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) (ec12990_1786_1_303 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec12990_1786_1_333 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) (ec12990_1786_1_303 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec12990_1786_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_321

@[reducible] noncomputable def ec12990_1786_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_327

@[reducible] noncomputable def ec12990_1786_1_341 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_297 e) (ec12990_1786_1_47 e)

@[reducible] noncomputable def ec12990_1786_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_320

@[reducible] noncomputable def ec12990_1786_1_346 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_273 e) (ec12990_1786_1_112 e)

@[reducible] noncomputable def ec12990_1786_1_348 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_330 e)

@[reducible] noncomputable def ec12990_1786_1_349 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_281 e) ec12990_1786_1_104

@[reducible] noncomputable def ec12990_1786_1_350 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_305 e ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_345

@[reducible] noncomputable def ec12990_1786_1_352 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_96 (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)

@[reducible] noncomputable def ec12990_1786_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_334

@[reducible] noncomputable def ec12990_1786_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_338

@[reducible] noncomputable def ec12990_1786_1_359 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_96 (ec12990_1786_1_260 e) (ec12990_1786_1_76 e)

@[reducible] noncomputable def ec12990_1786_1_360 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_27 (ec12990_1786_1_323 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec12990_1786_1_364 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_352 e)

@[reducible] noncomputable def ec12990_1786_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_355

@[reducible] noncomputable def ec12990_1786_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_351

@[reducible] noncomputable def ec12990_1786_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec12990_1786_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec12990_1786_1_18 ec12990_1786_1_254 ec12990_1786_1_177

@[reducible] noncomputable def ec12990_1786_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_358

@[reducible] noncomputable def ec12990_1786_1_374 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_359 e)

@[reducible] noncomputable def ec12990_1786_1_375 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec12990_1786_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_59 (ec12990_1786_1_255 e) ec12990_1786_1_185

@[reducible] noncomputable def ec12990_1786_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_365

@[reducible] noncomputable def ec12990_1786_1_377 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_1786_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec12990_1786_1_29 ec12990_1786_1_270 ec12990_1786_1_176

@[reducible] noncomputable def ec12990_1786_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_366

@[reducible] noncomputable def ec12990_1786_1_383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_371

@[reducible] noncomputable def ec12990_1786_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_376

@[reducible] noncomputable def ec12990_1786_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_379

@[reducible] noncomputable def ec12990_1786_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_383

@[reducible] noncomputable def ec12990_1786_1_391 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_1786_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_1786_1_20 ec12990_1786_1_65 (ec12990_1786_1_333 e)

@[reducible] noncomputable def ec12990_1786_1_392 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_4 (ec12990_1786_1_303 e) ec12990_1786_1_179

@[reducible] noncomputable def ec12990_1786_1_394 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) ec12990_1786_1_3 (ec12990_1786_1_303 e) ec12990_1786_1_181

@[reducible] noncomputable def ec12990_1786_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_386

@[reducible] noncomputable def ec12990_1786_1_397 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_1786_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_1786_1_30 ec12990_1786_1_65 (ec12990_1786_1_332 e)

@[reducible] noncomputable def ec12990_1786_1_398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_385

@[reducible] noncomputable def ec12990_1786_1_399 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_24 (ec12990_1786_1_303 e) ec12990_1786_1_183

@[reducible] noncomputable def ec12990_1786_1_400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_389

@[reducible] noncomputable def ec12990_1786_1_401 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec12990_1786_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_59 (ec12990_1786_1_28 e) (ec12990_1786_1_360 e)

@[reducible] noncomputable def ec12990_1786_1_402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370

@[reducible] noncomputable def ec12990_1786_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_396

@[reducible] noncomputable def ec12990_1786_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_398

@[reducible] noncomputable def ec12990_1786_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_400

@[reducible] noncomputable def ec12990_1786_1_411 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377

@[reducible] noncomputable def ec12990_1786_1_415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_406

@[reducible] noncomputable def ec12990_1786_1_418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_407

@[reducible] noncomputable def ec12990_1786_1_419 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_408

@[reducible] noncomputable def ec12990_1786_1_422 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec12990_1786_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec12990_1786_1_26 (ec12990_1786_1_323 e) ec12990_1786_1_171

@[reducible] noncomputable def ec12990_1786_1_429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_415

@[reducible] noncomputable def ec12990_1786_1_430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_418

@[reducible] noncomputable def ec12990_1786_1_435 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec12990_1786_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_83 (ec12990_1786_1_71 e) (ec12990_1786_1_375 e)

@[reducible] noncomputable def ec12990_1786_1_447 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e)

@[reducible] noncomputable def ec12990_1786_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_429

@[reducible] noncomputable def ec12990_1786_1_453 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_323 e) ec12990_1786_1_254

@[reducible] noncomputable def ec12990_1786_1_457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_448

@[reducible] noncomputable def ec12990_1786_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_61 ec12990_1786_1_270 ec12990_1786_1_291

@[reducible] noncomputable def ec12990_1786_1_475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_457

@[reducible] noncomputable def ec12990_1786_1_480 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec12990_1786_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec12990_1786_1_41 (ec12990_1786_1_28 e) (ec12990_1786_1_422 e)

@[reducible] noncomputable def ec12990_1786_1_484 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_95 (ec12990_1786_1_323 e) ec12990_1786_1_254

@[reducible] noncomputable def ec12990_1786_1_487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_475

@[reducible] noncomputable def ec12990_1786_1_488 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) ec12990_1786_1_44 (ec12990_1786_1_122 e) (ec12990_1786_1_394 e)

@[reducible] noncomputable def ec12990_1786_1_489 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_1786_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_1786_1_48 ec12990_1786_1_113 (ec12990_1786_1_397 e)

@[reducible] noncomputable def ec12990_1786_1_491 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_62) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_62 (ec12990_1786_1_122 e) (ec12990_1786_1_392 e)

@[reducible] noncomputable def ec12990_1786_1_493 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_46 (ec12990_1786_1_122 e) (ec12990_1786_1_399 e)

@[reducible] noncomputable def ec12990_1786_1_495 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_1786_1_45) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_1786_1_45 (ec12990_1786_1_122 e) (ec12990_1786_1_391 e)

@[reducible] noncomputable def ec12990_1786_1_501 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_484 e)

@[reducible] noncomputable def ec12990_1786_1_507 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_487

@[reducible] noncomputable def ec12990_1786_1_510 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_136 (ec12990_1786_1_435 e)

@[reducible] noncomputable def ec12990_1786_1_521 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_501 e)

@[reducible] noncomputable def ec12990_1786_1_525 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_27 (ec12990_1786_1_484 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec12990_1786_1_539 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_96 (ec12990_1786_1_484 e)

@[reducible] noncomputable def ec12990_1786_1_550 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_484 e) ec12990_1786_1_104

@[reducible] noncomputable def ec12990_1786_1_554 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e)

@[reducible] noncomputable def ec12990_1786_1_555 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_98) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_98 (ec12990_1786_1_28 e) ec12990_1786_1_466

@[reducible] noncomputable def ec12990_1786_1_570 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e)

@[reducible] noncomputable def ec12990_1786_1_571 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_501 e) (ec12990_1786_1_117 e)

@[reducible] noncomputable def ec12990_1786_1_583 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_539 e ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_584 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_539 e (ec12990_1786_1_71 e)

@[reducible] noncomputable def ec12990_1786_1_593 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_584 e)

@[reducible] noncomputable def ec12990_1786_1_600 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_1786_1_9) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec12990_1786_1_9 (ec12990_1786_1_484 e) ec12990_1786_1_170

@[reducible] noncomputable def ec12990_1786_1_602 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec12990_1786_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec12990_1786_1_0 (ec12990_1786_1_484 e) ec12990_1786_1_180

@[reducible] noncomputable def ec12990_1786_1_610 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_82 ec12990_1786_1_113 (ec12990_1786_1_493 e)

@[reducible] noncomputable def ec12990_1786_1_634 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec12990_1786_1_49 (ec12990_1786_1_600 e)

@[reducible] noncomputable def ec12990_1786_1_647 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_305 e (ec12990_1786_1_484 e)

@[reducible] noncomputable def ec12990_1786_1_653 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_647 e)

@[reducible] noncomputable def ec12990_1786_1_670 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_1786_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_1786_1_87 ec12990_1786_1_270 (ec12990_1786_1_489 e)

@[reducible] noncomputable def ec12990_1786_1_671 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) ec12990_1786_1_93 ec12990_1786_1_270 (ec12990_1786_1_488 e)

@[reducible] noncomputable def ec12990_1786_1_672 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_79 ec12990_1786_1_270 (ec12990_1786_1_491 e)

@[reducible] noncomputable def ec12990_1786_1_701 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec12990_1786_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_59 (ec12990_1786_1_323 e) (ec12990_1786_1_525 e)

@[reducible] noncomputable def ec12990_1786_1_702 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_305 e (ec12990_1786_1_583 e)

@[reducible] noncomputable def ec12990_1786_1_704 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_593 e) ec12990_1786_1_288

@[reducible] noncomputable def ec12990_1786_1_705 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_186 e (ec12990_1786_1_653 e)

@[reducible] noncomputable def ec12990_1786_1_709 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_96 (ec12990_1786_1_108 e) (ec12990_1786_1_647 e)

@[reducible] noncomputable def ec12990_1786_1_715 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)

@[reducible] noncomputable def ec12990_1786_1_722 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_709 e)

@[reducible] noncomputable def ec12990_1786_1_732 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_148) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_148 (ec12990_1786_1_306 e) (ec12990_1786_1_555 e)

@[reducible] noncomputable def ec12990_1786_1_735 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_138 (ec12990_1786_1_255 e) (ec12990_1786_1_610 e)

@[reducible] noncomputable def ec12990_1786_1_743 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec12990_1786_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec12990_1786_1_63 (ec12990_1786_1_323 e) (ec12990_1786_1_602 e)

@[reducible] noncomputable def ec12990_1786_1_766 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec12990_1786_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_83 ec12990_1786_1_254 (ec12990_1786_1_701 e)

@[reducible] noncomputable def ec12990_1786_1_771 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_142) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) ec12990_1786_1_142 (ec12990_1786_1_306 e) (ec12990_1786_1_671 e)

@[reducible] noncomputable def ec12990_1786_1_775 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_584 e) (ec12990_1786_1_484 e)

@[reducible] noncomputable def ec12990_1786_1_780 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_136 (ec12990_1786_1_766 e)

@[reducible] noncomputable def ec12990_1786_1_799 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec12990_1786_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec12990_1786_1_80 ec12990_1786_1_254 (ec12990_1786_1_743 e)

@[reducible] noncomputable def ec12990_1786_1_805 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_163 (ec12990_1786_1_281 e) (ec12990_1786_1_732 e)

@[reducible] noncomputable def ec12990_1786_1_820 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)

@[reducible] noncomputable def ec12990_1786_1_839 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_132) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_132 (ec12990_1786_1_501 e) (ec12990_1786_1_672 e)

@[reducible] noncomputable def ec12990_1786_1_849 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_178) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) ec12990_1786_1_178 (ec12990_1786_1_281 e) (ec12990_1786_1_771 e)

@[reducible] noncomputable def ec12990_1786_1_874 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_165) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_165 (ec12990_1786_1_484 e) (ec12990_1786_1_735 e)

@[reducible] noncomputable def ec12990_1786_1_897 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_199) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_199 (ec12990_1786_1_364 e) (ec12990_1786_1_805 e)

@[reducible] noncomputable def ec12990_1786_1_904 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_174) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_174 (ec12990_1786_1_300 e) (ec12990_1786_1_839 e)

@[reducible] noncomputable def ec12990_1786_1_913 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_197) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_197 (ec12990_1786_1_269 e) (ec12990_1786_1_874 e)

@[reducible] noncomputable def ec12990_1786_1_917 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_195) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) ec12990_1786_1_195 (ec12990_1786_1_364 e) (ec12990_1786_1_849 e)

@[reducible] noncomputable def ec12990_1786_1_933 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_224) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_224 (ec12990_1786_1_297 e) (ec12990_1786_1_897 e)

@[reducible] noncomputable def ec12990_1786_1_942 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_217) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) ec12990_1786_1_217 (ec12990_1786_1_297 e) (ec12990_1786_1_917 e)

@[reducible] noncomputable def ec12990_1786_1_945 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_236) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_236 (ec12990_1786_1_47 e) (ec12990_1786_1_933 e)

@[reducible] noncomputable def ec12990_1786_1_959 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_232) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) ec12990_1786_1_232 (ec12990_1786_1_47 e) (ec12990_1786_1_942 e)

@[reducible] noncomputable def ec12990_1786_1_961 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_201) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_201 (ec12990_1786_1_593 e) (ec12990_1786_1_904 e)

@[reducible] noncomputable def ec12990_1786_1_965 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_212 (ec12990_1786_1_501 e) (ec12990_1786_1_913 e)

@[reducible] noncomputable def ec12990_1786_1_973 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_222) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_222 (ec12990_1786_1_117 e) (ec12990_1786_1_961 e)

@[reducible] noncomputable def ec12990_1786_1_985 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_234) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_234 (ec12990_1786_1_323 e) (ec12990_1786_1_965 e)

@[reducible] noncomputable def ec12990_1786_1_990 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_233) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_233 (ec12990_1786_1_306 e) (ec12990_1786_1_973 e)

@[reducible] noncomputable def ec12990_1786_1_995 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_256) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_256 ec12990_1786_1_254 (ec12990_1786_1_985 e)

@[reducible] noncomputable def ec12990_1786_1_996 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_246) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_246 (ec12990_1786_1_722 e) (ec12990_1786_1_945 e)

@[reducible] noncomputable def ec12990_1786_1_1000 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_248) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_248 (ec12990_1786_1_281 e) (ec12990_1786_1_990 e)

@[reducible] noncomputable def ec12990_1786_1_1001 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_245) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) ec12990_1786_1_245 (ec12990_1786_1_722 e) (ec12990_1786_1_959 e)

@[reducible] noncomputable def ec12990_1786_1_1003 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_271) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_271 (ec12990_1786_1_155 e) (ec12990_1786_1_996 e)

@[reducible] noncomputable def ec12990_1786_1_1007 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_268) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) ec12990_1786_1_268 (ec12990_1786_1_155 e) (ec12990_1786_1_1001 e)

@[reducible] noncomputable def ec12990_1786_1_1014 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_266) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_266 (ec12990_1786_1_364 e) (ec12990_1786_1_1000 e)

@[reducible] noncomputable def ec12990_1786_1_1016 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_272) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_272 (ec12990_1786_1_584 e) (ec12990_1786_1_995 e)

@[reducible] noncomputable def ec12990_1786_1_1020 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_284) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_284 (ec12990_1786_1_28 e) (ec12990_1786_1_1016 e)

@[reducible] noncomputable def ec12990_1786_1_1022 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_285 (ec12990_1786_1_297 e) (ec12990_1786_1_1014 e)

@[reducible] noncomputable def ec12990_1786_1_1026 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_282) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_282 (ec12990_1786_1_653 e) (ec12990_1786_1_1003 e)

@[reducible] noncomputable def ec12990_1786_1_1029 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_298) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_298 ec12990_1786_1_34 (ec12990_1786_1_1022 e)

@[reducible] noncomputable def ec12990_1786_1_1031 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_290) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) ec12990_1786_1_290 (ec12990_1786_1_653 e) (ec12990_1786_1_1007 e)

@[reducible] noncomputable def ec12990_1786_1_1032 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_302) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_302 (ec12990_1786_1_306 e) (ec12990_1786_1_1020 e)

@[reducible] noncomputable def ec12990_1786_1_1035 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_316) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_316 (ec12990_1786_1_47 e) (ec12990_1786_1_1029 e)

@[reducible] noncomputable def ec12990_1786_1_1038 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_299) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) ec12990_1786_1_299 (ec12990_1786_1_112 e) (ec12990_1786_1_1031 e)

@[reducible] noncomputable def ec12990_1786_1_1039 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_301) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_301 (ec12990_1786_1_374 e) (ec12990_1786_1_1026 e)

@[reducible] noncomputable def ec12990_1786_1_1041 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_309) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_309 (ec12990_1786_1_281 e) (ec12990_1786_1_1032 e)

@[reducible] noncomputable def ec12990_1786_1_1045 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)

@[reducible] noncomputable def ec12990_1786_1_1046 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_321) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_321 ec12990_1786_1_36 (ec12990_1786_1_1035 e)

@[reducible] noncomputable def ec12990_1786_1_1058 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_310) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_310 (ec12990_1786_1_273 e) (ec12990_1786_1_1039 e)

@[reducible] noncomputable def ec12990_1786_1_1063 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_327 (ec12990_1786_1_364 e) (ec12990_1786_1_1041 e)

@[reducible] noncomputable def ec12990_1786_1_1064 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_320) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_320 (ec12990_1786_1_112 e) (ec12990_1786_1_1058 e)

@[reducible] noncomputable def ec12990_1786_1_1068 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_338) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_338 (ec12990_1786_1_297 e) (ec12990_1786_1_1063 e)

@[reducible] noncomputable def ec12990_1786_1_1070 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_345) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_345 (ec12990_1786_1_303 e) (ec12990_1786_1_1064 e)

@[reducible] noncomputable def ec12990_1786_1_1071 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_334) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_334 (ec12990_1786_1_722 e) (ec12990_1786_1_1046 e)

@[reducible] noncomputable def ec12990_1786_1_1072 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_358 (ec12990_1786_1_47 e) (ec12990_1786_1_1068 e)

@[reducible] noncomputable def ec12990_1786_1_1073 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_351) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_351 (ec12990_1786_1_122 e) (ec12990_1786_1_1070 e)

@[reducible] noncomputable def ec12990_1786_1_1074 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_355) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_355 ec12990_1786_1_35 (ec12990_1786_1_1071 e)

@[reducible] noncomputable def ec12990_1786_1_1075 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_365) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_365 (ec12990_1786_1_155 e) (ec12990_1786_1_1074 e)

@[reducible] noncomputable def ec12990_1786_1_1076 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_366) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_366 (ec12990_1786_1_484 e) (ec12990_1786_1_1073 e)

@[reducible] noncomputable def ec12990_1786_1_1078 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_371) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_371 (ec12990_1786_1_647 e) (ec12990_1786_1_1072 e)

@[reducible] noncomputable def ec12990_1786_1_1079 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_376) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_376 (ec12990_1786_1_348 e) (ec12990_1786_1_1075 e)

@[reducible] noncomputable def ec12990_1786_1_1083 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_379) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_379 (ec12990_1786_1_501 e) (ec12990_1786_1_1076 e)

@[reducible] noncomputable def ec12990_1786_1_1088 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_385) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_385 (ec12990_1786_1_653 e) (ec12990_1786_1_1079 e)

@[reducible] noncomputable def ec12990_1786_1_1089 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_383 (ec12990_1786_1_722 e) (ec12990_1786_1_1078 e)

@[reducible] noncomputable def ec12990_1786_1_1090 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_386) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_386 (ec12990_1786_1_323 e) (ec12990_1786_1_1083 e)

@[reducible] noncomputable def ec12990_1786_1_1093 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_389 (ec12990_1786_1_155 e) (ec12990_1786_1_1089 e)

@[reducible] noncomputable def ec12990_1786_1_1095 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_396) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_396 ec12990_1786_1_254 (ec12990_1786_1_1090 e)

@[reducible] noncomputable def ec12990_1786_1_1096 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_398) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_398 (ec12990_1786_1_374 e) (ec12990_1786_1_1088 e)

@[reducible] noncomputable def ec12990_1786_1_1097 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_406) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_406 (ec12990_1786_1_300 e) (ec12990_1786_1_1095 e)

@[reducible] noncomputable def ec12990_1786_1_1098 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_407) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_407 (ec12990_1786_1_273 e) (ec12990_1786_1_1096 e)

@[reducible] noncomputable def ec12990_1786_1_1099 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_400) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_400 (ec12990_1786_1_653 e) (ec12990_1786_1_1093 e)

@[reducible] noncomputable def ec12990_1786_1_1101 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_418) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) ec12990_1786_1_418 (ec12990_1786_1_112 e) (ec12990_1786_1_1098 e)

@[reducible] noncomputable def ec12990_1786_1_1102 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_408) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) ec12990_1786_1_408 (ec12990_1786_1_112 e) (ec12990_1786_1_1099 e)

@[reducible] noncomputable def ec12990_1786_1_1104 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)

@[reducible] noncomputable def ec12990_1786_1_1118 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_415) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_415 (ec12990_1786_1_593 e) (ec12990_1786_1_1097 e)

@[reducible] noncomputable def ec12990_1786_1_1123 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)

@[reducible] noncomputable def ec12990_1786_1_1135 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_429) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_429 (ec12990_1786_1_117 e) (ec12990_1786_1_1118 e)

@[reducible] noncomputable def ec12990_1786_1_1138 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_448) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_448 ec12990_1786_1_34 (ec12990_1786_1_1135 e)

@[reducible] noncomputable def ec12990_1786_1_1139 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_457) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_457 ec12990_1786_1_36 (ec12990_1786_1_1138 e)

@[reducible] noncomputable def ec12990_1786_1_1140 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_475) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_475 ec12990_1786_1_35 (ec12990_1786_1_1139 e)

@[reducible] noncomputable def ec12990_1786_1_1145 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_487) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_487 (ec12990_1786_1_348 e) (ec12990_1786_1_1140 e)

@[reducible] noncomputable def ec12990_1786_1_1150 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)

variable {f : Paths w} {M : Matrix e.B e.B ℂ} {v : e.Tray} {T : Finset e.SampleIdx}
  {X : e.Points}

@[reducible] noncomputable def ec12990_2713_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) (nat_lit 1)

@[reducible] noncomputable def ec12990_2713_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) (nat_lit 1)

@[reducible] noncomputable def ec12990_2713_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) (nat_lit 1)

@[reducible] noncomputable def ec12990_2713_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec12990_2713_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec12990_2713_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) (nat_lit 1)

@[reducible] noncomputable def ec12990_2713_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec12990_2713_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec12990_2713_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec12990_2713_1_20 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_2713_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_2713_1_8

@[reducible] noncomputable def ec12990_2713_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec12990_2713_1_16

@[reducible] noncomputable def ec12990_2713_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec12990_2713_1_13

@[reducible] noncomputable def ec12990_2713_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec12990_2713_1_10

@[reducible] noncomputable def ec12990_2713_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_2713_1_19

@[reducible] noncomputable def ec12990_2713_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_1

@[reducible] noncomputable def ec12990_2713_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_2713_1_18

@[reducible] noncomputable def ec12990_2713_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_0

@[reducible] noncomputable def ec12990_2713_1_43 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)

@[reducible] noncomputable def ec12990_2713_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_2

@[reducible] noncomputable def ec12990_2713_1_49 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_15 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_2713_1_52 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_15 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_2713_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_40

@[reducible] noncomputable def ec12990_2713_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_2713_1_29

@[reducible] noncomputable def ec12990_2713_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_38

@[reducible] noncomputable def ec12990_2713_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec12990_2713_1_32

@[reducible] noncomputable def ec12990_2713_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_2713_1_37

@[reducible] noncomputable def ec12990_2713_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_44

@[reducible] noncomputable def ec12990_2713_1_67 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)

@[reducible] noncomputable def ec12990_2713_1_76 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_52 e)

@[reducible] noncomputable def ec12990_2713_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec12990_2713_1_62

@[reducible] noncomputable def ec12990_2713_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_2713_1_63

@[reducible] noncomputable def ec12990_2713_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_60

@[reducible] noncomputable def ec12990_2713_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_65

@[reducible] noncomputable def ec12990_2713_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_55

@[reducible] noncomputable def ec12990_2713_1_98 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_2713_1_67 e)

@[reducible] noncomputable def ec12990_2713_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669961428175700))

@[reducible] noncomputable def ec12990_2713_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec12990_2713_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_93

@[reducible] noncomputable def ec12990_2713_1_107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7304910653188982441134000))

@[reducible] noncomputable def ec12990_2713_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_88

@[reducible] noncomputable def ec12990_2713_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec12990_2713_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_86

@[reducible] noncomputable def ec12990_2713_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec12990_2713_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec12990_2713_1_82

@[reducible] noncomputable def ec12990_2713_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_108

@[reducible] noncomputable def ec12990_2713_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_111

@[reducible] noncomputable def ec12990_2713_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_106

@[reducible] noncomputable def ec12990_2713_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_129

@[reducible] noncomputable def ec12990_2713_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_128

@[reducible] noncomputable def ec12990_2713_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_122

@[reducible] noncomputable def ec12990_2713_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_132

@[reducible] noncomputable def ec12990_2713_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_140

@[reducible] noncomputable def ec12990_2713_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_138

@[reducible] noncomputable def ec12990_2713_1_157 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_118 (ec12990_2713_1_49 e)

@[reducible] noncomputable def ec12990_2713_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_154

@[reducible] noncomputable def ec12990_2713_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_151

@[reducible] noncomputable def ec12990_2713_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_150

@[reducible] noncomputable def ec12990_2713_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_159

@[reducible] noncomputable def ec12990_2713_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_162

@[reducible] noncomputable def ec12990_2713_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_166

@[reducible] noncomputable def ec12990_2713_1_179 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_118 (ec12990_2713_1_52 e) ec12990_2713_1_35

@[reducible] noncomputable def ec12990_2713_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_174

@[reducible] noncomputable def ec12990_2713_1_183 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_157 e ec12990_2713_1_36

@[reducible] noncomputable def ec12990_2713_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_171

@[reducible] noncomputable def ec12990_2713_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_175

@[reducible] noncomputable def ec12990_2713_1_187 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_157 e ec12990_2713_1_41

@[reducible] noncomputable def ec12990_2713_1_189 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_157 e ec12990_2713_1_35

@[reducible] noncomputable def ec12990_2713_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_2713_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_2713_1_19 ec12990_2713_1_69 ec12990_2713_1_110

@[reducible] noncomputable def ec12990_2713_1_194 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_2713_1_179 e)

@[reducible] noncomputable def ec12990_2713_1_199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_187 e)

@[reducible] noncomputable def ec12990_2713_1_201 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_183 e)

@[reducible] noncomputable def ec12990_2713_1_203 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)

@[reducible] noncomputable def ec12990_2713_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_184

@[reducible] noncomputable def ec12990_2713_1_205 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_179 e)

@[reducible] noncomputable def ec12990_2713_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_186

@[reducible] noncomputable def ec12990_2713_1_207 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_194 e)

@[reducible] noncomputable def ec12990_2713_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_204

@[reducible] noncomputable def ec12990_2713_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_206

@[reducible] noncomputable def ec12990_2713_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_212

@[reducible] noncomputable def ec12990_2713_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_211

@[reducible] noncomputable def ec12990_2713_1_226 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) (nat_lit 1) (ec12990_2713_1_203 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7231123676894144234659600))

@[reducible] noncomputable def ec12990_2713_1_229 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_203 e) (ec12990_2713_1_43 e)

@[reducible] noncomputable def ec12990_2713_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_222

@[reducible] noncomputable def ec12990_2713_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_219

@[reducible] noncomputable def ec12990_2713_1_236 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_58 (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc ec12990_2713_1_42)))) (ec12990_2713_1_52 e)

@[reducible] noncomputable def ec12990_2713_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_231

@[reducible] noncomputable def ec12990_2713_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_232

@[reducible] noncomputable def ec12990_2713_1_241 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_58 (ec12990_2713_1_187 e) (ec12990_2713_1_20 e)

@[reducible] noncomputable def ec12990_2713_1_243 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_58 (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)

@[reducible] noncomputable def ec12990_2713_1_244 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_58 (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)

@[reducible] noncomputable def ec12990_2713_1_246 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Layout.dye e (ec12990_2713_1_236 e)

@[reducible] noncomputable def ec12990_2713_1_251 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_244 e)

@[reducible] noncomputable def ec12990_2713_1_254 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_243 e)

@[reducible] noncomputable def ec12990_2713_1_256 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_241 e)

@[reducible] noncomputable def ec12990_2713_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_240

@[reducible] noncomputable def ec12990_2713_1_259 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Compiler.Setup.threshold (OAI.NumberTheory.Transcendence.Mobile.Layout.setup e) (ec12990_2713_1_241 e)

@[reducible] noncomputable def ec12990_2713_1_260 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_246 e)

@[reducible] noncomputable def ec12990_2713_1_266 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_2713_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec12990_2713_1_18 ec12990_2713_1_170 ec12990_2713_1_113

@[reducible] noncomputable def ec12990_2713_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_258

@[reducible] noncomputable def ec12990_2713_1_270 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec12990_2713_1_259 e)

@[reducible] noncomputable def ec12990_2713_1_271 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_259 e)

@[reducible] noncomputable def ec12990_2713_1_272 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec12990_2713_1_244 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec12990_2713_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_268

@[reducible] noncomputable def ec12990_2713_1_283 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_251 e) ec12990_2713_1_25

@[reducible] noncomputable def ec12990_2713_1_286 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_1 (ec12990_2713_1_203 e) ec12990_2713_1_107

@[reducible] noncomputable def ec12990_2713_1_289 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_0 (ec12990_2713_1_203 e) ec12990_2713_1_101

@[reducible] noncomputable def ec12990_2713_1_290 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_2713_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_2713_1_8 (ec12990_2713_1_205 e) ec12990_2713_1_103

@[reducible] noncomputable def ec12990_2713_1_292 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec12990_2713_1_259 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec12990_2713_1_293 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116) (nat_lit 1) (ec12990_2713_1_259 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116))

@[reducible] noncomputable def ec12990_2713_1_294 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) ec12990_2713_1_2 ec12990_2713_1_45 (ec12990_2713_1_226 e)

@[reducible] noncomputable def ec12990_2713_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266

@[reducible] noncomputable def ec12990_2713_1_343 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_2713_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_2713_1_37 ec12990_2713_1_170 ec12990_2713_1_193

@[reducible] noncomputable def ec12990_2713_1_357 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_2713_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_2713_1_29 (ec12990_2713_1_76 e) (ec12990_2713_1_290 e)

@[reducible] noncomputable def ec12990_2713_1_358 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_40) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_40 ec12990_2713_1_69 (ec12990_2713_1_289 e)

@[reducible] noncomputable def ec12990_2713_1_372 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec12990_2713_1_244 e) ec12990_2713_1_164

@[reducible] noncomputable def ec12990_2713_1_374 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_58 (ec12990_2713_1_244 e) ec12990_2713_1_177

@[reducible] noncomputable def ec12990_2713_1_381 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec12990_2713_1_374 e)

@[reducible] noncomputable def ec12990_2713_1_382 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_374 e)

@[reducible] noncomputable def ec12990_2713_1_391 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e)

@[reducible] noncomputable def ec12990_2713_1_408 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_259 e) (ec12990_2713_1_246 e)

@[reducible] noncomputable def ec12990_2713_1_417 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec12990_2713_1_259 e) (ec12990_2713_1_246 e)

@[reducible] noncomputable def ec12990_2713_1_422 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec12990_2713_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec12990_2713_1_10 (ec12990_2713_1_244 e) (ec12990_2713_1_292 e)

@[reducible] noncomputable def ec12990_2713_1_423 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_417 e)

@[reducible] noncomputable def ec12990_2713_1_425 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec12990_2713_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116) ec12990_2713_1_13 (ec12990_2713_1_246 e) (ec12990_2713_1_293 e)

@[reducible] noncomputable def ec12990_2713_1_428 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) ec12990_2713_1_44 (ec12990_2713_1_254 e) (ec12990_2713_1_294 e)

@[reducible] noncomputable def ec12990_2713_1_430 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_38 (ec12990_2713_1_260 e) (ec12990_2713_1_286 e)

@[reducible] noncomputable def ec12990_2713_1_437 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e)

@[reducible] noncomputable def ec12990_2713_1_439 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_2713_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_2713_1_63 (ec12990_2713_1_205 e) ec12990_2713_1_343

@[reducible] noncomputable def ec12990_2713_1_455 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)

@[reducible] noncomputable def ec12990_2713_1_474 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec12990_2713_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec12990_2713_1_16 (ec12990_2713_1_374 e) (ec12990_2713_1_272 e)

@[reducible] noncomputable def ec12990_2713_1_485 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e)

@[reducible] noncomputable def ec12990_2713_1_496 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) ec12990_2713_1_65 (ec12990_2713_1_201 e) (ec12990_2713_1_428 e)

@[reducible] noncomputable def ec12990_2713_1_500 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec12990_2713_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116) ec12990_2713_1_32 (ec12990_2713_1_244 e) (ec12990_2713_1_425 e)

@[reducible] noncomputable def ec12990_2713_1_514 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_55 (ec12990_2713_1_382 e) (ec12990_2713_1_358 e)

@[reducible] noncomputable def ec12990_2713_1_534 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_60 (ec12990_2713_1_382 e) (ec12990_2713_1_430 e)

@[reducible] noncomputable def ec12990_2713_1_537 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_93 ec12990_2713_1_170 (ec12990_2713_1_514 e)

@[reducible] noncomputable def ec12990_2713_1_540 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_88) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) ec12990_2713_1_88 (ec12990_2713_1_271 e) (ec12990_2713_1_496 e)

@[reducible] noncomputable def ec12990_2713_1_549 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) ec12990_2713_1_108 (ec12990_2713_1_43 e) (ec12990_2713_1_540 e)

@[reducible] noncomputable def ec12990_2713_1_553 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_86) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_86 ec12990_2713_1_170 (ec12990_2713_1_534 e)

@[reducible] noncomputable def ec12990_2713_1_555 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec12990_2713_1_62) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116) ec12990_2713_1_62 (ec12990_2713_1_374 e) (ec12990_2713_1_500 e)

@[reducible] noncomputable def ec12990_2713_1_560 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_122) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) ec12990_2713_1_122 ec12990_2713_1_170 (ec12990_2713_1_549 e)

@[reducible] noncomputable def ec12990_2713_1_570 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_106) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_106 (ec12990_2713_1_423 e) (ec12990_2713_1_537 e)

@[reducible] noncomputable def ec12990_2713_1_572 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_140) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) ec12990_2713_1_140 (ec12990_2713_1_207 e) (ec12990_2713_1_560 e)

@[reducible] noncomputable def ec12990_2713_1_574 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec12990_2713_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116) ec12990_2713_1_82 (ec12990_2713_1_417 e) (ec12990_2713_1_555 e)

@[reducible] noncomputable def ec12990_2713_1_575 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_111) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_111 (ec12990_2713_1_423 e) (ec12990_2713_1_553 e)

@[reducible] noncomputable def ec12990_2713_1_578 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e)

@[reducible] noncomputable def ec12990_2713_1_587 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_128) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_128 ec12990_2713_1_25 (ec12990_2713_1_575 e)

@[reducible] noncomputable def ec12990_2713_1_588 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_129 (ec12990_2713_1_259 e) (ec12990_2713_1_570 e)

@[reducible] noncomputable def ec12990_2713_1_589 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_151) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) ec12990_2713_1_151 (ec12990_2713_1_179 e) (ec12990_2713_1_572 e)

@[reducible] noncomputable def ec12990_2713_1_593 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_138 ec12990_2713_1_28 (ec12990_2713_1_587 e)

@[reducible] noncomputable def ec12990_2713_1_594 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_132) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_132 ec12990_2713_1_25 (ec12990_2713_1_588 e)

@[reducible] noncomputable def ec12990_2713_1_599 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_162) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) ec12990_2713_1_162 (ec12990_2713_1_67 e) (ec12990_2713_1_589 e)

@[reducible] noncomputable def ec12990_2713_1_601 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_154) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_154 ec12990_2713_1_24 (ec12990_2713_1_593 e)

@[reducible] noncomputable def ec12990_2713_1_605 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_159 (ec12990_2713_1_43 e) (ec12990_2713_1_601 e)

@[reducible] noncomputable def ec12990_2713_1_606 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_150) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_150 (ec12990_2713_1_246 e) (ec12990_2713_1_594 e)

@[reducible] noncomputable def ec12990_2713_1_607 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) ec12990_2713_1_174) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) ec12990_2713_1_174 (ec12990_2713_1_251 e) (ec12990_2713_1_599 e)

@[reducible] noncomputable def ec12990_2713_1_608 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_166) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_166 ec12990_2713_1_28 (ec12990_2713_1_606 e)

@[reducible] noncomputable def ec12990_2713_1_609 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)

@[reducible] noncomputable def ec12990_2713_1_625 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_171) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_171 (ec12990_2713_1_256 e) (ec12990_2713_1_605 e)

@[reducible] noncomputable def ec12990_2713_1_626 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_175) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_175 ec12990_2713_1_24 (ec12990_2713_1_608 e)

@[reducible] noncomputable def ec12990_2713_1_630 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_184) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_184 (ec12990_2713_1_199 e) (ec12990_2713_1_625 e)

@[reducible] noncomputable def ec12990_2713_1_632 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_186) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_186 (ec12990_2713_1_374 e) (ec12990_2713_1_626 e)

@[reducible] noncomputable def ec12990_2713_1_633 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_204) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_204 (ec12990_2713_1_207 e) (ec12990_2713_1_630 e)

@[reducible] noncomputable def ec12990_2713_1_637 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_211) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_211 (ec12990_2713_1_179 e) (ec12990_2713_1_633 e)

@[reducible] noncomputable def ec12990_2713_1_638 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_206) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_206 (ec12990_2713_1_417 e) (ec12990_2713_1_632 e)

@[reducible] noncomputable def ec12990_2713_1_639 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_222) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_222 (ec12990_2713_1_67 e) (ec12990_2713_1_637 e)

@[reducible] noncomputable def ec12990_2713_1_641 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_212 (ec12990_2713_1_43 e) (ec12990_2713_1_638 e)

@[reducible] noncomputable def ec12990_2713_1_642 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) ec12990_2713_1_231) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) ec12990_2713_1_231 (ec12990_2713_1_251 e) (ec12990_2713_1_639 e)

@[reducible] noncomputable def ec12990_2713_1_646 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_219) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_219 (ec12990_2713_1_207 e) (ec12990_2713_1_641 e)

@[reducible] noncomputable def ec12990_2713_1_647 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)

@[reducible] noncomputable def ec12990_2713_1_662 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_232) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_232 (ec12990_2713_1_179 e) (ec12990_2713_1_646 e)

@[reducible] noncomputable def ec12990_2713_1_664 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_240) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_240 (ec12990_2713_1_244 e) (ec12990_2713_1_662 e)

@[reducible] noncomputable def ec12990_2713_1_667 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_258) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_258 (ec12990_2713_1_67 e) (ec12990_2713_1_664 e)

@[reducible] noncomputable def ec12990_2713_1_668 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) ec12990_2713_1_268) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) ec12990_2713_1_268 (ec12990_2713_1_251 e) (ec12990_2713_1_667 e)

@[reducible] noncomputable def ec12990_2713_1_672 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)

@[reducible] noncomputable def ec12990_2926_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) (nat_lit 1)

@[reducible] noncomputable def ec12990_2926_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) (nat_lit 1)

@[reducible] noncomputable def ec12990_2926_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec12990_2926_1_9 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_2926_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec12990_2926_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec12990_2926_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) (nat_lit 1)

@[reducible] noncomputable def ec12990_2926_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec12990_2926_1_2

@[reducible] noncomputable def ec12990_2926_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_2926_1_8

@[reducible] noncomputable def ec12990_2926_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_2926_1_12

@[reducible] noncomputable def ec12990_2926_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_2926_1_11

@[reducible] noncomputable def ec12990_2926_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_4

@[reducible] noncomputable def ec12990_2926_1_24 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_9 e)

@[reducible] noncomputable def ec12990_2926_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_13

@[reducible] noncomputable def ec12990_2926_1_29 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_5 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_2926_1_32 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_5 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_2926_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_23

@[reducible] noncomputable def ec12990_2926_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec12990_2926_1_18

@[reducible] noncomputable def ec12990_2926_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_2926_1_20

@[reducible] noncomputable def ec12990_2926_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_2926_1_21

@[reducible] noncomputable def ec12990_2926_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_25

@[reducible] noncomputable def ec12990_2926_1_42 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_29 e)

@[reducible] noncomputable def ec12990_2926_1_48 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_32 e)

@[reducible] noncomputable def ec12990_2926_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_34

@[reducible] noncomputable def ec12990_2926_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_39

@[reducible] noncomputable def ec12990_2926_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_2926_1_38

@[reducible] noncomputable def ec12990_2926_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec12990_2926_1_36

@[reducible] noncomputable def ec12990_2926_1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec12990_2926_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec12990_2926_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22136092888451461944400))

@[reducible] noncomputable def ec12990_2926_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_54

@[reducible] noncomputable def ec12990_2926_1_71 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 590295810358705651808))

@[reducible] noncomputable def ec12990_2926_1_76 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec12990_2926_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_51

@[reducible] noncomputable def ec12990_2926_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640))

@[reducible] noncomputable def ec12990_2926_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_77

@[reducible] noncomputable def ec12990_2926_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_68

@[reducible] noncomputable def ec12990_2926_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_87

@[reducible] noncomputable def ec12990_2926_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_83

@[reducible] noncomputable def ec12990_2926_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_96

@[reducible] noncomputable def ec12990_2926_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_102

@[reducible] noncomputable def ec12990_2926_1_150 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_81 (ec12990_2926_1_29 e) ec12990_2926_1_17

@[reducible] noncomputable def ec12990_2926_1_153 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_81 (ec12990_2926_1_32 e) ec12990_2926_1_26

@[reducible] noncomputable def ec12990_2926_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec12990_2926_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec12990_2926_1_2 ec12990_2926_1_47 ec12990_2926_1_78

@[reducible] noncomputable def ec12990_2926_1_158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_2926_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_2926_1_12 ec12990_2926_1_47 ec12990_2926_1_66

@[reducible] noncomputable def ec12990_2926_1_159 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_2926_1_150 e)

@[reducible] noncomputable def ec12990_2926_1_161 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_153 e)

@[reducible] noncomputable def ec12990_2926_1_164 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_150 e)

@[reducible] noncomputable def ec12990_2926_1_168 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_159 e)

@[reducible] noncomputable def ec12990_2926_1_192 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_35 ec12990_2926_1_124 (ec12990_2926_1_29 e)

@[reducible] noncomputable def ec12990_2926_1_193 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_35 ec12990_2926_1_125 (ec12990_2926_1_29 e)

@[reducible] noncomputable def ec12990_2926_1_198 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_35 (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)

@[reducible] noncomputable def ec12990_2926_1_204 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_198 e)

@[reducible] noncomputable def ec12990_2926_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_2926_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec12990_2926_1_11 ec12990_2926_1_138 ec12990_2926_1_65

@[reducible] noncomputable def ec12990_2926_1_206 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_2926_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_2926_1_8 (ec12990_2926_1_164 e) ec12990_2926_1_76

@[reducible] noncomputable def ec12990_2926_1_207 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec12990_2926_1_9 e) (ec12990_2926_1_193 e)

@[reducible] noncomputable def ec12990_2926_1_210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205

@[reducible] noncomputable def ec12990_2926_1_215 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) ec12990_2926_1_13 (ec12990_2926_1_193 e) ec12990_2926_1_71

@[reducible] noncomputable def ec12990_2926_1_223 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) ec12990_2926_1_4 (ec12990_2926_1_204 e) ec12990_2926_1_67

@[reducible] noncomputable def ec12990_2926_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_2926_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_2926_1_21 ec12990_2926_1_138 ec12990_2926_1_158

@[reducible] noncomputable def ec12990_2926_1_227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec12990_2926_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec12990_2926_1_18 ec12990_2926_1_138 ec12990_2926_1_154

@[reducible] noncomputable def ec12990_2926_1_233 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_2926_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_2926_1_20 (ec12990_2926_1_42 e) (ec12990_2926_1_206 e)

@[reducible] noncomputable def ec12990_2926_1_246 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e)

@[reducible] noncomputable def ec12990_2926_1_251 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) ec12990_2926_1_25 ec12990_2926_1_130 (ec12990_2926_1_215 e)

@[reducible] noncomputable def ec12990_2926_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec12990_2926_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec12990_2926_1_36 ec12990_2926_1_143 ec12990_2926_1_227

@[reducible] noncomputable def ec12990_2926_1_257 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) ec12990_2926_1_23 (ec12990_2926_1_161 e) (ec12990_2926_1_223 e)

@[reducible] noncomputable def ec12990_2926_1_258 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_2926_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_2926_1_38 (ec12990_2926_1_164 e) ec12990_2926_1_226

@[reducible] noncomputable def ec12990_2926_1_259 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_39) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) ec12990_2926_1_39 (ec12990_2926_1_29 e) (ec12990_2926_1_251 e)

@[reducible] noncomputable def ec12990_2926_1_261 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256

@[reducible] noncomputable def ec12990_2926_1_275 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) ec12990_2926_1_34 (ec12990_2926_1_24 e) (ec12990_2926_1_257 e)

@[reducible] noncomputable def ec12990_2926_1_276 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)

@[reducible] noncomputable def ec12990_2926_1_285 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) ec12990_2926_1_54 (ec12990_2926_1_9 e) (ec12990_2926_1_259 e)

@[reducible] noncomputable def ec12990_2926_1_290 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_51) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) ec12990_2926_1_51 ec12990_2926_1_138 (ec12990_2926_1_275 e)

@[reducible] noncomputable def ec12990_2926_1_294 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) ec12990_2926_1_68 (ec12990_2926_1_192 e) (ec12990_2926_1_285 e)

@[reducible] noncomputable def ec12990_2926_1_295 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) ec12990_2926_1_77 (ec12990_2926_1_48 e) (ec12990_2926_1_290 e)

@[reducible] noncomputable def ec12990_2926_1_298 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) ec12990_2926_1_83 (ec12990_2926_1_168 e) (ec12990_2926_1_295 e)

@[reducible] noncomputable def ec12990_2926_1_299 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) ec12990_2926_1_87 (ec12990_2926_1_198 e) (ec12990_2926_1_294 e)

@[reducible] noncomputable def ec12990_2926_1_302 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) ec12990_2926_1_102) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) ec12990_2926_1_102 (ec12990_2926_1_150 e) (ec12990_2926_1_298 e)

@[reducible] noncomputable def ec12990_2926_1_304 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)

@[reducible] noncomputable def ec12990_2926_1_316 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) ec12990_2926_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) ec12990_2926_1_96 (ec12990_2926_1_207 e) (ec12990_2926_1_299 e)

@[reducible] noncomputable def ec12990_2926_1_321 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)

@[reducible] noncomputable def ec12990_3722_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) (nat_lit 1)

@[reducible] noncomputable def ec12990_3722_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) (nat_lit 1)

@[reducible] noncomputable def ec12990_3722_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec12990_3722_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66650212) (nat_lit 1)

@[reducible] noncomputable def ec12990_3722_1_7 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_3722_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429428010254336000) (nat_lit 1)

@[reducible] noncomputable def ec12990_3722_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)

@[reducible] noncomputable def ec12990_3722_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_3722_1_3

@[reducible] noncomputable def ec12990_3722_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) ec12990_3722_1_0

@[reducible] noncomputable def ec12990_3722_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) ec12990_3722_1_2

@[reducible] noncomputable def ec12990_3722_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec12990_3722_1_10

@[reducible] noncomputable def ec12990_3722_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429428010254336000) ec12990_3722_1_9

@[reducible] noncomputable def ec12990_3722_1_20 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_7 e)

@[reducible] noncomputable def ec12990_3722_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66650212) ec12990_3722_1_6

@[reducible] noncomputable def ec12990_3722_1_23 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_8 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_3722_1_24 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_8 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_3722_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec12990_3722_1_18

@[reducible] noncomputable def ec12990_3722_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429428010254336000) ec12990_3722_1_19

@[reducible] noncomputable def ec12990_3722_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_3722_1_14

@[reducible] noncomputable def ec12990_3722_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) ec12990_3722_1_15

@[reducible] noncomputable def ec12990_3722_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) ec12990_3722_1_17

@[reducible] noncomputable def ec12990_3722_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66650212) ec12990_3722_1_21

@[reducible] noncomputable def ec12990_3722_1_36 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_23 e)

@[reducible] noncomputable def ec12990_3722_1_38 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_24 e)

@[reducible] noncomputable def ec12990_3722_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) ec12990_3722_1_29

@[reducible] noncomputable def ec12990_3722_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384000) (ec12990_3722_1_36 e)

@[reducible] noncomputable def ec12990_3722_1_68 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec12990_3722_1_71 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148))

@[reducible] noncomputable def ec12990_3722_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456852))

@[reducible] noncomputable def ec12990_3722_1_84 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429428010254336000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429428010254336000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429428010254336000) (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 429428010254336000))

@[reducible] noncomputable def ec12990_3722_1_121 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_88 (ec12990_3722_1_23 e) ec12990_3722_1_16

@[reducible] noncomputable def ec12990_3722_1_123 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_88 (ec12990_3722_1_24 e) ec12990_3722_1_16

@[reducible] noncomputable def ec12990_3722_1_127 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_3722_1_123 e)

@[reducible] noncomputable def ec12990_3722_1_128 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429428010254336000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429428010254336000) ec12990_3722_1_9) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429428010254336000) ec12990_3722_1_9 (ec12990_3722_1_36 e) ec12990_3722_1_84

@[reducible] noncomputable def ec12990_3722_1_135 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_123 e)

@[reducible] noncomputable def ec12990_3722_1_137 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_121 e)

@[reducible] noncomputable def ec12990_3722_1_139 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_127 e)

@[reducible] noncomputable def ec12990_3722_1_142 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384) (ec12990_3722_1_137 e)

@[reducible] noncomputable def ec12990_3722_1_149 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1245284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1245284) (nat_lit 1) (ec12990_3722_1_137 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1245284))

@[reducible] noncomputable def ec12990_3722_1_151 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66650212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66650212) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66650212) (nat_lit 1) (ec12990_3722_1_137 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 66650212))

@[reducible] noncomputable def ec12990_3722_1_153 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)

@[reducible] noncomputable def ec12990_3722_1_155 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_153 e)

@[reducible] noncomputable def ec12990_3722_1_156 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384) (ec12990_3722_1_155 e)

@[reducible] noncomputable def ec12990_3722_1_159 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1245284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) ec12990_3722_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1245284) ec12990_3722_1_2 ec12990_3722_1_22 (ec12990_3722_1_149 e)

@[reducible] noncomputable def ec12990_3722_1_160 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66650212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66650212) ec12990_3722_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66650212) ec12990_3722_1_6 ec12990_3722_1_22 (ec12990_3722_1_151 e)

@[reducible] noncomputable def ec12990_3722_1_161 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_3722_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_3722_1_3 (ec12990_3722_1_135 e) ec12990_3722_1_68

@[reducible] noncomputable def ec12990_3722_1_162 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec12990_3722_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) ec12990_3722_1_10 (ec12990_3722_1_135 e) ec12990_3722_1_71

@[reducible] noncomputable def ec12990_3722_1_166 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) ec12990_3722_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) ec12990_3722_1_0 (ec12990_3722_1_153 e) ec12990_3722_1_74

@[reducible] noncomputable def ec12990_3722_1_167 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1245284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) ec12990_3722_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1245284) ec12990_3722_1_17 (ec12990_3722_1_20 e) (ec12990_3722_1_159 e)

@[reducible] noncomputable def ec12990_3722_1_169 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66650212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66650212) ec12990_3722_1_21) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66650212) ec12990_3722_1_21 (ec12990_3722_1_36 e) (ec12990_3722_1_160 e)

@[reducible] noncomputable def ec12990_3722_1_170 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_3722_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_3722_1_14 (ec12990_3722_1_38 e) (ec12990_3722_1_161 e)

@[reducible] noncomputable def ec12990_3722_1_171 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429428010254336000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429428010254336000) ec12990_3722_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429428010254336000) ec12990_3722_1_19 (ec12990_3722_1_139 e) (ec12990_3722_1_128 e)

@[reducible] noncomputable def ec12990_3722_1_174 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e)

@[reducible] noncomputable def ec12990_3722_1_175 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e)

@[reducible] noncomputable def ec12990_3722_1_187 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)

@[reducible] noncomputable def ec12990_3722_1_194 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec12990_3722_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) ec12990_3722_1_18 (ec12990_3722_1_123 e) (ec12990_3722_1_162 e)

@[reducible] noncomputable def ec12990_3722_1_196 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)

@[reducible] noncomputable def ec12990_3722_1_202 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) ec12990_3722_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) ec12990_3722_1_15 (ec12990_3722_1_155 e) (ec12990_3722_1_166 e)

@[reducible] noncomputable def ec12990_3722_1_204 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1245284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) ec12990_3722_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1245284) ec12990_3722_1_29 (ec12990_3722_1_155 e) (ec12990_3722_1_167 e)

@[reducible] noncomputable def ec12990_3722_1_205 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)

@[reducible] noncomputable def ec12990_3722_1_215 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e)

@[reducible] noncomputable def ec12990_3847_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) (nat_lit 1)

@[reducible] noncomputable def ec12990_3847_1_6 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_3847_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec12990_3847_1_14 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_6 e)

@[reducible] noncomputable def ec12990_3847_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_1

@[reducible] noncomputable def ec12990_3847_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec12990_3847_1_7

@[reducible] noncomputable def ec12990_3847_1_19 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_4 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_3847_1_21 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_4 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_3847_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_16

@[reducible] noncomputable def ec12990_3847_1_28 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_19 e)

@[reducible] noncomputable def ec12990_3847_1_30 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_21 e)

@[reducible] noncomputable def ec12990_3847_1_35 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) (nat_lit 1) ec12990_3847_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1336554160686000))

@[reducible] noncomputable def ec12990_3847_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_27

@[reducible] noncomputable def ec12990_3847_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_36

@[reducible] noncomputable def ec12990_3847_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_39

@[reducible] noncomputable def ec12990_3847_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_41

@[reducible] noncomputable def ec12990_3847_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_42

@[reducible] noncomputable def ec12990_3847_1_47 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_40 (ec12990_3847_1_19 e)

@[reducible] noncomputable def ec12990_3847_1_48 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_40 (ec12990_3847_1_21 e)

@[reducible] noncomputable def ec12990_3847_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_46

@[reducible] noncomputable def ec12990_3847_1_53 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_1 ec12990_3847_1_22 ec12990_3847_1_35

@[reducible] noncomputable def ec12990_3847_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_51

@[reducible] noncomputable def ec12990_3847_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_56

@[reducible] noncomputable def ec12990_3847_1_61 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_48 e ec12990_3847_1_18

@[reducible] noncomputable def ec12990_3847_1_62 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_47 e ec12990_3847_1_13

@[reducible] noncomputable def ec12990_3847_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_48 e ec12990_3847_1_15

@[reducible] noncomputable def ec12990_3847_1_64 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_47 e ec12990_3847_1_18

@[reducible] noncomputable def ec12990_3847_1_66 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_3847_1_64 e)

@[reducible] noncomputable def ec12990_3847_1_68 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_63 e)

@[reducible] noncomputable def ec12990_3847_1_69 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_62 e)

@[reducible] noncomputable def ec12990_3847_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_60

@[reducible] noncomputable def ec12990_3847_1_71 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_61 e)

@[reducible] noncomputable def ec12990_3847_1_72 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_64 e)

@[reducible] noncomputable def ec12990_3847_1_73 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_66 e)

@[reducible] noncomputable def ec12990_3847_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_70

@[reducible] noncomputable def ec12990_3847_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_74

@[reducible] noncomputable def ec12990_3847_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_77

@[reducible] noncomputable def ec12990_3847_1_81 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_16 ec12990_3847_1_10 ec12990_3847_1_53

@[reducible] noncomputable def ec12990_3847_1_82 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_24 (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)

@[reducible] noncomputable def ec12990_3847_1_83 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_24 (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)

@[reducible] noncomputable def ec12990_3847_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_80

@[reducible] noncomputable def ec12990_3847_1_85 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_83 e)

@[reducible] noncomputable def ec12990_3847_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_84

@[reducible] noncomputable def ec12990_3847_1_87 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_82 e)

@[reducible] noncomputable def ec12990_3847_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_86

@[reducible] noncomputable def ec12990_3847_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_88

@[reducible] noncomputable def ec12990_3847_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_89

@[reducible] noncomputable def ec12990_3847_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_27 ec12990_3847_1_11 ec12990_3847_1_81

@[reducible] noncomputable def ec12990_3847_1_122 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec12990_3847_1_83 e) ec12990_3847_1_50

@[reducible] noncomputable def ec12990_3847_1_123 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_24 (ec12990_3847_1_83 e) ec12990_3847_1_59

@[reducible] noncomputable def ec12990_3847_1_124 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_24 (ec12990_3847_1_62 e) (ec12990_3847_1_82 e)

@[reducible] noncomputable def ec12990_3847_1_127 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_123 e)

@[reducible] noncomputable def ec12990_3847_1_130 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_124 e)

@[reducible] noncomputable def ec12990_3847_1_132 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec12990_3847_1_123 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec12990_3847_1_145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_36 ec12990_3847_1_57 ec12990_3847_1_95

@[reducible] noncomputable def ec12990_3847_1_163 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec12990_3847_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec12990_3847_1_7 (ec12990_3847_1_83 e) (ec12990_3847_1_132 e)

@[reducible] noncomputable def ec12990_3847_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_39 ec12990_3847_1_58 ec12990_3847_1_145

@[reducible] noncomputable def ec12990_3847_1_172 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)

@[reducible] noncomputable def ec12990_3847_1_190 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_41 ec12990_3847_1_49 ec12990_3847_1_167

@[reducible] noncomputable def ec12990_3847_1_200 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_42 (ec12990_3847_1_73 e) ec12990_3847_1_190

@[reducible] noncomputable def ec12990_3847_1_211 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_46 (ec12990_3847_1_64 e) (ec12990_3847_1_200 e)

@[reducible] noncomputable def ec12990_3847_1_215 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_51) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_51 (ec12990_3847_1_130 e) (ec12990_3847_1_211 e)

@[reducible] noncomputable def ec12990_3847_1_220 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_56 (ec12990_3847_1_69 e) (ec12990_3847_1_215 e)

@[reducible] noncomputable def ec12990_3847_1_224 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_60 (ec12990_3847_1_87 e) (ec12990_3847_1_220 e)

@[reducible] noncomputable def ec12990_3847_1_226 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_70 (ec12990_3847_1_72 e) (ec12990_3847_1_224 e)

@[reducible] noncomputable def ec12990_3847_1_228 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_74) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_74 (ec12990_3847_1_28 e) (ec12990_3847_1_226 e)

@[reducible] noncomputable def ec12990_3847_1_231 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_77 (ec12990_3847_1_85 e) (ec12990_3847_1_228 e)

@[reducible] noncomputable def ec12990_3847_1_233 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_80 (ec12990_3847_1_71 e) (ec12990_3847_1_231 e)

@[reducible] noncomputable def ec12990_3847_1_234 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_84) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_84 (ec12990_3847_1_14 e) (ec12990_3847_1_233 e)

@[reducible] noncomputable def ec12990_3847_1_236 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_86) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_86 (ec12990_3847_1_68 e) (ec12990_3847_1_234 e)

@[reducible] noncomputable def ec12990_3847_1_237 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_88) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_88 (ec12990_3847_1_30 e) (ec12990_3847_1_236 e)

@[reducible] noncomputable def ec12990_3847_1_238 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) ec12990_3847_1_89) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) ec12990_3847_1_89 (ec12990_3847_1_127 e) (ec12990_3847_1_237 e)

@[reducible] noncomputable def ec12990_3847_1_239 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)

end Demo

variable {z : e.SampleData}

/-! ## Amplification -/

variable {F U : ℝ}

@[reducible] noncomputable def ec12990_5829_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec12990_5829_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) (nat_lit 1)

@[reducible] noncomputable def ec12990_5829_1_4 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_5829_1_5 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_5829_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec12990_5829_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec12990_5829_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) (nat_lit 1)

@[reducible] noncomputable def ec12990_5829_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec12990_5829_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_13

@[reducible] noncomputable def ec12990_5829_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_5829_1_15

@[reducible] noncomputable def ec12990_5829_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_5829_1_9

@[reducible] noncomputable def ec12990_5829_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_2

@[reducible] noncomputable def ec12990_5829_1_29 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_5829_1_5 e)

@[reducible] noncomputable def ec12990_5829_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_5829_1_12

@[reducible] noncomputable def ec12990_5829_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec12990_5829_1_0

@[reducible] noncomputable def ec12990_5829_1_35 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_5829_1_8 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_5829_1_36 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_5829_1_8 (ec12990_5829_1_4 e)

@[reducible] noncomputable def ec12990_5829_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_24

@[reducible] noncomputable def ec12990_5829_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_5829_1_31

@[reducible] noncomputable def ec12990_5829_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_5829_1_25

@[reducible] noncomputable def ec12990_5829_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_28

@[reducible] noncomputable def ec12990_5829_1_57 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_5829_1_36 e)

@[reducible] noncomputable def ec12990_5829_1_58 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_5829_1_35 e)

@[reducible] noncomputable def ec12990_5829_1_60 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_5829_1_8 (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))

@[reducible] noncomputable def ec12990_5829_1_62 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_5829_1_35 e)

@[reducible] noncomputable def ec12990_5829_1_66 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.log (ec12990_5829_1_60 e)

@[reducible] noncomputable def ec12990_5829_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_42

@[reducible] noncomputable def ec12990_5829_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_5829_1_47

@[reducible] noncomputable def ec12990_5829_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_49

@[reducible] noncomputable def ec12990_5829_1_78 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_5829_1_60 e)

@[reducible] noncomputable def ec12990_5829_1_80 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec12990_5829_1_57 e)

@[reducible] noncomputable def ec12990_5829_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec12990_5829_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec12990_5829_1_85 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec12990_5829_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec12990_5829_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec12990_5829_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec12990_5829_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) (nat_lit 1) ec12990_5829_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 826905260616406357375938780))

@[reducible] noncomputable def ec12990_5829_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_77

@[reducible] noncomputable def ec12990_5829_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_70

@[reducible] noncomputable def ec12990_5829_1_93 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec12990_5829_1_35 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec12990_5829_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_91

@[reducible] noncomputable def ec12990_5829_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_92

@[reducible] noncomputable def ec12990_5829_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_101

@[reducible] noncomputable def ec12990_5829_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_98

@[reducible] noncomputable def ec12990_5829_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_5829_1_48 (ec12990_5829_1_35 e) (ec12990_5829_1_5 e)

@[reducible] noncomputable def ec12990_5829_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_107

@[reducible] noncomputable def ec12990_5829_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_109

@[reducible] noncomputable def ec12990_5829_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_118

@[reducible] noncomputable def ec12990_5829_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_130

@[reducible] noncomputable def ec12990_5829_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_139

@[reducible] noncomputable def ec12990_5829_1_147 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_5829_1_94 (ec12990_5829_1_36 e) ec12990_5829_1_32

@[reducible] noncomputable def ec12990_5829_1_148 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_5829_1_94 (ec12990_5829_1_35 e) ec12990_5829_1_26

@[reducible] noncomputable def ec12990_5829_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_5829_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_5829_1_15 ec12990_5829_1_59 ec12990_5829_1_87

@[reducible] noncomputable def ec12990_5829_1_155 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_5829_1_148 e)

@[reducible] noncomputable def ec12990_5829_1_159 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_5829_1_148 e)

@[reducible] noncomputable def ec12990_5829_1_161 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_5829_1_147 e)

@[reducible] noncomputable def ec12990_5829_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_142

@[reducible] noncomputable def ec12990_5829_1_164 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_5829_1_155 e)

@[reducible] noncomputable def ec12990_5829_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_163

@[reducible] noncomputable def ec12990_5829_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_169

@[reducible] noncomputable def ec12990_5829_1_178 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_5829_1_161 e) (ec12990_5829_1_29 e)

@[reducible] noncomputable def ec12990_5829_1_184 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461945200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461945200) (nat_lit 1) (ec12990_5829_1_164 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22136092888451461945200))

@[reducible] noncomputable def ec12990_5829_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_174

@[reducible] noncomputable def ec12990_5829_1_187 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_5829_1_48 (ec12990_5829_1_112 e) (ec12990_5829_1_66 e)

@[reducible] noncomputable def ec12990_5829_1_189 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_5829_1_44 ec12990_5829_1_131 (ec12990_5829_1_35 e)

@[reducible] noncomputable def ec12990_5829_1_191 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_5829_1_44 (ec12990_5829_1_147 e) (ec12990_5829_1_5 e)

@[reducible] noncomputable def ec12990_5829_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_186

@[reducible] noncomputable def ec12990_5829_1_194 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_5829_1_189 e)

@[reducible] noncomputable def ec12990_5829_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_193

@[reducible] noncomputable def ec12990_5829_1_199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_5829_1_191 e)

@[reducible] noncomputable def ec12990_5829_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_198

@[reducible] noncomputable def ec12990_5829_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_5829_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec12990_5829_1_9 ec12990_5829_1_137 ec12990_5829_1_85

@[reducible] noncomputable def ec12990_5829_1_202 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_13 ec12990_5829_1_137 ec12990_5829_1_88

@[reducible] noncomputable def ec12990_5829_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_200

@[reducible] noncomputable def ec12990_5829_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_203

@[reducible] noncomputable def ec12990_5829_1_205 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_5829_1_12) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_5829_1_12 (ec12990_5829_1_159 e) ec12990_5829_1_83

@[reducible] noncomputable def ec12990_5829_1_206 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461945200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461945200) ec12990_5829_1_2 ec12990_5829_1_38 (ec12990_5829_1_184 e)

@[reducible] noncomputable def ec12990_5829_1_207 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_5829_1_48 (ec12990_5829_1_187 e) (ec12990_5829_1_5 e)

@[reducible] noncomputable def ec12990_5829_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_204

@[reducible] noncomputable def ec12990_5829_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_5829_1_27 ec12990_5829_1_201

@[reducible] noncomputable def ec12990_5829_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_209

@[reducible] noncomputable def ec12990_5829_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_216

@[reducible] noncomputable def ec12990_5829_1_220 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec12990_5829_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec12990_5829_1_0 (ec12990_5829_1_189 e) (ec12990_5829_1_93 e)

@[reducible] noncomputable def ec12990_5829_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_218

@[reducible] noncomputable def ec12990_5829_1_222 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_24 (ec12990_5829_1_35 e) ec12990_5829_1_202

@[reducible] noncomputable def ec12990_5829_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_221

@[reducible] noncomputable def ec12990_5829_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_5829_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_5829_1_25 ec12990_5829_1_137 ec12990_5829_1_153

@[reducible] noncomputable def ec12990_5829_1_240 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec12990_5829_1_33 (ec12990_5829_1_220 e)

@[reducible] noncomputable def ec12990_5829_1_249 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_5829_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_5829_1_31 (ec12990_5829_1_62 e) (ec12990_5829_1_205 e)

@[reducible] noncomputable def ec12990_5829_1_255 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_5829_1_48 (ec12990_5829_1_207 e) (ec12990_5829_1_66 e)

@[reducible] noncomputable def ec12990_5829_1_259 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_5829_1_255 e)

@[reducible] noncomputable def ec12990_5829_1_265 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_42 (ec12990_5829_1_5 e) (ec12990_5829_1_222 e)

@[reducible] noncomputable def ec12990_5829_1_273 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_5829_1_45 (ec12990_5829_1_249 e)

@[reducible] noncomputable def ec12990_5829_1_283 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461945200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461945200) ec12990_5829_1_28 (ec12990_5829_1_148 e) (ec12990_5829_1_206 e)

@[reducible] noncomputable def ec12990_5829_1_295 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_70 (ec12990_5829_1_78 e) (ec12990_5829_1_265 e)

@[reducible] noncomputable def ec12990_5829_1_301 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_5829_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_5829_1_47 (ec12990_5829_1_159 e) ec12990_5829_1_226

@[reducible] noncomputable def ec12990_5829_1_322 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_5829_1_72 (ec12990_5829_1_301 e)

@[reducible] noncomputable def ec12990_5829_1_340 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461945200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_49) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461945200) ec12990_5829_1_49 (ec12990_5829_1_199 e) (ec12990_5829_1_283 e)

@[reducible] noncomputable def ec12990_5829_1_352 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_92) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_92 (ec12990_5829_1_189 e) (ec12990_5829_1_295 e)

@[reducible] noncomputable def ec12990_5829_1_363 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461945200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461945200) ec12990_5829_1_77 ec12990_5829_1_137 (ec12990_5829_1_340 e)

@[reducible] noncomputable def ec12990_5829_1_384 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_101 (ec12990_5829_1_191 e) (ec12990_5829_1_352 e)

@[reducible] noncomputable def ec12990_5829_1_389 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461945200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_91) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461945200) ec12990_5829_1_91 (ec12990_5829_1_161 e) (ec12990_5829_1_363 e)

@[reducible] noncomputable def ec12990_5829_1_392 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461945200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_98) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461945200) ec12990_5829_1_98 (ec12990_5829_1_29 e) (ec12990_5829_1_389 e)

@[reducible] noncomputable def ec12990_5829_1_399 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461945200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461945200) ec12990_5829_1_109) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461945200) ec12990_5829_1_109 (ec12990_5829_1_57 e) (ec12990_5829_1_392 e)

@[reducible] noncomputable def ec12990_5829_1_409 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461945200) ec12990_5829_1_121 (ec12990_5829_1_399 e)

@[reducible] noncomputable def ec12990_5829_1_418 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_107) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_107 (ec12990_5829_1_255 e) (ec12990_5829_1_384 e)

@[reducible] noncomputable def ec12990_5829_1_425 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_118) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_118 ec12990_5829_1_140 (ec12990_5829_1_418 e)

@[reducible] noncomputable def ec12990_5829_1_430 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_130) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_130 ec12990_5829_1_127 (ec12990_5829_1_425 e)

@[reducible] noncomputable def ec12990_5829_1_433 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_139) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_139 (ec12990_5829_1_164 e) (ec12990_5829_1_430 e)

@[reducible] noncomputable def ec12990_5829_1_438 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_142) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_142 (ec12990_5829_1_148 e) (ec12990_5829_1_433 e)

@[reducible] noncomputable def ec12990_5829_1_441 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_163 (ec12990_5829_1_199 e) (ec12990_5829_1_438 e)

@[reducible] noncomputable def ec12990_5829_1_446 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_169) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_169 (ec12990_5829_1_161 e) (ec12990_5829_1_441 e)

@[reducible] noncomputable def ec12990_5829_1_447 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_174) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_174 (ec12990_5829_1_29 e) (ec12990_5829_1_446 e)

@[reducible] noncomputable def ec12990_5829_1_450 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_186) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_186 (ec12990_5829_1_207 e) (ec12990_5829_1_447 e)

@[reducible] noncomputable def ec12990_5829_1_451 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_193) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_193 (ec12990_5829_1_62 e) (ec12990_5829_1_450 e)

@[reducible] noncomputable def ec12990_5829_1_454 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_198) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_198 (ec12990_5829_1_57 e) (ec12990_5829_1_451 e)

@[reducible] noncomputable def ec12990_5829_1_457 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_200) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_200 (ec12990_5829_1_187 e) (ec12990_5829_1_454 e)

@[reducible] noncomputable def ec12990_5829_1_458 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_203) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_203 (ec12990_5829_1_112 e) (ec12990_5829_1_457 e)

@[reducible] noncomputable def ec12990_5829_1_459 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_204) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_204 (ec12990_5829_1_194 e) (ec12990_5829_1_458 e)

@[reducible] noncomputable def ec12990_5829_1_461 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_209) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_209 (ec12990_5829_1_259 e) (ec12990_5829_1_459 e)

@[reducible] noncomputable def ec12990_5829_1_462 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_216) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_216 ec12990_5829_1_22 (ec12990_5829_1_461 e)

@[reducible] noncomputable def ec12990_5829_1_463 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_218) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_218 ec12990_5829_1_23 (ec12990_5829_1_462 e)

@[reducible] noncomputable def ec12990_5829_1_465 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 826905260616406357375938780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 826905260616406357375938780) ec12990_5829_1_221) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 826905260616406357375938780) ec12990_5829_1_221 ec12990_5829_1_20 (ec12990_5829_1_463 e)

@[reducible] noncomputable def ec12990_5829_1_470 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 826905260616406357375938780) ec12990_5829_1_224 (ec12990_5829_1_465 e)

@[reducible] noncomputable def ec12990_6413_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) (nat_lit 1)

@[reducible] noncomputable def ec12990_6413_1_4 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_6413_1_9 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6413_1_4 e)

@[reducible] noncomputable def ec12990_6413_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_2

@[reducible] noncomputable def ec12990_6413_1_12 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_6413_1_3 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_6413_1_14 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_6413_1_3 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_6413_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_10

@[reducible] noncomputable def ec12990_6413_1_17 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6413_1_14 e)

@[reducible] noncomputable def ec12990_6413_1_18 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6413_1_12 e)

@[reducible] noncomputable def ec12990_6413_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_15

@[reducible] noncomputable def ec12990_6413_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_19

@[reducible] noncomputable def ec12990_6413_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_20

@[reducible] noncomputable def ec12990_6413_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_22

@[reducible] noncomputable def ec12990_6413_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_23

@[reducible] noncomputable def ec12990_6413_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_25

@[reducible] noncomputable def ec12990_6413_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_26

@[reducible] noncomputable def ec12990_6413_1_32 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_6413_1_21 (ec12990_6413_1_12 e) ec12990_6413_1_8

@[reducible] noncomputable def ec12990_6413_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_30

@[reducible] noncomputable def ec12990_6413_1_34 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_6413_1_21 (ec12990_6413_1_14 e) ec12990_6413_1_11

@[reducible] noncomputable def ec12990_6413_1_36 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_6413_1_34 e)

@[reducible] noncomputable def ec12990_6413_1_40 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6413_1_34 e)

@[reducible] noncomputable def ec12990_6413_1_41 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6413_1_32 e)

@[reducible] noncomputable def ec12990_6413_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6413_1_36 e)

@[reducible] noncomputable def ec12990_6413_1_53 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) (nat_lit 1) (ec12990_6413_1_41 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 270010941572))

@[reducible] noncomputable def ec12990_6413_1_57 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_6413_1_32 e) (ec12990_6413_1_4 e)

@[reducible] noncomputable def ec12990_6413_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6413_1_57 e)

@[reducible] noncomputable def ec12990_6413_1_72 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_6413_1_2 ec12990_6413_1_13 (ec12990_6413_1_53 e)

@[reducible] noncomputable def ec12990_6413_1_77 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_6413_1_10 (ec12990_6413_1_9 e) (ec12990_6413_1_72 e)

@[reducible] noncomputable def ec12990_6413_1_93 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_6413_1_15 (ec12990_6413_1_40 e) (ec12990_6413_1_77 e)

@[reducible] noncomputable def ec12990_6413_1_96 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_6413_1_19 (ec12990_6413_1_17 e) (ec12990_6413_1_93 e)

@[reducible] noncomputable def ec12990_6413_1_101 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_6413_1_20 (ec12990_6413_1_18 e) (ec12990_6413_1_96 e)

@[reducible] noncomputable def ec12990_6413_1_104 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_6413_1_22 ec12990_6413_1_31 (ec12990_6413_1_101 e)

@[reducible] noncomputable def ec12990_6413_1_105 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_6413_1_23 ec12990_6413_1_27 (ec12990_6413_1_104 e)

@[reducible] noncomputable def ec12990_6413_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_6413_1_25 (ec12990_6413_1_44 e) (ec12990_6413_1_105 e)

@[reducible] noncomputable def ec12990_6413_1_110 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_6413_1_26 (ec12990_6413_1_34 e) (ec12990_6413_1_109 e)

@[reducible] noncomputable def ec12990_6413_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_6413_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_6413_1_30 (ec12990_6413_1_63 e) (ec12990_6413_1_110 e)

@[reducible] noncomputable def ec12990_6413_1_118 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 270010941572) ec12990_6413_1_33 (ec12990_6413_1_112 e)

@[reducible] noncomputable def ec12990_6584_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 102600) (nat_lit 1)

@[reducible] noncomputable def ec12990_6584_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 102600) ec12990_6584_1_3

@[reducible] noncomputable def ec12990_6584_1_8 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_6584_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 102600) ec12990_6584_1_4

@[reducible] noncomputable def ec12990_6584_1_10 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6584_1_8 e)

@[reducible] noncomputable def ec12990_6584_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 102600) ec12990_6584_1_9

@[reducible] noncomputable def ec12990_6584_1_12 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 102600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 102600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 102600) (nat_lit 1) ec12990_6584_1_6 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 102600))

@[reducible] noncomputable def ec12990_6584_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 102600) ec12990_6584_1_11

@[reducible] noncomputable def ec12990_6584_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 102600) ec12990_6584_1_13

@[reducible] noncomputable def ec12990_6584_1_34 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_6584_1_8 e) ec12990_6584_1_5

@[reducible] noncomputable def ec12990_6584_1_37 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6584_1_34 e)

@[reducible] noncomputable def ec12990_6584_1_43 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 102600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 102600) ec12990_6584_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 102600) ec12990_6584_1_3 ec12990_6584_1_33 ec12990_6584_1_12

@[reducible] noncomputable def ec12990_6584_1_52 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 102600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 102600) ec12990_6584_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 102600) ec12990_6584_1_4 ec12990_6584_1_26 ec12990_6584_1_43

@[reducible] noncomputable def ec12990_6584_1_56 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 102600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 102600) ec12990_6584_1_9) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 102600) ec12990_6584_1_9 (ec12990_6584_1_37 e) ec12990_6584_1_52

@[reducible] noncomputable def ec12990_6584_1_58 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 102600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 102600) ec12990_6584_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 102600) ec12990_6584_1_11 (ec12990_6584_1_10 e) (ec12990_6584_1_56 e)

@[reducible] noncomputable def ec12990_6584_1_59 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 102600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 102600) ec12990_6584_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (F : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 102600) ec12990_6584_1_13 (ec12990_6584_1_0 F) (ec12990_6584_1_58 e)

@[reducible] noncomputable def ec12990_6584_1_62 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (F : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 102600) ec12990_6584_1_14 (ec12990_6584_1_59 e F)

@[reducible] noncomputable def ec12990_6844_1_3 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Mobile.Layout.gas e U

@[reducible] noncomputable def ec12990_6844_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec12990_6844_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) (nat_lit 1)

@[reducible] noncomputable def ec12990_6844_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) (nat_lit 1)

@[reducible] noncomputable def ec12990_6844_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec12990_6844_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec12990_6844_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec12990_6844_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_6844_1_14

@[reducible] noncomputable def ec12990_6844_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_6844_1_11

@[reducible] noncomputable def ec12990_6844_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_6844_1_5

@[reducible] noncomputable def ec12990_6844_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_6844_1_13

@[reducible] noncomputable def ec12990_6844_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_6

@[reducible] noncomputable def ec12990_6844_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_10

@[reducible] noncomputable def ec12990_6844_1_29 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_6844_1_0 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_6844_1_30 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_6844_1_0 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_6844_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_6844_1_18

@[reducible] noncomputable def ec12990_6844_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_25

@[reducible] noncomputable def ec12990_6844_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_23

@[reducible] noncomputable def ec12990_6844_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_6844_1_19

@[reducible] noncomputable def ec12990_6844_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_6844_1_20

@[reducible] noncomputable def ec12990_6844_1_41 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6844_1_29 e)

@[reducible] noncomputable def ec12990_6844_1_45 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6844_1_30 e)

@[reducible] noncomputable def ec12990_6844_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_6844_1_40

@[reducible] noncomputable def ec12990_6844_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_6844_1_33

@[reducible] noncomputable def ec12990_6844_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_35

@[reducible] noncomputable def ec12990_6844_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_36

@[reducible] noncomputable def ec12990_6844_1_65 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_6844_1_45 e)

@[reducible] noncomputable def ec12990_6844_1_66 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec12990_6844_1_41 e)

@[reducible] noncomputable def ec12990_6844_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_6844_1_56

@[reducible] noncomputable def ec12990_6844_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_59

@[reducible] noncomputable def ec12990_6844_1_72 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec12990_6844_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec12990_6844_1_73 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec12990_6844_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec12990_6844_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec12990_6844_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec12990_6844_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_60

@[reducible] noncomputable def ec12990_6844_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_79

@[reducible] noncomputable def ec12990_6844_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_71

@[reducible] noncomputable def ec12990_6844_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_83

@[reducible] noncomputable def ec12990_6844_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_86

@[reducible] noncomputable def ec12990_6844_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_100

@[reducible] noncomputable def ec12990_6844_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_97

@[reducible] noncomputable def ec12990_6844_1_116 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_6844_1_81 (ec12990_6844_1_30 e)

@[reducible] noncomputable def ec12990_6844_1_118 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_6844_1_81 (ec12990_6844_1_29 e)

@[reducible] noncomputable def ec12990_6844_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_112

@[reducible] noncomputable def ec12990_6844_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_108

@[reducible] noncomputable def ec12990_6844_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_119

@[reducible] noncomputable def ec12990_6844_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_121

@[reducible] noncomputable def ec12990_6844_1_136 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_6844_1_116 e ec12990_6844_1_24

@[reducible] noncomputable def ec12990_6844_1_137 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_6844_1_118 e ec12990_6844_1_27

@[reducible] noncomputable def ec12990_6844_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_130

@[reducible] noncomputable def ec12990_6844_1_140 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_6844_1_118 e ec12990_6844_1_26

@[reducible] noncomputable def ec12990_6844_1_144 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_6844_1_116 e ec12990_6844_1_17

@[reducible] noncomputable def ec12990_6844_1_146 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_6844_1_144 e)

@[reducible] noncomputable def ec12990_6844_1_147 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_6844_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_6844_1_14 ec12990_6844_1_42 ec12990_6844_1_73

@[reducible] noncomputable def ec12990_6844_1_155 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6844_1_144 e)

@[reducible] noncomputable def ec12990_6844_1_156 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6844_1_136 e)

@[reducible] noncomputable def ec12990_6844_1_157 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6844_1_140 e)

@[reducible] noncomputable def ec12990_6844_1_161 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6844_1_137 e)

@[reducible] noncomputable def ec12990_6844_1_162 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6844_1_146 e)

@[reducible] noncomputable def ec12990_6844_1_174 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412986400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412986400) (nat_lit 1) (ec12990_6844_1_144 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412986400))

@[reducible] noncomputable def ec12990_6844_1_175 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131064553691690524999680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131064553691690524999680) (nat_lit 1) (ec12990_6844_1_144 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193428131064553691690524999680))

@[reducible] noncomputable def ec12990_6844_1_181 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_6844_1_157 e) (ec12990_6844_1_9 U)

@[reducible] noncomputable def ec12990_6844_1_190 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_38 (ec12990_6844_1_140 e) U

@[reducible] noncomputable def ec12990_6844_1_194 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_38 (ec12990_6844_1_137 e) U

@[reducible] noncomputable def ec12990_6844_1_195 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_38 (ec12990_6844_1_136 e) U

@[reducible] noncomputable def ec12990_6844_1_199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_6844_1_190 e U)

@[reducible] noncomputable def ec12990_6844_1_200 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6844_1_194 e U)

@[reducible] noncomputable def ec12990_6844_1_204 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6844_1_190 e U)

@[reducible] noncomputable def ec12990_6844_1_206 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_6844_1_195 e U)

@[reducible] noncomputable def ec12990_6844_1_215 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec12990_6844_1_190 e U) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec12990_6844_1_216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_6844_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec12990_6844_1_13 ec12990_6844_1_129 ec12990_6844_1_78

@[reducible] noncomputable def ec12990_6844_1_227 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131064553691690524999680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131064553691690524999680) ec12990_6844_1_10 ec12990_6844_1_32 (ec12990_6844_1_175 e)

@[reducible] noncomputable def ec12990_6844_1_229 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412986400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412986400) ec12990_6844_1_6 ec12990_6844_1_32 (ec12990_6844_1_174 e)

@[reducible] noncomputable def ec12990_6844_1_234 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec12990_6844_1_190 e U) (ec12990_6844_1_3 e U)

@[reducible] noncomputable def ec12990_6844_1_237 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_6844_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_6844_1_11 (ec12990_6844_1_155 e) ec12990_6844_1_72

@[reducible] noncomputable def ec12990_6844_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_6844_1_22 ec12990_6844_1_216

@[reducible] noncomputable def ec12990_6844_1_246 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_6844_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec12990_6844_1_5 (ec12990_6844_1_3 e U) (ec12990_6844_1_215 e U)

@[reducible] noncomputable def ec12990_6844_1_254 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_6844_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_6844_1_18 ec12990_6844_1_129 ec12990_6844_1_147

@[reducible] noncomputable def ec12990_6844_1_260 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_6844_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_6844_1_19 (ec12990_6844_1_45 e) (ec12990_6844_1_237 e)

@[reducible] noncomputable def ec12990_6844_1_261 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_6844_1_204 e U) ec12990_6844_1_143

@[reducible] noncomputable def ec12990_6844_1_270 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_6844_1_37 (ec12990_6844_1_260 e)

@[reducible] noncomputable def ec12990_6844_1_275 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412986400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412986400) ec12990_6844_1_23 ec12990_6844_1_129 (ec12990_6844_1_229 e)

@[reducible] noncomputable def ec12990_6844_1_292 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412986400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412986400) ec12990_6844_1_36 (ec12990_6844_1_9 U) (ec12990_6844_1_275 e)

@[reducible] noncomputable def ec12990_6844_1_293 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131064553691690524999680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131064553691690524999680) ec12990_6844_1_25 (ec12990_6844_1_206 e U) (ec12990_6844_1_227 e)

@[reducible] noncomputable def ec12990_6844_1_296 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_6844_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec12990_6844_1_20 (ec12990_6844_1_195 e U) (ec12990_6844_1_246 e U)

@[reducible] noncomputable def ec12990_6844_1_299 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_6844_1_33) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_6844_1_33 (ec12990_6844_1_155 e) ec12990_6844_1_254

@[reducible] noncomputable def ec12990_6844_1_310 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_6844_1_57 (ec12990_6844_1_299 e)

@[reducible] noncomputable def ec12990_6844_1_323 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131064553691690524999680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_35) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131064553691690524999680) ec12990_6844_1_35 (ec12990_6844_1_156 e) (ec12990_6844_1_293 e U)

@[reducible] noncomputable def ec12990_6844_1_328 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_6844_1_40) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec12990_6844_1_40 (ec12990_6844_1_194 e U) (ec12990_6844_1_296 e U)

@[reducible] noncomputable def ec12990_6844_1_330 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412986400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412986400) ec12990_6844_1_60 (ec12990_6844_1_200 e U) (ec12990_6844_1_292 e U)

@[reducible] noncomputable def ec12990_6844_1_331 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131064553691690524999680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131064553691690524999680) ec12990_6844_1_59 (ec12990_6844_1_9 U) (ec12990_6844_1_323 e U)

@[reducible] noncomputable def ec12990_6844_1_335 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412986400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412986400) ec12990_6844_1_79 (ec12990_6844_1_161 e) (ec12990_6844_1_330 e U)

@[reducible] noncomputable def ec12990_6844_1_338 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131064553691690524999680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_71) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131064553691690524999680) ec12990_6844_1_71 (ec12990_6844_1_155 e) (ec12990_6844_1_331 e U)

@[reducible] noncomputable def ec12990_6844_1_339 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_6844_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec12990_6844_1_56 (ec12990_6844_1_234 e U) (ec12990_6844_1_328 e U)

@[reducible] noncomputable def ec12990_6844_1_342 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412986400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412986400) ec12990_6844_1_83 (ec12990_6844_1_41 e) (ec12990_6844_1_335 e U)

@[reducible] noncomputable def ec12990_6844_1_346 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec12990_6844_1_69 (ec12990_6844_1_339 e U)

@[reducible] noncomputable def ec12990_6844_1_349 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131064553691690524999680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_86) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131064553691690524999680) ec12990_6844_1_86 (ec12990_6844_1_45 e) (ec12990_6844_1_338 e U)

@[reducible] noncomputable def ec12990_6844_1_352 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131064553691690524999680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_100) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131064553691690524999680) ec12990_6844_1_100 (ec12990_6844_1_41 e) (ec12990_6844_1_349 e U)

@[reducible] noncomputable def ec12990_6844_1_355 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412986400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_97) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412986400) ec12990_6844_1_97 (ec12990_6844_1_204 e U) (ec12990_6844_1_342 e U)

@[reducible] noncomputable def ec12990_6844_1_357 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131064553691690524999680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131064553691690524999680) ec12990_6844_1_108 (ec12990_6844_1_204 e U) (ec12990_6844_1_352 e U)

@[reducible] noncomputable def ec12990_6844_1_360 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412986400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_112) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412986400) ec12990_6844_1_112 (ec12990_6844_1_157 e) (ec12990_6844_1_355 e U)

@[reducible] noncomputable def ec12990_6844_1_363 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131064553691690524999680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_121) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131064553691690524999680) ec12990_6844_1_121 (ec12990_6844_1_157 e) (ec12990_6844_1_357 e U)

@[reducible] noncomputable def ec12990_6844_1_364 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412986400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412986400) ec12990_6844_1_119) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412986400) ec12990_6844_1_119 (ec12990_6844_1_162 e) (ec12990_6844_1_360 e U)

@[reducible] noncomputable def ec12990_6844_1_368 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412986400) ec12990_6844_1_127 (ec12990_6844_1_364 e U)

@[reducible] noncomputable def ec12990_6844_1_379 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131064553691690524999680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131064553691690524999680) ec12990_6844_1_130) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131064553691690524999680) ec12990_6844_1_130 (ec12990_6844_1_162 e) (ec12990_6844_1_363 e U)

@[reducible] noncomputable def ec12990_6844_1_384 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131064553691690524999680) ec12990_6844_1_139 (ec12990_6844_1_379 e U)

@[reducible] noncomputable def ec12990_6844_1_485 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_190 e U

@[reducible] noncomputable def ec12990_6844_1_486 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_346 e U

@[reducible] noncomputable def ec12990_6844_1_488 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_206 e U

@[reducible] noncomputable def ec12990_6844_1_489 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_194 e U

@[reducible] noncomputable def ec12990_6844_1_491 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_234 e U

@[reducible] noncomputable def ec12990_6844_1_492 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_6844_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_246 e U

@[reducible] noncomputable def ec12990_6844_1_498 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_215 e U

@[reducible] noncomputable def ec12990_6844_1_500 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_199 e U

@[reducible] noncomputable def ec12990_6844_1_503 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_3 e U

@[reducible] noncomputable def ec12990_6844_1_504 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_195 e U

@[reducible] noncomputable def ec12990_6844_1_507 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_6844_1_40) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_328 e U

@[reducible] noncomputable def ec12990_6844_1_511 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_204 e U

@[reducible] noncomputable def ec12990_6844_1_514 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_6844_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_6844_1_296 e U

@[reducible] noncomputable def ec12990_7183_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) (nat_lit 1)

@[reducible] noncomputable def ec12990_7183_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) ec12990_7183_1_2

@[reducible] noncomputable def ec12990_7183_1_9 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_7183_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) ec12990_7183_1_6

@[reducible] noncomputable def ec12990_7183_1_12 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7183_1_9 e)

@[reducible] noncomputable def ec12990_7183_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) ec12990_7183_1_10

@[reducible] noncomputable def ec12990_7183_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) ec12990_7183_1_13

@[reducible] noncomputable def ec12990_7183_1_15 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82612) (nat_lit 1) ec12990_7183_1_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 82612))

@[reducible] noncomputable def ec12990_7183_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) ec12990_7183_1_14

@[reducible] noncomputable def ec12990_7183_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) ec12990_7183_1_16

@[reducible] noncomputable def ec12990_7183_1_23 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_7183_1_9 e)

@[reducible] noncomputable def ec12990_7183_1_37 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7183_1_23 e ec12990_7183_1_5

@[reducible] noncomputable def ec12990_7183_1_38 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7183_1_23 e ec12990_7183_1_4

@[reducible] noncomputable def ec12990_7183_1_41 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7183_1_37 e)

@[reducible] noncomputable def ec12990_7183_1_42 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7183_1_38 e)

@[reducible] noncomputable def ec12990_7183_1_50 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) ec12990_7183_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82612) ec12990_7183_1_2 ec12990_7183_1_35 ec12990_7183_1_15

@[reducible] noncomputable def ec12990_7183_1_61 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) ec12990_7183_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82612) ec12990_7183_1_6 ec12990_7183_1_27 ec12990_7183_1_50

@[reducible] noncomputable def ec12990_7183_1_65 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) ec12990_7183_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82612) ec12990_7183_1_10 (ec12990_7183_1_41 e) ec12990_7183_1_61

@[reducible] noncomputable def ec12990_7183_1_68 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) ec12990_7183_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82612) ec12990_7183_1_13 (ec12990_7183_1_12 e) (ec12990_7183_1_65 e)

@[reducible] noncomputable def ec12990_7183_1_69 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) ec12990_7183_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82612) ec12990_7183_1_14 (ec12990_7183_1_42 e) (ec12990_7183_1_68 e)

@[reducible] noncomputable def ec12990_7183_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82612) ec12990_7183_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (F : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82612) ec12990_7183_1_16 (ec12990_7183_1_1 F) (ec12990_7183_1_69 e)

@[reducible] noncomputable def ec12990_7183_1_74 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (F : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82612) ec12990_7183_1_17 (ec12990_7183_1_70 e F)

@[reducible] noncomputable def ec12990_7330_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec12990_7330_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001929744388) (nat_lit 1)

@[reducible] noncomputable def ec12990_7330_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4427218577690292388084) (nat_lit 1)

@[reducible] noncomputable def ec12990_7330_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) (nat_lit 1)

@[reducible] noncomputable def ec12990_7330_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec12990_7330_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001925287940) (nat_lit 1)

@[reducible] noncomputable def ec12990_7330_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec12990_7330_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec12990_7330_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_7330_1_2

@[reducible] noncomputable def ec12990_7330_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_7

@[reducible] noncomputable def ec12990_7330_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_7330_1_9

@[reducible] noncomputable def ec12990_7330_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001925287940) ec12990_7330_1_10

@[reducible] noncomputable def ec12990_7330_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_7330_1_13

@[reducible] noncomputable def ec12990_7330_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001929744388) ec12990_7330_1_3

@[reducible] noncomputable def ec12990_7330_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_7330_1_11

@[reducible] noncomputable def ec12990_7330_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4427218577690292388084) ec12990_7330_1_4

@[reducible] noncomputable def ec12990_7330_1_28 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7330_1_8 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_7330_1_34 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7330_1_8 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_7330_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001929744388) ec12990_7330_1_25

@[reducible] noncomputable def ec12990_7330_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_7330_1_17

@[reducible] noncomputable def ec12990_7330_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_7330_1_23

@[reducible] noncomputable def ec12990_7330_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_18

@[reducible] noncomputable def ec12990_7330_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4427218577690292388084) ec12990_7330_1_27

@[reducible] noncomputable def ec12990_7330_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_7330_1_26

@[reducible] noncomputable def ec12990_7330_1_54 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7330_1_28 e)

@[reducible] noncomputable def ec12990_7330_1_56 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Layout.dye e ec12990_7330_1_30

@[reducible] noncomputable def ec12990_7330_1_60 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7330_1_34 e)

@[reducible] noncomputable def ec12990_7330_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_7330_1_38

@[reducible] noncomputable def ec12990_7330_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_43

@[reducible] noncomputable def ec12990_7330_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_7330_1_40

@[reducible] noncomputable def ec12990_7330_1_84 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec12990_7330_1_60 e)

@[reducible] noncomputable def ec12990_7330_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec12990_7330_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec12990_7330_1_89 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001925287940) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001925287940) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001925287940) (nat_lit 1) ec12990_7330_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290142196707511001925287940))

@[reducible] noncomputable def ec12990_7330_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec12990_7330_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec12990_7330_1_93 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4427218577690292388084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4427218577690292388084) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4427218577690292388084) (nat_lit 1) ec12990_7330_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4427218577690292388084))

@[reducible] noncomputable def ec12990_7330_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412978400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412978400) (nat_lit 1) ec12990_7330_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412978400))

@[reducible] noncomputable def ec12990_7330_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec12990_7330_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec12990_7330_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_7330_1_70

@[reducible] noncomputable def ec12990_7330_1_106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001929744388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001929744388) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001929744388) (nat_lit 1) ec12990_7330_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290142196707511001929744388))

@[reducible] noncomputable def ec12990_7330_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_71

@[reducible] noncomputable def ec12990_7330_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_107

@[reducible] noncomputable def ec12990_7330_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_118

@[reducible] noncomputable def ec12990_7330_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_133

@[reducible] noncomputable def ec12990_7330_1_147 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7330_1_111 (ec12990_7330_1_34 e)

@[reducible] noncomputable def ec12990_7330_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_143

@[reducible] noncomputable def ec12990_7330_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_150

@[reducible] noncomputable def ec12990_7330_1_164 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7330_1_147 e ec12990_7330_1_24

@[reducible] noncomputable def ec12990_7330_1_169 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7330_1_111 (ec12990_7330_1_28 e) ec12990_7330_1_19

@[reducible] noncomputable def ec12990_7330_1_170 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7330_1_147 e ec12990_7330_1_22

@[reducible] noncomputable def ec12990_7330_1_177 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_7330_1_169 e)

@[reducible] noncomputable def ec12990_7330_1_178 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4427218577690292388084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4427218577690292388084) ec12990_7330_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4427218577690292388084) ec12990_7330_1_4 (ec12990_7330_1_60 e) ec12990_7330_1_93

@[reducible] noncomputable def ec12990_7330_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_7330_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_7330_1_13 ec12990_7330_1_53 ec12990_7330_1_98

@[reducible] noncomputable def ec12990_7330_1_182 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7330_1_164 e)

@[reducible] noncomputable def ec12990_7330_1_183 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7330_1_169 e)

@[reducible] noncomputable def ec12990_7330_1_184 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7330_1_170 e)

@[reducible] noncomputable def ec12990_7330_1_191 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7330_1_177 e)

@[reducible] noncomputable def ec12990_7330_1_205 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7330_1_39 (ec12990_7330_1_170 e)

@[reducible] noncomputable def ec12990_7330_1_208 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7330_1_39 (ec12990_7330_1_164 e) U

@[reducible] noncomputable def ec12990_7330_1_212 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7330_1_205 e U

@[reducible] noncomputable def ec12990_7330_1_214 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_7330_1_212 e U)

@[reducible] noncomputable def ec12990_7330_1_217 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7330_1_212 e U)

@[reducible] noncomputable def ec12990_7330_1_219 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7330_1_208 e U)

@[reducible] noncomputable def ec12990_7330_1_229 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7330_1_205 e ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_230 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec12990_7330_1_212 e U) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec12990_7330_1_233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_7330_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec12990_7330_1_9 ec12990_7330_1_159 ec12990_7330_1_92

@[reducible] noncomputable def ec12990_7330_1_236 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001925287940) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001925287940) ec12990_7330_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001925287940) ec12990_7330_1_10 (ec12990_7330_1_170 e) ec12990_7330_1_89

@[reducible] noncomputable def ec12990_7330_1_238 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001929744388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001929744388) ec12990_7330_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001929744388) ec12990_7330_1_3 (ec12990_7330_1_170 e) ec12990_7330_1_106

@[reducible] noncomputable def ec12990_7330_1_240 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_7330_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_7330_1_11 (ec12990_7330_1_183 e) ec12990_7330_1_87

@[reducible] noncomputable def ec12990_7330_1_243 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_7330_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec12990_7330_1_2 U (ec12990_7330_1_230 e U)

@[reducible] noncomputable def ec12990_7330_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_7330_1_20 ec12990_7330_1_233

@[reducible] noncomputable def ec12990_7330_1_245 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7330_1_64 U (ec12990_7330_1_229 e)

@[reducible] noncomputable def ec12990_7330_1_252 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001925287940) ec12990_7330_1_21 (ec12990_7330_1_236 e)

@[reducible] noncomputable def ec12990_7330_1_253 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec12990_7330_1_212 e U) (ec12990_7330_1_56 e)

@[reducible] noncomputable def ec12990_7330_1_257 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412978400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412978400) ec12990_7330_1_7 (ec12990_7330_1_219 e U) ec12990_7330_1_97

@[reducible] noncomputable def ec12990_7330_1_259 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_7330_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_7330_1_23 ec12990_7330_1_159 ec12990_7330_1_179

@[reducible] noncomputable def ec12990_7330_1_262 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_7330_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_7330_1_26 (ec12990_7330_1_54 e) (ec12990_7330_1_240 e)

@[reducible] noncomputable def ec12990_7330_1_263 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4427218577690292388084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4427218577690292388084) ec12990_7330_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4427218577690292388084) ec12990_7330_1_27 (ec12990_7330_1_184 e) (ec12990_7330_1_178 e)

@[reducible] noncomputable def ec12990_7330_1_264 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_7330_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec12990_7330_1_17 (ec12990_7330_1_56 e) (ec12990_7330_1_243 e U)

@[reducible] noncomputable def ec12990_7330_1_265 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_7330_1_217 e U) ec12990_7330_1_167

@[reducible] noncomputable def ec12990_7330_1_276 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_7330_1_46 (ec12990_7330_1_262 e)

@[reducible] noncomputable def ec12990_7330_1_281 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4427218577690292388084) ec12990_7330_1_45 (ec12990_7330_1_263 e)

@[reducible] noncomputable def ec12990_7330_1_288 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001929744388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001929744388) ec12990_7330_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001929744388) ec12990_7330_1_25 (ec12990_7330_1_184 e) (ec12990_7330_1_238 e)

@[reducible] noncomputable def ec12990_7330_1_297 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001929744388) ec12990_7330_1_36 (ec12990_7330_1_288 e)

@[reducible] noncomputable def ec12990_7330_1_300 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412978400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412978400) ec12990_7330_1_18 (ec12990_7330_1_182 e) (ec12990_7330_1_257 e U)

@[reducible] noncomputable def ec12990_7330_1_304 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_7330_1_40) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_7330_1_40 (ec12990_7330_1_183 e) ec12990_7330_1_259

@[reducible] noncomputable def ec12990_7330_1_308 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412978400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_43) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412978400) ec12990_7330_1_43 (ec12990_7330_1_6 U) (ec12990_7330_1_300 e U)

@[reducible] noncomputable def ec12990_7330_1_310 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_7330_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec12990_7330_1_38 (ec12990_7330_1_208 e U) (ec12990_7330_1_264 e U)

@[reducible] noncomputable def ec12990_7330_1_313 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_7330_1_82 (ec12990_7330_1_304 e)

@[reducible] noncomputable def ec12990_7330_1_326 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412978400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_71) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412978400) ec12990_7330_1_71 ec12990_7330_1_159 (ec12990_7330_1_308 e U)

@[reducible] noncomputable def ec12990_7330_1_329 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412978400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_107) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412978400) ec12990_7330_1_107 (ec12990_7330_1_60 e) (ec12990_7330_1_326 e U)

@[reducible] noncomputable def ec12990_7330_1_332 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_7330_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec12990_7330_1_70 (ec12990_7330_1_253 e U) (ec12990_7330_1_310 e U)

@[reducible] noncomputable def ec12990_7330_1_333 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec12990_7330_1_105 (ec12990_7330_1_332 e U)

@[reducible] noncomputable def ec12990_7330_1_345 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412978400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_118) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412978400) ec12990_7330_1_118 (ec12990_7330_1_217 e U) (ec12990_7330_1_329 e U)

@[reducible] noncomputable def ec12990_7330_1_347 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412978400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_133) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412978400) ec12990_7330_1_133 (ec12990_7330_1_184 e) (ec12990_7330_1_345 e U)

@[reducible] noncomputable def ec12990_7330_1_352 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412978400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_143) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412978400) ec12990_7330_1_143 (ec12990_7330_1_191 e) (ec12990_7330_1_347 e U)

@[reducible] noncomputable def ec12990_7330_1_354 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412978400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412978400) ec12990_7330_1_150) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412978400) ec12990_7330_1_150 (ec12990_7330_1_169 e) (ec12990_7330_1_352 e U)

@[reducible] noncomputable def ec12990_7330_1_357 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412978400) ec12990_7330_1_158 (ec12990_7330_1_354 e U)

@[reducible] noncomputable def ec12990_7330_1_449 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7330_1_208 e U

@[reducible] noncomputable def ec12990_7330_1_450 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7330_1_333 e U

@[reducible] noncomputable def ec12990_7330_1_453 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7330_1_230 e U

@[reducible] noncomputable def ec12990_7330_1_456 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_7330_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7330_1_310 e U

@[reducible] noncomputable def ec12990_7330_1_457 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_7330_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7330_1_264 e U

@[reducible] noncomputable def ec12990_7330_1_458 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7330_1_253 e U

@[reducible] noncomputable def ec12990_7330_1_462 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7330_1_212 e U

@[reducible] noncomputable def ec12990_7330_1_465 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7330_1_245 e U

@[reducible] noncomputable def ec12990_7330_1_466 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7330_1_214 e U

@[reducible] noncomputable def ec12990_7330_1_467 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec12990_7330_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7330_1_243 e U

@[reducible] noncomputable def ec12990_7543_1_2 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_7543_1_3 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_7543_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec12990_7543_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) (nat_lit 1)

@[reducible] noncomputable def ec12990_7543_1_8 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_7543_1_17 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec12990_7543_1_20 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7543_1_2 e)

@[reducible] noncomputable def ec12990_7543_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec12990_7543_1_4

@[reducible] noncomputable def ec12990_7543_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_5

@[reducible] noncomputable def ec12990_7543_1_23 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_1 (ec12990_7543_1_3 e)

@[reducible] noncomputable def ec12990_7543_1_26 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_1 (ec12990_7543_1_8 e)

@[reducible] noncomputable def ec12990_7543_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_22

@[reducible] noncomputable def ec12990_7543_1_37 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_1 (ec12990_7543_1_17 e)

@[reducible] noncomputable def ec12990_7543_1_38 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7543_1_26 e)

@[reducible] noncomputable def ec12990_7543_1_40 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7543_1_23 e)

@[reducible] noncomputable def ec12990_7543_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_31

@[reducible] noncomputable def ec12990_7543_1_48 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_7543_1_40 e)

@[reducible] noncomputable def ec12990_7543_1_49 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7543_1_37 e)

@[reducible] noncomputable def ec12990_7543_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_43

@[reducible] noncomputable def ec12990_7543_1_54 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_33 (ec12990_7543_1_23 e)

@[reducible] noncomputable def ec12990_7543_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_52

@[reducible] noncomputable def ec12990_7543_1_57 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_33 (ec12990_7543_1_40 e)

@[reducible] noncomputable def ec12990_7543_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_55

@[reducible] noncomputable def ec12990_7543_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_58

@[reducible] noncomputable def ec12990_7543_1_61 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_34 ec12990_7543_1_16 (ec12990_7543_1_17 e)

@[reducible] noncomputable def ec12990_7543_1_62 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec12990_7543_1_17 e) ec12990_7543_1_19

@[reducible] noncomputable def ec12990_7543_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_60

@[reducible] noncomputable def ec12990_7543_1_66 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_54 e ec12990_7543_1_24

@[reducible] noncomputable def ec12990_7543_1_68 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_1 (ec12990_7543_1_62 e)

@[reducible] noncomputable def ec12990_7543_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_1 (ec12990_7543_1_61 e)

@[reducible] noncomputable def ec12990_7543_1_72 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_54 e (ec12990_7543_1_37 e)

@[reducible] noncomputable def ec12990_7543_1_74 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_57 e ec12990_7543_1_24

@[reducible] noncomputable def ec12990_7543_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_65

@[reducible] noncomputable def ec12990_7543_1_79 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7543_1_70 e)

@[reducible] noncomputable def ec12990_7543_1_81 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_57 e ec12990_7543_1_41

@[reducible] noncomputable def ec12990_7543_1_82 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_53 (ec12990_7543_1_26 e) ec12990_7543_1_18

@[reducible] noncomputable def ec12990_7543_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_76

@[reducible] noncomputable def ec12990_7543_1_84 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_57 e (ec12990_7543_1_37 e)

@[reducible] noncomputable def ec12990_7543_1_85 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec12990_7543_1_72 e)

@[reducible] noncomputable def ec12990_7543_1_86 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_33 ec12990_7543_1_36 (ec12990_7543_1_37 e)

@[reducible] noncomputable def ec12990_7543_1_89 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_7543_1_82 e)

@[reducible] noncomputable def ec12990_7543_1_91 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7543_1_82 e)

@[reducible] noncomputable def ec12990_7543_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_83

@[reducible] noncomputable def ec12990_7543_1_93 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7543_1_86 e)

@[reducible] noncomputable def ec12990_7543_1_96 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7543_1_89 e)

@[reducible] noncomputable def ec12990_7543_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_92

@[reducible] noncomputable def ec12990_7543_1_98 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_33 (ec12990_7543_1_70 e)

@[reducible] noncomputable def ec12990_7543_1_99 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_33 (ec12990_7543_1_68 e)

@[reducible] noncomputable def ec12990_7543_1_100 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) (nat_lit 1) (ec12990_7543_1_84 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3110526042862000))

@[reducible] noncomputable def ec12990_7543_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_97

@[reducible] noncomputable def ec12990_7543_1_102 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_1 (ec12990_7543_1_34 (ec12990_7543_1_61 e) (ec12990_7543_1_3 e))

@[reducible] noncomputable def ec12990_7543_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_101

@[reducible] noncomputable def ec12990_7543_1_105 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7543_1_102 e)

@[reducible] noncomputable def ec12990_7543_1_106 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_98 e (ec12990_7543_1_23 e)

@[reducible] noncomputable def ec12990_7543_1_107 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_99 e ec12990_7543_1_24

@[reducible] noncomputable def ec12990_7543_1_108 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_98 e ec12990_7543_1_24

@[reducible] noncomputable def ec12990_7543_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_104

@[reducible] noncomputable def ec12990_7543_1_110 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7543_1_106 e)

@[reducible] noncomputable def ec12990_7543_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_109

@[reducible] noncomputable def ec12990_7543_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_99 e (ec12990_7543_1_40 e)

@[reducible] noncomputable def ec12990_7543_1_113 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_53 (ec12990_7543_1_23 e) (ec12990_7543_1_62 e)

@[reducible] noncomputable def ec12990_7543_1_114 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_54 e (ec12990_7543_1_86 e)

@[reducible] noncomputable def ec12990_7543_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_111

@[reducible] noncomputable def ec12990_7543_1_117 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7543_1_113 e)

@[reducible] noncomputable def ec12990_7543_1_118 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_5 ec12990_7543_1_24 (ec12990_7543_1_100 e)

@[reducible] noncomputable def ec12990_7543_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_115

@[reducible] noncomputable def ec12990_7543_1_120 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) (nat_lit 1) (ec12990_7543_1_114 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804))

@[reducible] noncomputable def ec12990_7543_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_119

@[reducible] noncomputable def ec12990_7543_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_121

@[reducible] noncomputable def ec12990_7543_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_122

@[reducible] noncomputable def ec12990_7543_1_124 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_54 e (ec12990_7543_1_108 e)

@[reducible] noncomputable def ec12990_7543_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_123

@[reducible] noncomputable def ec12990_7543_1_126 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_7543_1_84 e) (ec12990_7543_1_81 e)

@[reducible] noncomputable def ec12990_7543_1_129 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7543_1_99 e (ec12990_7543_1_74 e)

@[reducible] noncomputable def ec12990_7543_1_160 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec12990_7543_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec12990_7543_1_4 (ec12990_7543_1_72 e) (ec12990_7543_1_120 e)

@[reducible] noncomputable def ec12990_7543_1_166 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_22 (ec12990_7543_1_81 e) (ec12990_7543_1_118 e)

@[reducible] noncomputable def ec12990_7543_1_173 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec12990_7543_1_21 (ec12990_7543_1_160 e)

@[reducible] noncomputable def ec12990_7543_1_198 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_31 ec12990_7543_1_77 (ec12990_7543_1_166 e)

@[reducible] noncomputable def ec12990_7543_1_204 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_43) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_43 (ec12990_7543_1_49 e) (ec12990_7543_1_198 e)

@[reducible] noncomputable def ec12990_7543_1_227 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_52 (ec12990_7543_1_93 e) (ec12990_7543_1_204 e)

@[reducible] noncomputable def ec12990_7543_1_239 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_55 ec12990_7543_1_15 (ec12990_7543_1_227 e)

@[reducible] noncomputable def ec12990_7543_1_248 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_58 ec12990_7543_1_14 (ec12990_7543_1_239 e)

@[reducible] noncomputable def ec12990_7543_1_251 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_60 ec12990_7543_1_11 (ec12990_7543_1_248 e)

@[reducible] noncomputable def ec12990_7543_1_254 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_65 ec12990_7543_1_13 (ec12990_7543_1_251 e)

@[reducible] noncomputable def ec12990_7543_1_256 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_76) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_76 (ec12990_7543_1_20 e) (ec12990_7543_1_254 e)

@[reducible] noncomputable def ec12990_7543_1_261 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_83 ec12990_7543_1_80 (ec12990_7543_1_256 e)

@[reducible] noncomputable def ec12990_7543_1_265 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_92) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_92 ec12990_7543_1_64 (ec12990_7543_1_261 e)

@[reducible] noncomputable def ec12990_7543_1_267 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_97) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_97 (ec12990_7543_1_96 e) (ec12990_7543_1_265 e)

@[reducible] noncomputable def ec12990_7543_1_272 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_101 (ec12990_7543_1_105 e) (ec12990_7543_1_267 e)

@[reducible] noncomputable def ec12990_7543_1_275 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_104) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_104 (ec12990_7543_1_82 e) (ec12990_7543_1_272 e)

@[reducible] noncomputable def ec12990_7543_1_276 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_109) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_109 (ec12990_7543_1_117 e) (ec12990_7543_1_275 e)

@[reducible] noncomputable def ec12990_7543_1_278 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_111) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_111 (ec12990_7543_1_112 e) (ec12990_7543_1_276 e)

@[reducible] noncomputable def ec12990_7543_1_279 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_115) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_115 (ec12990_7543_1_91 e) (ec12990_7543_1_278 e)

@[reducible] noncomputable def ec12990_7543_1_281 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_119) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_119 (ec12990_7543_1_38 e) (ec12990_7543_1_279 e)

@[reducible] noncomputable def ec12990_7543_1_282 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_121) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_121 (ec12990_7543_1_40 e) (ec12990_7543_1_281 e)

@[reducible] noncomputable def ec12990_7543_1_284 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_122) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_122 (ec12990_7543_1_110 e) (ec12990_7543_1_282 e)

@[reducible] noncomputable def ec12990_7543_1_286 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3110526042862000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3110526042862000) ec12990_7543_1_123) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3110526042862000) ec12990_7543_1_123 (ec12990_7543_1_79 e) (ec12990_7543_1_284 e)

@[reducible] noncomputable def ec12990_7543_1_289 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3110526042862000) ec12990_7543_1_125 (ec12990_7543_1_286 e)

@[reducible] noncomputable def ec12990_7844_1_0 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_7844_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_9 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.goodPrec (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_7844_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_19 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_7844_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_34 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e)

@[reducible] noncomputable def ec12990_7844_1_39 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e)

@[reducible] noncomputable def ec12990_7844_1_40 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e)

@[reducible] noncomputable def ec12990_7844_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_3

@[reducible] noncomputable def ec12990_7844_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec12990_7844_1_5

@[reducible] noncomputable def ec12990_7844_1_46 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec12990_7844_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_11

@[reducible] noncomputable def ec12990_7844_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_10

@[reducible] noncomputable def ec12990_7844_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec12990_7844_1_1

@[reducible] noncomputable def ec12990_7844_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_7844_1_27

@[reducible] noncomputable def ec12990_7844_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_28

@[reducible] noncomputable def ec12990_7844_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_7

@[reducible] noncomputable def ec12990_7844_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_7844_1_29

@[reducible] noncomputable def ec12990_7844_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_7844_1_15

@[reducible] noncomputable def ec12990_7844_1_57 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_9 e)

@[reducible] noncomputable def ec12990_7844_1_61 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_21 (ec12990_7844_1_19 e)

@[reducible] noncomputable def ec12990_7844_1_67 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_21 (ec12990_7844_1_0 e)

@[reducible] noncomputable def ec12990_7844_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec12990_7844_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_49

@[reducible] noncomputable def ec12990_7844_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_47

@[reducible] noncomputable def ec12990_7844_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_54

@[reducible] noncomputable def ec12990_7844_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_7844_1_56

@[reducible] noncomputable def ec12990_7844_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_53

@[reducible] noncomputable def ec12990_7844_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_7844_1_55

@[reducible] noncomputable def ec12990_7844_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_44

@[reducible] noncomputable def ec12990_7844_1_89 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_21 (ec12990_7844_1_46 e)

@[reducible] noncomputable def ec12990_7844_1_92 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_61 e)

@[reducible] noncomputable def ec12990_7844_1_98 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_67 e)

@[reducible] noncomputable def ec12990_7844_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_79

@[reducible] noncomputable def ec12990_7844_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_82

@[reducible] noncomputable def ec12990_7844_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_7844_1_84

@[reducible] noncomputable def ec12990_7844_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_77

@[reducible] noncomputable def ec12990_7844_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_71

@[reducible] noncomputable def ec12990_7844_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_85

@[reducible] noncomputable def ec12990_7844_1_117 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_7844_1_92 e)

@[reducible] noncomputable def ec12990_7844_1_120 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec12990_7844_1_98 e)

@[reducible] noncomputable def ec12990_7844_1_121 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_89 e)

@[reducible] noncomputable def ec12990_7844_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) (nat_lit 1) ec12990_7844_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290142196707511001977979032))

@[reducible] noncomputable def ec12990_7844_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_111

@[reducible] noncomputable def ec12990_7844_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_112

@[reducible] noncomputable def ec12990_7844_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_101

@[reducible] noncomputable def ec12990_7844_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec12990_7844_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec12990_7844_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_110

@[reducible] noncomputable def ec12990_7844_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_100

@[reducible] noncomputable def ec12990_7844_1_137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) (nat_lit 1) ec12990_7844_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 580284393415022003955957912))

@[reducible] noncomputable def ec12990_7844_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec12990_7844_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec12990_7844_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec12990_7844_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec12990_7844_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619429400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619429400) (nat_lit 1) ec12990_7844_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619429400))

@[reducible] noncomputable def ec12990_7844_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 442721857769029238858800) (nat_lit 1) ec12990_7844_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 442721857769029238858800))

@[reducible] noncomputable def ec12990_7844_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_136

@[reducible] noncomputable def ec12990_7844_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_135

@[reducible] noncomputable def ec12990_7844_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_125

@[reducible] noncomputable def ec12990_7844_1_155 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_73 (ec12990_7844_1_67 e)

@[reducible] noncomputable def ec12990_7844_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_123

@[reducible] noncomputable def ec12990_7844_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_127

@[reducible] noncomputable def ec12990_7844_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_156

@[reducible] noncomputable def ec12990_7844_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_158

@[reducible] noncomputable def ec12990_7844_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_153

@[reducible] noncomputable def ec12990_7844_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_147

@[reducible] noncomputable def ec12990_7844_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_148

@[reducible] noncomputable def ec12990_7844_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_168

@[reducible] noncomputable def ec12990_7844_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_166

@[reducible] noncomputable def ec12990_7844_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_160

@[reducible] noncomputable def ec12990_7844_1_177 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_78 ec12990_7844_1_52 (ec12990_7844_1_46 e)

@[reducible] noncomputable def ec12990_7844_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_162

@[reducible] noncomputable def ec12990_7844_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_167

@[reducible] noncomputable def ec12990_7844_1_187 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_155 e ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_180

@[reducible] noncomputable def ec12990_7844_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_179

@[reducible] noncomputable def ec12990_7844_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_174

@[reducible] noncomputable def ec12990_7844_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_172

@[reducible] noncomputable def ec12990_7844_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_173

@[reducible] noncomputable def ec12990_7844_1_199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_21 (ec12990_7844_1_177 e)

@[reducible] noncomputable def ec12990_7844_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_191

@[reducible] noncomputable def ec12990_7844_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_193

@[reducible] noncomputable def ec12990_7844_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_190

@[reducible] noncomputable def ec12990_7844_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_188

@[reducible] noncomputable def ec12990_7844_1_213 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_73 ec12990_7844_1_95 (ec12990_7844_1_89 e)

@[reducible] noncomputable def ec12990_7844_1_214 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_145 (ec12990_7844_1_61 e) ec12990_7844_1_42

@[reducible] noncomputable def ec12990_7844_1_220 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_145 (ec12990_7844_1_67 e) ec12990_7844_1_48

@[reducible] noncomputable def ec12990_7844_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_205

@[reducible] noncomputable def ec12990_7844_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_204

@[reducible] noncomputable def ec12990_7844_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_206

@[reducible] noncomputable def ec12990_7844_1_231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_10 ec12990_7844_1_90 ec12990_7844_1_137

@[reducible] noncomputable def ec12990_7844_1_233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_7844_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_7844_1_29 ec12990_7844_1_90 ec12990_7844_1_138

@[reducible] noncomputable def ec12990_7844_1_234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_3 ec12990_7844_1_90 ec12990_7844_1_122

@[reducible] noncomputable def ec12990_7844_1_235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_7844_1_214 e)

@[reducible] noncomputable def ec12990_7844_1_244 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_214 e)

@[reducible] noncomputable def ec12990_7844_1_245 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_220 e)

@[reducible] noncomputable def ec12990_7844_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_221

@[reducible] noncomputable def ec12990_7844_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_224

@[reducible] noncomputable def ec12990_7844_1_250 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_213 e)

@[reducible] noncomputable def ec12990_7844_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_230

@[reducible] noncomputable def ec12990_7844_1_252 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_235 e)

@[reducible] noncomputable def ec12990_7844_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_251

@[reducible] noncomputable def ec12990_7844_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_248

@[reducible] noncomputable def ec12990_7844_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_249

@[reducible] noncomputable def ec12990_7844_1_265 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_73 (ec12990_7844_1_199 e)

@[reducible] noncomputable def ec12990_7844_1_268 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) (nat_lit 1) (ec12990_7844_1_213 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804))

@[reducible] noncomputable def ec12990_7844_1_270 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_256 (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e)

@[reducible] noncomputable def ec12990_7844_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_263

@[reducible] noncomputable def ec12990_7844_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_258

@[reducible] noncomputable def ec12990_7844_1_279 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_7844_1_245 e) (ec12990_7844_1_17 U)

@[reducible] noncomputable def ec12990_7844_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_261

@[reducible] noncomputable def ec12990_7844_1_281 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_21 (ec12990_7844_1_78 (ec12990_7844_1_177 e) (ec12990_7844_1_0 e))

@[reducible] noncomputable def ec12990_7844_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_277

@[reducible] noncomputable def ec12990_7844_1_287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_280

@[reducible] noncomputable def ec12990_7844_1_291 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_73 (ec12990_7844_1_220 e) U

@[reducible] noncomputable def ec12990_7844_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_278

@[reducible] noncomputable def ec12990_7844_1_295 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_281 e)

@[reducible] noncomputable def ec12990_7844_1_296 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real → Prop :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_7844_1_291 e U)

@[reducible] noncomputable def ec12990_7844_1_298 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_291 e U)

@[reducible] noncomputable def ec12990_7844_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_285

@[reducible] noncomputable def ec12990_7844_1_300 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_265 e (ec12990_7844_1_67 e)

@[reducible] noncomputable def ec12990_7844_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_287

@[reducible] noncomputable def ec12990_7844_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_294

@[reducible] noncomputable def ec12990_7844_1_305 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_265 e ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_308 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_44 (ec12990_7844_1_9 e) ec12990_7844_1_234

@[reducible] noncomputable def ec12990_7844_1_309 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_49) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_49 (ec12990_7844_1_9 e) ec12990_7844_1_231

@[reducible] noncomputable def ec12990_7844_1_312 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_303

@[reducible] noncomputable def ec12990_7844_1_313 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_300 e)

@[reducible] noncomputable def ec12990_7844_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_301

@[reducible] noncomputable def ec12990_7844_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_299

@[reducible] noncomputable def ec12990_7844_1_321 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_155 e (ec12990_7844_1_213 e)

@[reducible] noncomputable def ec12990_7844_1_328 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_7844_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec12990_7844_1_27 ec12990_7844_1_202 ec12990_7844_1_139

@[reducible] noncomputable def ec12990_7844_1_333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_316

@[reducible] noncomputable def ec12990_7844_1_336 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_321 e)

@[reducible] noncomputable def ec12990_7844_1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_333

@[reducible] noncomputable def ec12990_7844_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_340

@[reducible] noncomputable def ec12990_7844_1_360 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_7844_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_7844_1_15 (ec12990_7844_1_244 e) ec12990_7844_1_133

@[reducible] noncomputable def ec12990_7844_1_361 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec12990_7844_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec12990_7844_1_5 (ec12990_7844_1_89 e) (ec12990_7844_1_268 e)

@[reducible] noncomputable def ec12990_7844_1_363 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619429400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619429400) ec12990_7844_1_7 (ec12990_7844_1_252 e) ec12990_7844_1_143

@[reducible] noncomputable def ec12990_7844_1_365 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 442721857769029238858800) ec12990_7844_1_28 (ec12990_7844_1_252 e) ec12990_7844_1_144

@[reducible] noncomputable def ec12990_7844_1_367 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec12990_7844_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec12990_7844_1_1 (ec12990_7844_1_291 e U) (ec12990_7844_1_70 e)

@[reducible] noncomputable def ec12990_7844_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_358

@[reducible] noncomputable def ec12990_7844_1_375 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_7844_1_51 ec12990_7844_1_328

@[reducible] noncomputable def ec12990_7844_1_387 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_71) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_71 (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e) (ec12990_7844_1_309 e)

@[reducible] noncomputable def ec12990_7844_1_388 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_85) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_85 (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e) (ec12990_7844_1_308 e)

@[reducible] noncomputable def ec12990_7844_1_395 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_155 e (ec12990_7844_1_305 e)

@[reducible] noncomputable def ec12990_7844_1_396 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_7844_1_145 (ec12990_7844_1_281 e) ec12990_7844_1_58

@[reducible] noncomputable def ec12990_7844_1_406 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec12990_7844_1_45 (ec12990_7844_1_361 e)

@[reducible] noncomputable def ec12990_7844_1_410 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_396 e)

@[reducible] noncomputable def ec12990_7844_1_421 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec12990_7844_1_50 (ec12990_7844_1_367 e U)

@[reducible] noncomputable def ec12990_7844_1_432 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_7844_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_7844_1_55 ec12990_7844_1_202 ec12990_7844_1_233

@[reducible] noncomputable def ec12990_7844_1_455 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_73 (ec12990_7844_1_396 e) U

@[reducible] noncomputable def ec12990_7844_1_457 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec12990_7844_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec12990_7844_1_56 (ec12990_7844_1_92 e) (ec12990_7844_1_360 e)

@[reducible] noncomputable def ec12990_7844_1_462 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_7844_1_455 e U)

@[reducible] noncomputable def ec12990_7844_1_464 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec12990_7844_1_455 e U)

@[reducible] noncomputable def ec12990_7844_1_467 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_455 e U)

@[reducible] noncomputable def ec12990_7844_1_490 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) (nat_lit 1) (ec12990_7844_1_467 e U) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 130563988297019022023060439040))

@[reducible] noncomputable def ec12990_7844_1_509 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_7844_1_80 (ec12990_7844_1_457 e)

@[reducible] noncomputable def ec12990_7844_1_542 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619429400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619429400) ec12990_7844_1_54 (ec12990_7844_1_214 e) (ec12990_7844_1_363 e)

@[reducible] noncomputable def ec12990_7844_1_543 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 442721857769029238858800) ec12990_7844_1_53 (ec12990_7844_1_214 e) (ec12990_7844_1_365 e)

@[reducible] noncomputable def ec12990_7844_1_545 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_11 ec12990_7844_1_64 (ec12990_7844_1_490 e U)

@[reducible] noncomputable def ec12990_7844_1_560 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_7844_1_467 e U) ec12990_7844_1_226

@[reducible] noncomputable def ec12990_7844_1_561 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_256 (ec12990_7844_1_455 e U)

@[reducible] noncomputable def ec12990_7844_1_571 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_7844_1_9 e) (ec12990_7844_1_561 e U)

@[reducible] noncomputable def ec12990_7844_1_573 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec12990_7844_1_84) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec12990_7844_1_84 (ec12990_7844_1_244 e) ec12990_7844_1_432

@[reducible] noncomputable def ec12990_7844_1_575 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_111) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_111 (ec12990_7844_1_291 e U) (ec12990_7844_1_387 e)

@[reducible] noncomputable def ec12990_7844_1_576 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_112) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_112 (ec12990_7844_1_291 e U) (ec12990_7844_1_388 e)

@[reducible] noncomputable def ec12990_7844_1_584 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_76 (ec12990_7844_1_9 e) (ec12990_7844_1_561 e U)

@[reducible] noncomputable def ec12990_7844_1_592 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_7844_1_106 (ec12990_7844_1_573 e)

@[reducible] noncomputable def ec12990_7844_1_609 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619429400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619429400) ec12990_7844_1_79 ec12990_7844_1_202 (ec12990_7844_1_542 e)

@[reducible] noncomputable def ec12990_7844_1_610 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 442721857769029238858800) ec12990_7844_1_82 ec12990_7844_1_202 (ec12990_7844_1_543 e)

@[reducible] noncomputable def ec12990_7844_1_646 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619429400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_100) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619429400) ec12990_7844_1_100 (ec12990_7844_1_57 e) (ec12990_7844_1_609 e)

@[reducible] noncomputable def ec12990_7844_1_648 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_7844_1_584 e U) (ec12990_7844_1_270 e)

@[reducible] noncomputable def ec12990_7844_1_660 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_76 (ec12990_7844_1_584 e U) (ec12990_7844_1_270 e)

@[reducible] noncomputable def ec12990_7844_1_664 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_7844_1_660 e U)

@[reducible] noncomputable def ec12990_7844_1_666 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_47 (ec12990_7844_1_410 e) (ec12990_7844_1_545 e U)

@[reducible] noncomputable def ec12990_7844_1_669 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_7844_1_664 e U)

@[reducible] noncomputable def ec12990_7844_1_671 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_7844_1_660 e U) ec12990_7844_1_87

@[reducible] noncomputable def ec12990_7844_1_685 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 442721857769029238858800) ec12990_7844_1_101 (ec12990_7844_1_298 e U) (ec12990_7844_1_610 e)

@[reducible] noncomputable def ec12990_7844_1_697 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_77 ec12990_7844_1_202 (ec12990_7844_1_666 e U)

@[reducible] noncomputable def ec12990_7844_1_699 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_127) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 442721857769029238858800) ec12990_7844_1_127 (ec12990_7844_1_39 e) (ec12990_7844_1_685 e U)

@[reducible] noncomputable def ec12990_7844_1_700 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619429400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_136) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619429400) ec12990_7844_1_136 (ec12990_7844_1_298 e U) (ec12990_7844_1_646 e)

@[reducible] noncomputable def ec12990_7844_1_729 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_110) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_110 (ec12990_7844_1_295 e) (ec12990_7844_1_697 e U)

@[reducible] noncomputable def ec12990_7844_1_731 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_158) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 442721857769029238858800) ec12990_7844_1_158 (ec12990_7844_1_245 e) (ec12990_7844_1_699 e U)

@[reducible] noncomputable def ec12990_7844_1_732 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619429400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_147) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619429400) ec12990_7844_1_147 (ec12990_7844_1_245 e) (ec12990_7844_1_700 e U)

@[reducible] noncomputable def ec12990_7844_1_742 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_162) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 442721857769029238858800) ec12990_7844_1_162 (ec12990_7844_1_17 U) (ec12990_7844_1_731 e U)

@[reducible] noncomputable def ec12990_7844_1_743 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_125 (ec12990_7844_1_660 e U) (ec12990_7844_1_576 e U)

@[reducible] noncomputable def ec12990_7844_1_744 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_123) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_123 (ec12990_7844_1_660 e U) (ec12990_7844_1_575 e U)

@[reducible] noncomputable def ec12990_7844_1_748 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_179) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 442721857769029238858800) ec12990_7844_1_179 (ec12990_7844_1_98 e) (ec12990_7844_1_742 e U)

@[reducible] noncomputable def ec12990_7844_1_749 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_135) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_135 (ec12990_7844_1_313 e) (ec12990_7844_1_729 e U)

@[reducible] noncomputable def ec12990_7844_1_755 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_156) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_156 (ec12990_7844_1_252 e) (ec12990_7844_1_744 e U)

@[reducible] noncomputable def ec12990_7844_1_756 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_153) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_153 (ec12990_7844_1_252 e) (ec12990_7844_1_743 e U)

@[reducible] noncomputable def ec12990_7844_1_760 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 442721857769029238858800) ec12990_7844_1_189 (ec12990_7844_1_748 e U)

@[reducible] noncomputable def ec12990_7844_1_780 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_148) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_148 (ec12990_7844_1_336 e) (ec12990_7844_1_749 e U)

@[reducible] noncomputable def ec12990_7844_1_785 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_160) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_160 (ec12990_7844_1_214 e) (ec12990_7844_1_755 e U)

@[reducible] noncomputable def ec12990_7844_1_786 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_166) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_166 (ec12990_7844_1_214 e) (ec12990_7844_1_756 e U)

@[reducible] noncomputable def ec12990_7844_1_789 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_168) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_168 (ec12990_7844_1_250 e) (ec12990_7844_1_780 e U)

@[reducible] noncomputable def ec12990_7844_1_790 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619429400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_167) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619429400) ec12990_7844_1_167 (ec12990_7844_1_664 e U) (ec12990_7844_1_732 e U)

@[reducible] noncomputable def ec12990_7844_1_791 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_173) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_173 (ec12990_7844_1_298 e U) (ec12990_7844_1_786 e U)

@[reducible] noncomputable def ec12990_7844_1_792 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_174) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_174 (ec12990_7844_1_298 e U) (ec12990_7844_1_785 e U)

@[reducible] noncomputable def ec12990_7844_1_793 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619429400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619429400) ec12990_7844_1_180 (ec12990_7844_1_17 U) (ec12990_7844_1_790 e U)

@[reducible] noncomputable def ec12990_7844_1_795 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_172) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_172 (ec12990_7844_1_121 e) (ec12990_7844_1_789 e U)

@[reducible] noncomputable def ec12990_7844_1_798 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_191) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_191 ec12990_7844_1_36 (ec12990_7844_1_795 e U)

@[reducible] noncomputable def ec12990_7844_1_799 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619429400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619429400) ec12990_7844_1_188) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619429400) ec12990_7844_1_188 (ec12990_7844_1_98 e) (ec12990_7844_1_793 e U)

@[reducible] noncomputable def ec12990_7844_1_800 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_193) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_193 (ec12990_7844_1_245 e) (ec12990_7844_1_791 e U)

@[reducible] noncomputable def ec12990_7844_1_801 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_190) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_190 (ec12990_7844_1_245 e) (ec12990_7844_1_792 e U)

@[reducible] noncomputable def ec12990_7844_1_806 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619429400) ec12990_7844_1_207 (ec12990_7844_1_799 e U)

@[reducible] noncomputable def ec12990_7844_1_817 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_204) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_204 ec12990_7844_1_38 (ec12990_7844_1_798 e U)

@[reducible] noncomputable def ec12990_7844_1_819 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_224) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_224 ec12990_7844_1_33 (ec12990_7844_1_817 e U)

@[reducible] noncomputable def ec12990_7844_1_820 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_249) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_249 ec12990_7844_1_37 (ec12990_7844_1_819 e U)

@[reducible] noncomputable def ec12990_7844_1_824 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_263) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_263 (ec12990_7844_1_252 e) (ec12990_7844_1_820 e U)

@[reducible] noncomputable def ec12990_7844_1_827 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_206) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_206 (ec12990_7844_1_664 e U) (ec12990_7844_1_801 e U)

@[reducible] noncomputable def ec12990_7844_1_828 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_205) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_205 (ec12990_7844_1_664 e U) (ec12990_7844_1_800 e U)

@[reducible] noncomputable def ec12990_7844_1_831 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_221) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_221 (ec12990_7844_1_17 U) (ec12990_7844_1_828 e U)

@[reducible] noncomputable def ec12990_7844_1_832 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_230) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_230 (ec12990_7844_1_17 U) (ec12990_7844_1_827 e U)

@[reducible] noncomputable def ec12990_7844_1_835 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_277) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_277 (ec12990_7844_1_214 e) (ec12990_7844_1_824 e U)

@[reducible] noncomputable def ec12990_7844_1_838 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_285 (ec12990_7844_1_298 e U) (ec12990_7844_1_835 e U)

@[reducible] noncomputable def ec12990_7844_1_839 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_248) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_248 (ec12990_7844_1_584 e U) (ec12990_7844_1_831 e U)

@[reducible] noncomputable def ec12990_7844_1_840 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_251) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_251 (ec12990_7844_1_584 e U) (ec12990_7844_1_832 e U)

@[reducible] noncomputable def ec12990_7844_1_842 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_299) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_299 (ec12990_7844_1_245 e) (ec12990_7844_1_838 e U)

@[reducible] noncomputable def ec12990_7844_1_843 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_258) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_258 (ec12990_7844_1_270 e) (ec12990_7844_1_840 e U)

@[reducible] noncomputable def ec12990_7844_1_844 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_261) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_261 (ec12990_7844_1_270 e) (ec12990_7844_1_839 e U)

@[reducible] noncomputable def ec12990_7844_1_845 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_316) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_316 (ec12990_7844_1_17 U) (ec12990_7844_1_842 e U)

@[reducible] noncomputable def ec12990_7844_1_848 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_278) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_278 (ec12990_7844_1_98 e) (ec12990_7844_1_843 e U)

@[reducible] noncomputable def ec12990_7844_1_849 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_280) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_280 (ec12990_7844_1_98 e) (ec12990_7844_1_844 e U)

@[reducible] noncomputable def ec12990_7844_1_850 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_333) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_333 (ec12990_7844_1_244 e) (ec12990_7844_1_845 e U)

@[reducible] noncomputable def ec12990_7844_1_851 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_340) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_340 (ec12990_7844_1_92 e) (ec12990_7844_1_850 e U)

@[reducible] noncomputable def ec12990_7844_1_854 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_287) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_287 (ec12990_7844_1_561 e U) (ec12990_7844_1_849 e U)

@[reducible] noncomputable def ec12990_7844_1_855 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_294) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_294 (ec12990_7844_1_561 e U) (ec12990_7844_1_848 e U)

@[reducible] noncomputable def ec12990_7844_1_856 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130563988297019022023060439040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130563988297019022023060439040) ec12990_7844_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130563988297019022023060439040) ec12990_7844_1_358 (ec12990_7844_1_98 e) (ec12990_7844_1_851 e U)

@[reducible] noncomputable def ec12990_7844_1_862 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130563988297019022023060439040) ec12990_7844_1_369 (ec12990_7844_1_856 e U)

@[reducible] noncomputable def ec12990_7844_1_872 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003955957912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003955957912) ec12990_7844_1_303) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003955957912) ec12990_7844_1_303 (ec12990_7844_1_455 e U) (ec12990_7844_1_855 e U)

@[reducible] noncomputable def ec12990_7844_1_873 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001977979032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001977979032) ec12990_7844_1_301) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001977979032) ec12990_7844_1_301 (ec12990_7844_1_455 e U) (ec12990_7844_1_854 e U)

@[reducible] noncomputable def ec12990_7844_1_876 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001977979032) ec12990_7844_1_315 (ec12990_7844_1_873 e U)

@[reducible] noncomputable def ec12990_7844_1_881 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 580284393415022003955957912) ec12990_7844_1_312 (ec12990_7844_1_872 e U)

@[reducible] noncomputable def ec12990_7844_1_1383 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_760 e U

@[reducible] noncomputable def ec12990_7844_1_1385 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_298 e U

@[reducible] noncomputable def ec12990_7844_1_1386 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_158) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_731 e U

@[reducible] noncomputable def ec12990_7844_1_1388 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_421 e U

@[reducible] noncomputable def ec12990_7844_1_1391 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_291 e U

@[reducible] noncomputable def ec12990_7844_1_1394 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_685 e U

@[reducible] noncomputable def ec12990_7844_1_1451 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_760 e U

@[reducible] noncomputable def ec12990_7844_1_1452 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_298 e U

@[reducible] noncomputable def ec12990_7844_1_1453 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_464 e U

@[reducible] noncomputable def ec12990_7844_1_1460 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_660 e U

@[reducible] noncomputable def ec12990_7844_1_1462 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_291 e U

@[reducible] noncomputable def ec12990_7844_1_1464 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_664 e U

@[reducible] noncomputable def ec12990_7844_1_1465 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_158) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_731 e U

@[reducible] noncomputable def ec12990_7844_1_1467 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real → Prop :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_296 e U

@[reducible] noncomputable def ec12990_7844_1_1468 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_421 e U

@[reducible] noncomputable def ec12990_7844_1_1476 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_685 e U

@[reducible] noncomputable def ec12990_7844_1_1488 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_1476 e U

@[reducible] noncomputable def ec12990_7844_1_1489 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_1462 e U

@[reducible] noncomputable def ec12990_7844_1_1491 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_1451 e U

@[reducible] noncomputable def ec12990_7844_1_1492 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_1468 e U

@[reducible] noncomputable def ec12990_7844_1_1496 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 442721857769029238858800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 442721857769029238858800) ec12990_7844_1_158) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_1465 e U

@[reducible] noncomputable def ec12990_7844_1_1503 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_1452 e U

@[reducible] noncomputable def ec12990_7844_1_1508 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_1462 e U

@[reducible] noncomputable def ec12990_7844_1_1513 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_1464 e U

@[reducible] noncomputable def ec12990_7844_1_1518 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_1452 e U

@[reducible] noncomputable def ec12990_7844_1_1520 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_1453 e U

@[reducible] noncomputable def ec12990_7844_1_1523 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_7844_1_1460 e U

@[reducible] noncomputable def ec12990_8035_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) (nat_lit 1)

@[reducible] noncomputable def ec12990_8035_1_6 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.goodPrec (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_8035_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_0

@[reducible] noncomputable def ec12990_8035_1_11 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8035_1_6 e)

@[reducible] noncomputable def ec12990_8035_1_13 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_8035_1_4 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_8035_1_14 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_8035_1_4 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_8035_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_10

@[reducible] noncomputable def ec12990_8035_1_17 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8035_1_13 e)

@[reducible] noncomputable def ec12990_8035_1_18 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8035_1_14 e)

@[reducible] noncomputable def ec12990_8035_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_15

@[reducible] noncomputable def ec12990_8035_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_19

@[reducible] noncomputable def ec12990_8035_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_20

@[reducible] noncomputable def ec12990_8035_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_23

@[reducible] noncomputable def ec12990_8035_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_24

@[reducible] noncomputable def ec12990_8035_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_26

@[reducible] noncomputable def ec12990_8035_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_28

@[reducible] noncomputable def ec12990_8035_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_31

@[reducible] noncomputable def ec12990_8035_1_34 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_8035_1_22 (ec12990_8035_1_14 e) ec12990_8035_1_9

@[reducible] noncomputable def ec12990_8035_1_35 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_8035_1_22 (ec12990_8035_1_13 e) ec12990_8035_1_8

@[reducible] noncomputable def ec12990_8035_1_36 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_8035_1_35 e)

@[reducible] noncomputable def ec12990_8035_1_39 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8035_1_35 e)

@[reducible] noncomputable def ec12990_8035_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_33

@[reducible] noncomputable def ec12990_8035_1_41 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8035_1_34 e)

@[reducible] noncomputable def ec12990_8035_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8035_1_36 e)

@[reducible] noncomputable def ec12990_8035_1_51 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_8035_1_34 e) U

@[reducible] noncomputable def ec12990_8035_1_59 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8035_1_51 e U)

@[reducible] noncomputable def ec12990_8035_1_66 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2700109415616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2700109415616) (nat_lit 1) (ec12990_8035_1_59 e U) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2700109415616))

@[reducible] noncomputable def ec12990_8035_1_81 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2700109415616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2700109415616) ec12990_8035_1_0 ec12990_8035_1_12 (ec12990_8035_1_66 e U)

@[reducible] noncomputable def ec12990_8035_1_91 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2700109415616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2700109415616) ec12990_8035_1_10 (ec12990_8035_1_41 e) (ec12990_8035_1_81 e U)

@[reducible] noncomputable def ec12990_8035_1_99 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2700109415616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2700109415616) ec12990_8035_1_15 (ec12990_8035_1_2 U) (ec12990_8035_1_91 e U)

@[reducible] noncomputable def ec12990_8035_1_106 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2700109415616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2700109415616) ec12990_8035_1_19 (ec12990_8035_1_39 e) (ec12990_8035_1_99 e U)

@[reducible] noncomputable def ec12990_8035_1_107 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2700109415616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2700109415616) ec12990_8035_1_20 (ec12990_8035_1_17 e) (ec12990_8035_1_106 e U)

@[reducible] noncomputable def ec12990_8035_1_110 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2700109415616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2700109415616) ec12990_8035_1_23 (ec12990_8035_1_18 e) (ec12990_8035_1_107 e U)

@[reducible] noncomputable def ec12990_8035_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2700109415616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2700109415616) ec12990_8035_1_24 (ec12990_8035_1_11 e) (ec12990_8035_1_110 e U)

@[reducible] noncomputable def ec12990_8035_1_114 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2700109415616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2700109415616) ec12990_8035_1_26 ec12990_8035_1_32 (ec12990_8035_1_112 e U)

@[reducible] noncomputable def ec12990_8035_1_117 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2700109415616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2700109415616) ec12990_8035_1_28 ec12990_8035_1_27 (ec12990_8035_1_114 e U)

@[reducible] noncomputable def ec12990_8035_1_119 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2700109415616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2700109415616) ec12990_8035_1_31 (ec12990_8035_1_44 e) (ec12990_8035_1_117 e U)

@[reducible] noncomputable def ec12990_8035_1_120 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2700109415616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2700109415616) ec12990_8035_1_33) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2700109415616) ec12990_8035_1_33 (ec12990_8035_1_35 e) (ec12990_8035_1_119 e U)

@[reducible] noncomputable def ec12990_8035_1_125 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2700109415616) ec12990_8035_1_40 (ec12990_8035_1_120 e U)

@[reducible] noncomputable def ec12990_8035_1_173 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (U : Real) ↦ ec12990_8035_1_51 e U

@[reducible] noncomputable def ec12990_8766_1_0 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec12990_8766_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) (nat_lit 1)

@[reducible] noncomputable def ec12990_8766_1_9 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8766_1_0 e)

@[reducible] noncomputable def ec12990_8766_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_2

@[reducible] noncomputable def ec12990_8766_1_12 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_8766_1_5 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_8766_1_14 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_8766_1_5 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec12990_8766_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_11

@[reducible] noncomputable def ec12990_8766_1_17 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8766_1_14 e)

@[reducible] noncomputable def ec12990_8766_1_18 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8766_1_12 e)

@[reducible] noncomputable def ec12990_8766_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_15

@[reducible] noncomputable def ec12990_8766_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_19

@[reducible] noncomputable def ec12990_8766_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_20

@[reducible] noncomputable def ec12990_8766_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_22

@[reducible] noncomputable def ec12990_8766_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_23

@[reducible] noncomputable def ec12990_8766_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_25

@[reducible] noncomputable def ec12990_8766_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_27

@[reducible] noncomputable def ec12990_8766_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_30

@[reducible] noncomputable def ec12990_8766_1_33 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_8766_1_21 (ec12990_8766_1_12 e) ec12990_8766_1_8

@[reducible] noncomputable def ec12990_8766_1_34 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_8766_1_21 (ec12990_8766_1_14 e) ec12990_8766_1_10

@[reducible] noncomputable def ec12990_8766_1_35 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec12990_8766_1_34 e)

@[reducible] noncomputable def ec12990_8766_1_40 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8766_1_34 e)

@[reducible] noncomputable def ec12990_8766_1_41 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8766_1_33 e)

@[reducible] noncomputable def ec12990_8766_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8766_1_35 e)

@[reducible] noncomputable def ec12990_8766_1_53 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) (nat_lit 1) (ec12990_8766_1_41 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 270010941572))

@[reducible] noncomputable def ec12990_8766_1_60 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_8766_1_33 e) (ec12990_8766_1_0 e)

@[reducible] noncomputable def ec12990_8766_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_8766_1_60 e)

@[reducible] noncomputable def ec12990_8766_1_71 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_8766_1_2 ec12990_8766_1_13 (ec12990_8766_1_53 e)

@[reducible] noncomputable def ec12990_8766_1_77 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_8766_1_11 (ec12990_8766_1_9 e) (ec12990_8766_1_71 e)

@[reducible] noncomputable def ec12990_8766_1_93 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_8766_1_15 (ec12990_8766_1_40 e) (ec12990_8766_1_77 e)

@[reducible] noncomputable def ec12990_8766_1_96 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_8766_1_19 (ec12990_8766_1_17 e) (ec12990_8766_1_93 e)

@[reducible] noncomputable def ec12990_8766_1_101 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_8766_1_20 (ec12990_8766_1_18 e) (ec12990_8766_1_96 e)

@[reducible] noncomputable def ec12990_8766_1_104 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_8766_1_22 ec12990_8766_1_31 (ec12990_8766_1_101 e)

@[reducible] noncomputable def ec12990_8766_1_105 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_8766_1_23 ec12990_8766_1_26 (ec12990_8766_1_104 e)

@[reducible] noncomputable def ec12990_8766_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_8766_1_25 (ec12990_8766_1_44 e) (ec12990_8766_1_105 e)

@[reducible] noncomputable def ec12990_8766_1_110 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_8766_1_27 (ec12990_8766_1_34 e) (ec12990_8766_1_109 e)

@[reducible] noncomputable def ec12990_8766_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270010941572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270010941572) ec12990_8766_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270010941572) ec12990_8766_1_30 (ec12990_8766_1_63 e) (ec12990_8766_1_110 e)

@[reducible] noncomputable def ec12990_8766_1_117 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 270010941572) ec12990_8766_1_32 (ec12990_8766_1_112 e)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Steps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three local collapse steps

We start with a machine for a unit specialization of the source. The
de Rham vectors are also assumed reasonably small. There is a trail
(with controlled rank and precision costs) to a down gate:

* Bridge: exact gauge change, then perturb.
* Terminal: remark exactly, localize, invoke the terminal criterion.
* Archimedean: remark exactly, localize, nudge via clock gauge, undo
  the localization, and perturb samples.

No boundedness of any intermediate machine is needed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]

variable [Big e]

@[reducible] noncomputable def ec48820_1754_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) (nat_lit 1)

@[reducible] noncomputable def ec48820_1754_1_5 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e)

@[reducible] noncomputable def ec48820_1754_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_3

@[reducible] noncomputable def ec48820_1754_1_13 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec48820_1754_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_11

@[reducible] noncomputable def ec48820_1754_1_18 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_13 e)

@[reducible] noncomputable def ec48820_1754_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_16

@[reducible] noncomputable def ec48820_1754_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_19

@[reducible] noncomputable def ec48820_1754_1_21 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) (nat_lit 1) ec48820_1754_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3459462894000))

@[reducible] noncomputable def ec48820_1754_1_22 :
    (e : OAI.NumberTheory.Transcendence.Mobile.Layout) → OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ @OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w

@[reducible] noncomputable def ec48820_1754_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_20

@[reducible] noncomputable def ec48820_1754_1_24 :
    (e : OAI.NumberTheory.Transcendence.Mobile.Layout) → OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_22 e w)

@[reducible] noncomputable def ec48820_1754_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_23

@[reducible] noncomputable def ec48820_1754_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_25

@[reducible] noncomputable def ec48820_1754_1_35 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_1754_1_13 e) ec48820_1754_1_9

@[reducible] noncomputable def ec48820_1754_1_37 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec48820_1754_1_35 e)

@[reducible] noncomputable def ec48820_1754_1_38 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_35 e)

@[reducible] noncomputable def ec48820_1754_1_40 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_37 e)

@[reducible] noncomputable def ec48820_1754_1_42 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_1754_1_15 ec48820_1754_1_27 (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e)

@[reducible] noncomputable def ec48820_1754_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_42 e)

@[reducible] noncomputable def ec48820_1754_1_53 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) ec48820_1754_1_3 ec48820_1754_1_31 ec48820_1754_1_21

@[reducible] noncomputable def ec48820_1754_1_66 :
    (e : OAI.NumberTheory.Transcendence.Mobile.Layout) → OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_15 (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)

@[reducible] noncomputable def ec48820_1754_1_70 :
    (e : OAI.NumberTheory.Transcendence.Mobile.Layout) → OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_66 e w)

@[reducible] noncomputable def ec48820_1754_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) ec48820_1754_1_11 ec48820_1754_1_33 ec48820_1754_1_53

@[reducible] noncomputable def ec48820_1754_1_108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) ec48820_1754_1_16 ec48820_1754_1_27 ec48820_1754_1_95

@[reducible] noncomputable def ec48820_1754_1_130 :
    (e : OAI.NumberTheory.Transcendence.Mobile.Layout) → OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) ec48820_1754_1_19 (ec48820_1754_1_70 e w) ec48820_1754_1_108

@[reducible] noncomputable def ec48820_1754_1_137 :
    (e : OAI.NumberTheory.Transcendence.Mobile.Layout) → OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) ec48820_1754_1_20 (ec48820_1754_1_40 e) (ec48820_1754_1_130 e w)

@[reducible] noncomputable def ec48820_1754_1_140 :
    (e : OAI.NumberTheory.Transcendence.Mobile.Layout) → OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) ec48820_1754_1_23 (ec48820_1754_1_24 e w) (ec48820_1754_1_137 e w)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end


