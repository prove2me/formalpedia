-- Prove2me | Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
-- name    : OAIQ844VE007
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:45:18.787523+00:00
-- url     : https://prove2.me/theorems/fb1ccc55-3c2a-5eb6-b97a-78c4783addfb
-- title:
--   Definitions bundle OAIQ844VE007 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 769 declarations of OpenAI's Lean: 612 definitions, 8 inductive types or structures and 149 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Atom`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.EqR`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Sign`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Table`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Tends`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.imp`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.lift`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.lit`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.meet`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.options`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.or`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.setBit`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.TruthR`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.eqTest`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.pack`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.term`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.truthTest`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.witness`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.BoundedEntries`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.BoundedFraction`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.BoundedRowReduction`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Clean`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ForwardGauss`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_0`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_1055`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_1056`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_1058`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_118` and 580 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_HerbrandSearch_BooleanTests`, `EffectiveVojta_HerbrandSearch_Completeness`, `EffectiveVojta_HerbrandSearch_Soundness`, `EffectiveVojta_HerbrandSearch_Validity`, `EffectiveVojta_IntermediatePatches`, `EffectiveVojta_Jacobian_ChartComplexity`, `EffectiveVojta_Jacobian_GaussianElimination`, `EffectiveVojta_Jacobian_IntegralLabels`, `EffectiveVojta_Jacobian_LabelBounds`, `EffectiveVojta_Poly_PrimitiveRecursion`, `EffectiveVojta_PolynomialEncoding`, `EffectiveVojta_PresentingProjectiveMaps`, `EffectiveVojta_Recipe_Composition`, `Transcendence_Arith_AlgHeight_Mv`, `Transcendence_Arith_Scl_Pack`, `Transcendence_Arith_Scl_Rules`, `Transcendence_MatrixApprox_Defs`, `Transcendence_MatrixApprox_Det`, `Vojta_Geometry_Jacobian_IntegerCriterion`, `Vojta_Geometry_JetCounting_TypicalMonomials`, `Vojta_Geometry_Scheme_Separated`, `Vojta_Geometry_WittTransition_ChartModels`, `Vojta_Geometry_WittTransition_ImplicitCriterion`, `Vojta_Statements`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE028`, `OAIQ844VE029`, `OAIQ844VE030`, `OAIQ844VE031`, `OAIQ844VE032`, `OAIQ844VE033`, `OAIQ844VE034`, `OAIQ844VE035`, `OAIQ844VE036`, `OAIQ844VE037`, `OAIQ844VE038`, `OAIQ844VE039`, `OAIQ844VE040`, `OAIQ844VE041` and `OAIQ844VE042`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Definitions.hex_a8.hex_3e.Def_VojtaEffective

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Validity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Herbrand validity test

At each finite cutoff instantiate universal formulas, introduce fresh symbols
for existential witnesses and impose finitely many equality and congruence laws.
The test enumerates Boolean tables on the resulting finite support and succeeds
if no table satisfies the countermodel constraints.

The bit lengths of the codes alone can grow exponentially with nesting depth.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch
namespace Herbrand

/-! ## Finite boolean constraints -/

/-- At `(x, some y)`: are x and y equal? At `(x, none)`: is x true? -/
abbrev Atom := ℕ × Option ℕ

abbrev Table := Atom → Bool

/-- A boolean constraint with finite support. -/
structure Test where
  support : List Atom
  eval : Table → Bool
  ext : ∀ x y, (∀ i ∈ support, x i = y i) → eval x = eval y

namespace Test

def lit (b : Bool) (i : Atom) : Test :=
  ⟨[i], fun x => x i == b, fun _ _ h => congrArg (· == b) (h _ (List.mem_cons_self ..))⟩

def lift (f : Bool → Bool → Bool) (p q : Test) : Test :=
  ⟨p.support ++ q.support, fun x => f (p.eval x) (q.eval x), fun x y h =>
    congr (congrArg f (p.ext x y fun i hi => h i (List.mem_append.mpr (.inl hi))))
      (q.ext x y fun i hi => h i (List.mem_append.mpr (.inr hi)))⟩

def and := lift (· && ·)

def or := lift (· || ·)

def imp := lift (fun a b => (!a) || b)

def top : Test := ⟨[], fun _ => true, fun _ _ _ => rfl⟩

def meet (n : ℕ) (f : ℕ → Test) : Test :=
  (List.range n).foldr (fun i p => (f i).and p) top

def setBit (i : Atom) (t : Table) (b : Bool) : Table :=
  fun j => if j = i then b else t j

def options (support : List Atom) : List Table :=
  support.foldr (fun i l => l.flatMap (fun t => [setBit i t false, setBit i t true]))
    [fun _ => false]

def feasible (p : Test) : Bool :=
  (options p.support).any p.eval

end Test

/-! ## A world of ground terms

Use all natural numbers as names. Some name explicitly constructed terms,
including witness terms with the position of the existential in the
problem formula tree. Other numbers can just be treated as variables.
-/

def pack (l : List ℕ) : ℕ :=
  l.foldr (fun i j => Nat.pair i j + 1) 0

def term (key args : List ℕ) : ℕ :=
  Nat.pair (pack key) (pack args) + 1

def witness (path args : List ℕ) : ℕ :=
  term (3 :: path) args

/-! ## Herbrand tests -/

def eqTest (x y : ℕ) : Test := .lit true (x, some y)

def truthTest (x : ℕ) : Test := .lit true (x, none)

end Herbrand

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_BooleanTests
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boolean constraints on ground terms
-/

section

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand

namespace Test

@[simp] theorem eval_lit (v : Table) (b : Bool) (i : Atom) :
    (lit b i).eval v = true ↔ v i = b := by
  simp [lit]

@[simp] theorem eval_and (v : Table) (p q : Test) :
    (p.and q).eval v = true ↔ p.eval v = true ∧ q.eval v = true := by
  simp [and, lift]

@[simp] theorem eval_or (v : Table) (p q : Test) :
    (p.or q).eval v = true ↔ p.eval v = true ∨ q.eval v = true := by
  simp [or, lift]

@[simp] theorem eval_imp (v : Table) (p q : Test) :
    (p.imp q).eval v = true ↔ (p.eval v = true → q.eval v = true) := by
  cases h : p.eval v <;> simp [imp, lift, h]

@[simp] theorem eval_top (v : Table) : top.eval v = true := rfl

@[simp] theorem eval_meet (v : Table) (n : ℕ) (f : ℕ → Test) :
    (meet n f).eval v = true ↔ ∀ i < n, (f i).eval v = true := by
  have aux (l : List ℕ) :
      (l.foldr (fun i p => (f i).and p) top).eval v = true ↔ ∀ i ∈ l, (f i).eval v = true := by
    induction l with
    | nil => simp
    | cons x l ih => simp [ih]
  simp [meet, aux]

end Test

def EqR (v : Table) (x y : ℕ) : Prop := v (x, some y) = true
def TruthR (v : Table) (x : ℕ) : Prop := v (x, none) = true

@[simp] theorem eval_eqTest (v : Table) (x y : ℕ) :
    (eqTest x y).eval v = true ↔ EqR v x y := by
  simp [eqTest, EqR]

@[simp] theorem eval_truthTest (v : Table) (x : ℕ) :
    (truthTest x).eval v = true ↔ TruthR v x := by
  simp [truthTest, TruthR]

/-! ## Compatible valuation -/

def Sign : Bool → Prop → Prop
  | true, p => p
  | false, p => ¬ p

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Completeness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Completeness of the validity test

Feasible tables at every stage yield an ultralimit table. Its quotient of
ground terms gives a countermodel. Existential witness terms are independent
of the stage, and each fixed universal instance eventually occurs.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand

open Function

/-! ## Tables obeying the congruence laws give models -/

/-! ## Limit table -/

open Filter
local notation "∞" => hyperfilter ℕ

variable {u : ℕ → Table} {v : Table}

def Tends (u : ℕ → Table) (v : Table) : Prop :=
  ∀ i, ∀ᶠ n in ∞, u n i = v i

/-! ## Game to truth -/

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Soundness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soundness of the validity test

Interpreting the witness terms in a countermodel gives a feasible table at
every stage.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand

open Function

/-! ## Extending an interpretation to ground terms -/

@[simp] theorem pack_nil : pack [] = 0 := rfl

@[simp] theorem pack_cons (x : ℕ) (l : List ℕ) :
    pack (x :: l) = Nat.pair x (pack l) + 1 := rfl

/-! ## Witness interpretations -/

/-! ## Winning the game in a linking table -/

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PolynomialEncoding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coverage and correctness of polynomial codes

Every number field admits a coded presentation using a primitive element.
For any such presentation, taking a root of the defining polynomial is
precisely choosing a structural map; the multivariate codes cover all
polynomials; and computing on codes agrees with the usual evaluation.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

variable {K F : Type} [Field K] [Field F]

namespace Coeff

open IntermediateField Polynomial

theorem val_nil : Coeff.val [] = 0 := rfl

theorem val_cons (r : RatCode) (q : Coeff) :
    Coeff.val (r :: q) = C r.val + X * q.val := rfl

end Coeff

namespace Poly

open MvPolynomial

def X (i : ℕ) : Poly := [([i], [(1, 1)])]

/-- Move variables to the final block of inputs. -/
def offset (p : Poly) (n : ℕ) : Poly :=
  p.map fun z => (z.1.map (n + ·), z.2)

end Poly

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Poly_PrimitiveRecursion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Primitive recursive operations on polynomial codes

These are used to compile finite presentation data. In particular,
`offset` and `trunc` allow applying formulas that take blocks of arguments.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Poly

open Primrec

variable {F : Type} [Field F]

def add (p q : Poly) : Poly := p ++ q

def Xneg (i : ℕ) : Poly := [([i], [(-1, 1)])]

/-- Remove terms with a variable outside the first block. -/
def trunc (p : Poly) (n : ℕ) : Poly :=
  p.filter fun z => decide (∀ i ∈ z.1, i < n)

end OAI.NumberTheory.EffectiveVojta.Poly
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Recipe_Composition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Primitive recursive operations on coordinate recipes

`graph` constructs a recipe from graph equations. Local laws can be
expressed by polynomials and inequations using `literal` and `fraction`.
`union` combines alternatives. `comp n s r` applies `r` then `s`,
and `inv n m r` reverses the relation. When reversing a local law, add
patch equations if the law does not check the source coordinates.
-/

open Primrec

namespace OAI.NumberTheory.EffectiveVojta.Recipe

variable {F : Type} [Field F] {β : F} {xs ys zs : List F} {n m : ℕ}

def block (n m : ℕ) : List Poly :=
  (List.range m).map fun i => Poly.X (n + i)

@[expose] def union (l : List Recipe) : Recipe := l.flatten

def graph (n m : ℕ) (E : List Poly) : Recipe := [(m, E, [], block n m)]

@[expose] def literal (ness outs : List Poly) : Recipe := [(0, [], ness, outs)]

/-! Compiling clauses using blocks.

A body is a clause with no auxiliaries. We operate on it by applying it
to a prefix or suffix of the variables (`first` and `last`), and by wiring
outputs to variables (`wire`). -/

abbrev Body := List Poly × List Poly × List Poly

namespace Body

def arity (b : Body) : ℕ := b.2.2.length

def first (n : ℕ) (b : Body) : Body :=
  (b.1.map (Poly.trunc · n), b.2.1.map (Poly.trunc · n), b.2.2.map (Poly.trunc · n))

def last (n : ℕ) (b : Body) : Body :=
  (b.1.map (Poly.offset · n), b.2.1.map (Poly.offset · n), b.2.2.map (Poly.offset · n))

def wires (n : ℕ) (l : List Poly) : List Poly :=
  (List.range l.length).map fun i => (l.getD i []).add (Poly.Xneg (n + i))

/-- Check `a` with its outputs tied to variables starting at `n`,
then run `b`, all on the same variables. -/
def wire (n : ℕ) (a b : Body) : Body :=
  (a.1 ++ (wires n a.2.2 ++ b.1), a.2.1 ++ b.2.1, b.2.2)

end Body

open Body

def compC (n : ℕ) (c d : Clause) : Clause :=
  -- variables: input, d aux, d outputs, c aux
  let k := n + d.1
  (d.1 + (arity d.2 + c.1), wire k (first k d.2) (last k c.2))

-- Avoid expanding the Primcodable encoding in unification
attribute [local irreducible] Primrec

def comp (n : ℕ) (s r : Recipe) : Recipe :=
  s.flatMap fun c => r.map fun d => compC n c d

end OAI.NumberTheory.EffectiveVojta.Recipe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_IntermediatePatches
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinate recipes through intermediate patches

Primitive recursive composition combines local lift data on a source
patch with recipes on the target patches. It applies to height data on
a projective modification and to changes of patch on the same scheme.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

abbrev Routes := List (Recipe × Recipe)

namespace Routes

def compile (n : ℕ) (R : Routes) : Recipe :=
  Recipe.union (R.map fun p => Recipe.comp n p.2 p.1)

-- Avoid expensive unification; Primcodable on large products
attribute [local irreducible] Primrec

end Routes

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GaussianElimination
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Row operations and invariants in bounded Gaussian elimination

We use the transvections formalized by Sébastien Gouëzel in Mathlib.
Starting from a nonsingular matrix on a finite index set, we propagate
an invariant along a bounded sequence of row operations. The index set
needs no ordering. Each coefficient comes from the current matrix or
from a fixed constant.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Diagonal scaling of one coordinate. -/
@[expose] def diagOne (i : ι) (x : K) : Matrix ι ι K :=
  diagonal (fun j => if j = i then x else 1)

/-- A property of (step number, matrix) preserved by basic row operations.
For convenience include nonsingularity among the invariants. -/
structure ForwardGauss (P : ℕ → Matrix ι ι K → Prop) : Prop where
  regular {n A} : P n A → A.det ≠ 0
  add {n A i j x} : P n A → i ≠ j → x = 1 ∨ x = -A i j →
    P (n + 1) (transvection i j x * A)
  scale {n A i} : P n A → A i i ≠ 0 →
    P (n + 1) (diagOne i (A i i)⁻¹ * A)

def Clean (s : Finset ι) (A : Matrix ι ι K) : Prop :=
  ∀ i ∈ s, ∀ j, A j i = if j = i then 1 else 0

variable {s : Finset ι} {A : Matrix ι ι K} {i j : ι}

lemma Clean.scale (h : Clean s A) (hi : i ∉ s) (x : K) :
    Clean s (diagOne i x * A) := by
  intro b hb a
  have hne : i ≠ b := fun he => hi (he.symm ▸ hb)
  by_cases ha : a = i <;> simp [diagOne, ha, h _ hb, hne]

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_TypicalMonomials
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Long jets: concentration + dimension count (statement)

For transformations of the positive-slot polynomials as below, construct a
nonzero simultaneous *image*, with typical monomials and low-cost coefficients
in every chart. Two key estimates:

* Concentration of row weights about a common value `D` on an energy simplex,
  with high moments controlling also the energy slack
  (cf. Main, lem:row-weights). We use energy `(2j-1)p^j`.
* Slow dimension growth for coefficients of bounded cost. Typical coordinates
  hence give large finite-dimensional spaces almost invariant under elementary
  transforms: the cost per output coefficient is small on typical monomials
  and the high moment controls the tail.

This module states a shared linear-algebra construction assuming the elementary
transition estimates; establishing those estimates and supplying the relevant
determinant twist are separate tasks.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open MvPolynomial

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]

/-- Polynomial expressions of total degree `≤ t` in elements of `S`. -/
def cost (S : Finset R) (t : ℝ) : Submodule k R :=
  if 0 ≤ t then (Submodule.span k (insert 1 (S : Set R))) ^ ⌊t⌋₊ else ⊥

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_ImplicitCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transition lemma for implicit Witt coordinates: interface

This step cost-controls the coordinate changes, notably the lower-slot remainders;
it provides paths to be used with `LongJets`. We use an implicit polynomial format in
order to share the construction between rational Jacobians and log canonical geometry.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
  {I : Type} [Fintype I] [DecidableEq I]

/-- Two kinds of elementary matrix. -/
def Elementary (s : Set R) (M : Matrix I I R) : Prop :=
  (∃ d : I → Rˣ, M = Matrix.diagonal (fun i => (d i : R)) ∧
    ∀ i, ((d i : Rˣ) : R) ∈ s ∧ (((d i)⁻¹ : Rˣ) : R) ∈ s) ∨
  (∃ (i j : I) (a : R), i ≠ j ∧ M = Matrix.transvection i j a ∧ a ∈ s)

/-- Cost-controlled elementary matrix. -/
def SmallMatrix (S : Finset R) (b : ℝ) : Matrix I I R → Prop :=
  Elementary (cost k S b : Set R)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_IntegerCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open OAI.NumberTheory.Transcendence.Arith

/-- Determinant of the formal Jacobian matrix for the chart N/Z,
after clearing Z² per row. We require **common** denominator Z throughout. -/
def clearedJacobian {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (Z : MvPolynomial I R) (N : I → MvPolynomial I R) : MvPolynomial I R :=
  Matrix.det (Matrix.of fun i j =>
    Z * MvPolynomial.pderiv j (N i) - N i * MvPolynomial.pderiv j Z)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_ChartModels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spreading the coefficient list

We plan to apply `ImplicitWittTransition` to rational coordinate changes, using the coefficient
field `Frac ((ZMod p)[x])`, with an appropriate finite set of cost generators. Here we
prepare those generators (including the entries for a Gaussian reduction). We need
uniformity of constants as p grows, so work first with fractions over the integers,
specializing all data at large p.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

open Filter

/-- The table of integral polynomials at the symbolic point. -/
@[expose] def integral {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (u : MvPolynomial I k →ₐ[k] R) : MvPolynomial I ℤ →+* R :=
  u.toRingHom.comp (map (Int.castRingHom k))

lemma map_totalDegree_le {σ R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (P : MvPolynomial σ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

open scoped nonZeroDivisors

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartComplexity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chart generators of bounded degree

Gaussian elimination gives short factorizations into elementary matrices.
Each step contributes at most two fractional generators and increases
the bound on numerator and denominator degrees by a factor of three.
The product of the denominators clears the whole family of generators.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
  {u : MvPolynomial I k →ₐ[k] K} {d e : ℕ}

/-! ## Low-degree fractions -/

/-- Fraction admitting a presentation with numerator and denominator degrees ≤ d. -/
def BoundedFraction (u : MvPolynomial I k →ₐ[k] K) (d : ℕ) (x : K) : Prop :=
  ∃ p q, x = u p / u q ∧ u q ≠ 0 ∧ p.totalDegree ≤ d ∧ q.totalDegree ≤ d

namespace BoundedFraction

variable {x y : K}

lemma deg_mul {p q : MvPolynomial I k} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ e) :
    (p * q).totalDegree ≤ d + e :=
  (totalDegree_mul ..).trans (Nat.add_le_add hp hq)

lemma mono (hx : BoundedFraction u d x) (h : d ≤ e) : BoundedFraction u e x :=
  let ⟨p, q, he, hne, hp, hq⟩ := hx
  ⟨p, q, he, hne, hp.trans h, hq.trans h⟩

lemma poly {p : MvPolynomial I k} (hp : p.totalDegree ≤ d) : BoundedFraction u d (u p) :=
  ⟨p, 1, by simp, by simp, hp, by simp⟩

lemma int {p : MvPolynomial I ℤ} (hp : p.totalDegree ≤ d) : BoundedFraction u d (integral u p) :=
  poly ((map_totalDegree_le ..).trans hp)

lemma zero : BoundedFraction u d 0 := by
  rw [← map_zero u]; exact poly (by simp)

lemma one : BoundedFraction u d 1 := by
  rw [← map_one u]; exact poly (by simp)

lemma neg (hx : BoundedFraction u d x) : BoundedFraction u d (-x) := by
  obtain ⟨p, q, rfl, hne, hp, hq⟩ := hx
  exact ⟨-p, q, by rw [map_neg, neg_div], hne, by simpa, hq⟩

lemma inv (hx : BoundedFraction u d x) (h : x ≠ 0) : BoundedFraction u d x⁻¹ := by
  obtain ⟨p, q, rfl, _, hp, hq⟩ := hx
  exact ⟨q, p, inv_div .., (div_ne_zero_iff.mp h).1, hq, hp⟩

lemma mul (hx : BoundedFraction u d x) (hy : BoundedFraction u e y) : BoundedFraction u (d + e) (x * y) := by
  obtain ⟨p, q, rfl, h, hp, hq⟩ := hx
  obtain ⟨p', q', rfl, h', hp', hq'⟩ := hy
  refine ⟨p * p', q * q', ?_, ?_, deg_mul hp hp', deg_mul hq hq'⟩
  · rw [div_mul_div_comm, map_mul, map_mul]
  · rw [map_mul]; exact mul_ne_zero h h'

lemma add (hx : BoundedFraction u d x) (hy : BoundedFraction u e y) : BoundedFraction u (d + e) (x + y) := by
  obtain ⟨p, q, rfl, h, hp, hq⟩ := hx
  obtain ⟨p', q', rfl, h', hp', hq'⟩ := hy
  refine ⟨p * q' + q * p', q * q', ?_, ?_, ?_, deg_mul hq hq'⟩
  · rw [div_add_div _ _ h h', map_add, map_mul, map_mul, map_mul]
  · rw [map_mul]; exact mul_ne_zero h h'
  · exact (totalDegree_add ..).trans (max_le (deg_mul hp hq') (deg_mul hq hp'))

-- A common denominator costs the sum of the individual degrees.
lemma common {s : Finset K} (hs : ∀ x ∈ s, BoundedFraction u d x) :
    ∃ q, u q ≠ 0 ∧ q.totalDegree ≤ s.card * d ∧
      ∀ x ∈ s, ∃ p, u p = u q * x ∧ p.totalDegree ≤ s.card * d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert x s hx ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨q, hq, hd, hp⟩ := ih hs.2
    obtain ⟨p', q', he, hq', hp', hd'⟩ := hs.1
    rw [Finset.card_insert_of_notMem hx, add_mul, one_mul]
    refine ⟨q * q', by rw [map_mul]; exact mul_ne_zero hq hq', deg_mul hd hd', ?_⟩
    rw [Finset.forall_mem_insert]
    refine ⟨⟨q * p', ?_, deg_mul hd hp'⟩, ?_⟩
    · rw [map_mul, map_mul, he, mul_assoc, mul_div_cancel₀ _ hq']
    intro y hy
    obtain ⟨p, he', hd''⟩ := hp y hy
    exact ⟨p * q', by rw [map_mul, map_mul, he', mul_right_comm], deg_mul hd'' hd'⟩

end BoundedFraction

/-! ## Bounded generators -/

/-- We can ensure `P G` by putting at most `c` fractions of degree at most `d` in `G`. -/
def HasBoundedGenerators (u : MvPolynomial I k →ₐ[k] K) (d c : ℕ) (P : Finset K → Prop) : Prop :=
  ∃ s : Finset K, s.card ≤ c ∧ (∀ x ∈ s, BoundedFraction u d x) ∧ ∀ G, s ⊆ G → P G

variable {c c' : ℕ} {b : ℝ}

namespace HasBoundedGenerators

variable {P P' : Finset K → Prop}

lemma free (h : ∀ G, P G) : HasBoundedGenerators u d c P :=
  ⟨∅, by simp, by simp, fun G _ => h G⟩

lemma relax (h : HasBoundedGenerators u d c P) (hd : d ≤ e) (hc : c ≤ c') : HasBoundedGenerators u e c' P :=
  let ⟨s, hl, hs, hP⟩ := h
  ⟨s, hl.trans hc, fun x hx => (hs x hx).mono hd, hP⟩

lemma imp (h : HasBoundedGenerators u d c P) (f : ∀ G, P G → P' G) : HasBoundedGenerators u d c P' :=
  let ⟨s, hl, hs, hP⟩ := h
  ⟨s, hl, hs, fun G hsub => f G (hP G hsub)⟩

lemma and (h : HasBoundedGenerators u d c P) (h' : HasBoundedGenerators u d c' P') :
    HasBoundedGenerators u d (c + c') (fun G => P G ∧ P' G) := by
  classical
  obtain ⟨s, hl, hs, hP⟩ := h
  obtain ⟨t, hl', ht, hP'⟩ := h'
  refine ⟨s ∪ t, (Finset.card_union_le ..).trans (Nat.add_le_add hl hl'), ?_, ?_⟩
  · exact fun x hx => (Finset.mem_union.mp hx).elim (hs x) (ht x)
  · intro G hsub
    rw [Finset.union_subset_iff] at hsub
    exact ⟨hP G hsub.1, hP' G hsub.2⟩

end HasBoundedGenerators

variable [Fintype I] [DecidableEq I]

/-! ## Degree growth under elementary row operations -/

section
open Matrix

def BoundedEntries (u : MvPolynomial I k →ₐ[k] K) (d : ℕ) (A : Matrix I I K) : Prop :=
  ∀ i j, BoundedFraction u d (A i j)

/-- At step m, A is the current matrix, B the accumulated left multiplier.
We can still recover M from A by a list of elementary matrices. -/
def BoundedRowReduction (u : MvPolynomial I k →ₐ[k] K) (d : ℕ) (b : ℝ) (M : Matrix I I K)
    (m : ℕ) (A : Matrix I I K) : Prop :=
  BoundedEntries u (3 ^ m * d) A ∧
    ∃ (B : Matrix I I K) (ls : List (Matrix I I K)),
      B * M = A ∧ BoundedEntries u (3 ^ m * d) B ∧
      ls.length = m ∧ ls.prod * A = M ∧
      HasBoundedGenerators u (3 ^ m * d) (2 * m) (fun G => ∀ E ∈ ls, SmallMatrix k G b E)

variable {M A : Matrix I I K} {m : ℕ}

lemma BoundedRowReduction.start (h : BoundedEntries u d M) : BoundedRowReduction u d b M 0 M := by
  unfold BoundedRowReduction
  rw [pow_zero, one_mul]
  refine ⟨h, 1, [], one_mul _, ?_, rfl, one_mul _, .free (by simp)⟩
  intro i j
  rw [Matrix.one_apply]
  split
  · exact BoundedFraction.one
  · exact BoundedFraction.zero

lemma BoundedRowReduction.step (h : BoundedRowReduction u d b M m A) {T E : Matrix I I K} (he : E * T = 1)
    (hmul : ∀ B, BoundedEntries u (3 ^ m * d) B → BoundedEntries u (3 * (3 ^ m * d)) (T * B))
    (hcost : HasBoundedGenerators u (3 ^ m * d) 2 (fun G => SmallMatrix k G b E)) :
    BoundedRowReduction u d b M (m + 1) (T * A) := by
  obtain ⟨hA, B, ls, hBM, hB, hlen, hls, hbuy⟩ := h
  unfold BoundedRowReduction
  rw [pow_succ', mul_assoc, Nat.mul_succ]
  refine ⟨hmul _ hA, T * B, ls ++ [E], by rw [mul_assoc, hBM], hmul _ hB, by simp [hlen],
    ?_, ?_⟩
  · rw [List.prod_append, List.prod_singleton, mul_assoc, ← mul_assoc E, he, one_mul, hls]
  · refine ((hbuy.and hcost).relax (by omega) le_rfl).imp ?_
    rintro G ⟨hG, hE⟩ D hD
    rcases List.mem_append.mp hD with hD | hD
    · exact hG D hD
    · rwa [List.mem_singleton.mp hD]

end

/-! ## Putting the charts together -/

open Filter

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_IntegralLabels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer labels

A label encodes the original tuple, a homogenizing coordinate, the
scaled chart coordinates and auxiliary Bézout coefficients. Three
derived coordinates encode the factors in the jet identities.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian MvPolynomial

structure Frame (I A : Type) where
  Z : MvPolynomial I ℤ
  N : A → I → MvPolynomial I ℤ
  star : A
  m : ℕ
  T : ℕ

namespace Frame

variable {I A : Type} (C : Frame I A)

variable [Fintype I] [DecidableEq I]

def jac (x : I → ℤ) (a : A) : ℤ :=
  eval x (clearedJacobian C.Z (C.N a))

def j (x : I → ℤ) (a : A) : ℤ :=
  (C.jac x a) ^ C.T

end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_AlgHeight_Mv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height and size of multivariate polynomials

* `MvSize`: bound on degree, degree of the coefficient field, and
  joint affine height.
* Height of a product.
* Size of a determinant (entries with a common coefficient pool).
* From individual to joint sizes.
* Basic evaluation upper bound.
* Integer version `IntMvSize`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open MvPolynomial Real

variable {ι κ τ : Type*}

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

variable [Algebra.IsAlgebraic ℚ K]

/-! ## Reindexing -/

/-! ## Products -/

/-! ## Determinants -/

/-! ## Individual bounds -/

/-! ## Evaluation upper bounds -/

/-! ## Integer coefficients -/

structure IntMvSize (d h : ℝ) (f : MvPolynomial ι ℤ) : Prop where
  deg : f.totalDegree ≤ d
  coeff (i) : ‖MvPolynomial.coeff i f‖ ≤ exp h

namespace IntMvSize

lemma mono {d h d' h' : ℝ} {f : MvPolynomial ι ℤ}
    (hf : IntMvSize d h f) (hd : d ≤ d') (hh : h ≤ h') : IntMvSize d' h' f :=
  ⟨hf.deg.trans hd, fun i ↦ (hf.coeff i).trans (exp_le_exp.mpr hh)⟩

end IntMvSize

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Pack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
section
namespace RealTerm

-- Fixed operators, for convenient expression construction
abbrev zero : ℝ := 0
abbrev neg (a : ℝ) := -a
abbrev add (a b : ℝ) := a + b
abbrev scale (n : Nat) (a : ℝ) := n * a

end RealTerm
end
end

namespace Pack
open RealTerm

@[expose] def up (b d : Nat) : Nat := Nat.mul b.succ d

inductive Slots (b : Nat) : Nat → Type where
  | nil : Slots b 1
  | cons (d : Nat) (x : ℝ) (s : Slots b d) : Slots b (up b d)

variable {b c : Nat}

/-- There are integer coefficients of modulus ≤ m such that the linear
form evaluates to x in this environment, and evaluates to z at the
corresponding powers of the base b + 1. -/
def Reps {c : Nat} (s : Slots b c) (m : Nat) (x : ℝ) (z : ℤ) : Prop :=
  match s with
  | .nil => x = 0 ∧ z = 0
  | .cons d y t => ∃ a : ℤ, |a| ≤ m ∧ Reps t m (x - a * y) (z - a * d)

theorem reps_zero (s : Slots b c) (m : Nat) : Reps s m 0 0 := by
  induction s with
  | nil => simp [Reps]
  | cons d y t ih => rw [Reps]; exact ⟨0, by simp, by simpa⟩

theorem reps_add (s : Slots b c) (m n : Nat) (x x' : ℝ) (z z' : ℤ)
    (h : Reps s m x z) (k : Reps s n x' z') :
    Reps s (m + n) (x + x') (z + z') := by
  induction s generalizing x x' z z' with
  | nil =>
    simp only [Reps] at *
    simp [h.1, h.2, k.1, k.2]
  | cons d y t ih =>
    rw [Reps] at h k ⊢
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨a', ha', k⟩ := k
    refine ⟨a + a', ?_, ?_⟩
    · rw [Nat.cast_add]
      exact (abs_add_le ..).trans (add_le_add ha ha')
    · rw [Int.cast_add, add_mul, add_mul, add_sub_add_comm, add_sub_add_comm z]
      exact ih _ _ _ _ h k

theorem digits (s : Slots b c) (m : Nat) (hm : m ≤ b) (x : ℝ) (z : ℤ)
    (h : Reps s m x z) :
    |z| < c ∧ (z = 0 → x = 0) := by
  induction s generalizing x z with
  | nil =>
    rw [Reps] at h
    simp [h.1, h.2]
  | cons d y t ih =>
    rw [Reps] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨hsmall, hzero⟩ := ih _ _ h
    constructor
    · calc |z|
        _ ≤ |z - a * d| + |a * d| := by simpa using abs_add_le (z - a * d) (a * d)
        _ < d + (b : ℤ) * d := by
          refine add_lt_add_of_lt_of_le hsmall ?_
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
          exact mul_le_mul_of_nonneg_right (ha.trans (by exact_mod_cast hm)) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
        _ = _ := by
          change _ = ((b.succ * d : Nat) : ℤ)
          simp [add_mul, add_comm]
    · intro hz
      rw [hz, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)] at hsmall
      have : a = 0 := by
        by_contra h
        exact hsmall.not_ge (le_mul_of_one_le_left (by simp) (by have := abs_pos.mpr h; omega))
      simpa [hz, this] using hzero

structure Env where
  b : Nat
  cap : Nat
  slots : Slots b cap

def Word (e : Env) (x : ℝ) (k : Nat) : Prop :=
  ∃ (m : Nat) (z : ℤ), Reps e.slots m x z ∧
    (e.cap : ℤ) ∣ k - z ∧ m * e.cap ≤ k

@[expose] def check (b c k : Nat) : Bool :=
  Nat.ble k.succ (up b c) && Nat.beq (Nat.mod k c) 0

theorem decode (e : Env) (x : ℝ) (k : Nat) (h : Word e x k)
    (hk : check e.b e.cap k = true) : x = 0 := by
  obtain ⟨m, z, r, d, hm⟩ := h
  unfold check at hk
  rw [Bool.and_eq_true] at hk
  have hk' : k < e.b.succ * e.cap := Nat.le_of_ble_eq_true hk.1
  have hdiv : e.cap ∣ k := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hk.2)
  obtain ⟨hz, h⟩ := digits e.slots m
    (Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_right' (hm.trans_lt hk'))) x z r
  have dz : (e.cap : ℤ) ∣ z := by
    simpa using dvd_sub (show (e.cap : ℤ) ∣ (k : ℤ) by exact_mod_cast hdiv) d
  apply h
  by_contra h
  exact hz.not_ge (Int.le_of_dvd (abs_pos.mpr h)
    (by rcases abs_choice z with e|e <;> simpa [e]))

def Suffix (s : Slots b c) {d : Nat} (t : Slots b d) : Prop :=
  d ≤ c ∧ ∀ m x z, Reps t m x z → Reps s m x z

theorem full (b c : Nat) (s : Slots b c) : Suffix s s :=
  ⟨le_rfl, fun _ _ _ => id⟩

theorem smaller (b d : Nat) : d ≤ up b d :=
  Nat.le_mul_of_pos_left d (Nat.succ_pos b)

@[expose] def pos (c d : Nat) := Nat.add (Nat.add c c) d
@[expose] def neg (c d : Nat) := Nat.sub (Nat.add c c) d

section
variable (b c : Nat) (s : Slots b c) (d : Nat) (x : ℝ) (t : Slots b d)
variable (h : Suffix s (.cons d x t))
include h

theorem tail : Suffix s t :=
  ⟨(smaller b d).trans h.1, fun m y z r => h.2 m y z (by
    rw [Reps]; exact ⟨0, by simp, by simpa⟩)⟩

theorem atomP : Word ⟨b, c, s⟩ x (pos c d) := by
  refine ⟨1, d, h.2 1 x d ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c + d : Nat) : ℤ) - d
    rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c + d; omega

theorem atomM : Word ⟨b, c, s⟩ (RealTerm.neg x) (neg c d) := by
  have := (smaller b d).trans h.1
  refine ⟨1, -d, h.2 1 (-x) (-d) ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨-1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c - d : Nat) : ℤ) - -d
    rw [Nat.cast_sub (by omega), sub_neg_eq_add, sub_add_cancel, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c - d; omega

end

section
variable (e : Env)

theorem zeroP : Word e RealTerm.zero 0 :=
  ⟨0, 0, reps_zero _ _, by simp, by simp⟩

theorem zeroM : Word e (RealTerm.neg RealTerm.zero) 0 := by
  rw [RealTerm.neg, RealTerm.zero, neg_zero]; exact zeroP e

theorem addP (x y : ℝ) (k l : Nat) (h : Word e x k) (g : Word e y l) :
    Word e (add x y) (Nat.add k l) := by
  obtain ⟨m, z, r, d, b⟩ := h
  obtain ⟨n, z', r', d', b'⟩ := g
  refine ⟨m + n, z + z', reps_add _ _ _ _ _ _ _ r r', ?_, ?_⟩
  · change _ ∣ ((k + l : Nat) : ℤ) - _
    rw [Nat.cast_add, add_sub_add_comm]
    exact dvd_add d d'
  · rw [add_mul]
    exact Nat.add_le_add b b'

theorem addM (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e (RealTerm.neg y) l) :
    Word e (RealTerm.neg (add x y)) (Nat.add k l) := by
  rw [RealTerm.neg, add, neg_add]
  exact addP e _ _ k l h g

theorem scaleP (x : ℝ) (k n : Nat) (h : Word e x k) :
    Word e (scale n x) (Nat.mul n k) := by
  change Word e (n * x) (n * k)
  induction n with
  | zero => simpa using zeroP e
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact addP e _ _ _ _ ih h

theorem scaleM (x : ℝ) (k n : Nat) (h : Word e (RealTerm.neg x) k) :
    Word e (RealTerm.neg (scale n x)) (Nat.mul n k) := by
  simpa using scaleP e (-x) k n h

/-- A word of score k is nonnegative (positive if s). -/
def Pass (k : Nat) (s : Bool) : Prop :=
  ∃ x, Word e x k ∧ (bif s then 0 < x else 0 ≤ x)

section
variable (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e y l)
include h g

theorem ofLE (p : x ≤ y) : Pass e (Nat.add k l) false :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 ≤ -x + y; simpa using add_le_add_right p (-x)⟩

theorem ofLT (p : x < y) : Pass e (Nat.add k l) true :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 < -x + y; simpa using add_lt_add_right p (-x)⟩

theorem ofEq (p : x = y) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.le

theorem ofEqRev (p : y = x) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.ge

end

theorem sum (k l : Nat) (s t : Bool) (h : Pass e k s) (g : Pass e l t) :
    Pass e (Nat.add k l) (s || t) := by
  obtain ⟨x, r, p⟩ := h
  obtain ⟨y, r', p'⟩ := g
  refine ⟨x + y, addP e _ _ _ _ r r', ?_⟩
  cases s <;> cases t
  · exact add_nonneg p p'
  · exact add_pos_of_nonneg_of_pos p p'
  · exact add_pos_of_pos_of_nonneg p p'
  · exact add_pos p p'

theorem mul (k : Nat) (s : Bool) (n : Nat) (h : Pass e k s) :
    Pass e (Nat.mul n.succ k) s := by
  obtain ⟨x, r, p⟩ := h
  refine ⟨_, scaleP e x k n.succ r, ?_⟩
  have pos : (0:ℝ) < n.succ := Nat.cast_pos.mpr n.succ_pos
  cases s
  · exact mul_nonneg pos.le p
  · exact mul_pos pos p

end

section
variable (b c : Nat) (slots : Slots b c)

theorem finish (k : Nat) (h : Pass ⟨b, c, slots⟩ k true)
    (d : check b c k = true) : False := by
  obtain ⟨x, r, p⟩ := h
  exact (show 0 < x from p).ne' (decode _ x k r d)

variable (k : Nat) (x y : ℝ) (kx ky : Nat)
variable (hx : Word ⟨b, c, slots⟩ x kx) (hy : Word ⟨b, c, slots⟩ (RealTerm.neg y) ky)
variable (n : Nat) (d : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true)
include hx hy d

theorem concludeLE (s : Bool) (h : Pass ⟨b, c, slots⟩ k s) : x ≤ y := by
  by_contra! p
  cases s <;> exact finish b c slots _
    (sum _ _ _ _ true h (mul _ _ true n (ofLT _ _ _ _ _ hy hx p))) d

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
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

def den (binary : Bool) : ℝ := bif binary then Real.log 2 else 1

@[expose] def L (binary : Bool) (x : ℝ) : ℝ :=
  bif binary then Real.logb 2 x else Real.log x

theorem L_eq (b : Bool) (x : ℝ) : L b x = Real.log x / den b := by
  cases b
  · simp [L, den]
  · rfl

variable {b : Bool} {x y : ℝ}

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

section
def sgn (neg : Bool) (x : ℝ) : ℝ := bif neg then -x else x
end

local infixl:65 " +ₗ " => RealTerm.add
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem one_rule : (0 : ℝ) < 1 := by norm_num

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

def Scale (z x : ℝ) (s : Bool) (n d : Nat) : Prop := z = sgn s ((n : ℝ) / d * x)

namespace Scale

theorem logTwo : Scale (L true 2) 1 false 1 1 := by norm_num [Scale, sgn, L_eq, den]

theorem nat (n : Nat) : Scale n 1 false n 1 := by simp [Scale, sgn]

@[expose] def coeff (n : Nat) (x : ℝ) := bif n.beq 1 then x else n ⋆ₗ x

theorem coeff_eq (n : Nat) (x : ℝ) : coeff n x = n * x := by
  by_cases h : n = 1
  · simp [h]; rfl
  · have : n.beq 1 = false := Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
    rw [coeff, this]; rfl

theorem linear (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n (d + 1)) :
    coeff (d + 1) z = sgn s (coeff n x) := by
  unfold Scale at h
  rw [coeff_eq, h, coeff_eq]
  cases s <;> simp only [sgn, Bool.cond_true, Bool.cond_false, mul_neg, ← mul_assoc,
    mul_div_cancel₀ _ (show ((d + 1 : Nat):ℝ) ≠ 0 by positivity)]

def K (b : Bool) (n d : Nat) := L b ((n : ℝ) / d)

theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

theorem Lsign (s : Bool) (x : ℝ) : L b (sgn s x) = L b x := by
  cases s <;> simp [sgn, L_neg]

theorem liftUnit (b : Bool) (z : ℝ) (s : Bool) (n d : Nat) (h : Scale z 1 s n d) :
    L b z = K b n d := by
  unfold Scale at h
  rw [h, Lsign, mul_one, K]

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

theorem Kpow (b : Bool) (n k : Nat) :
    L b ↑(n ^ k : Nat) = k ⋆ₗ K b n 1 := by
  simp [K, L_eq, Real.log_pow, RealTerm.scale, mul_div_assoc]

theorem Kproduct (b : Bool) (n k u v : Nat) (e : n.beq (u ^ k * v) = true)
    (p : ((1 : Nat).ble u && (1 : Nat).ble v) = true) :
    K b n 1 = (k ⋆ₗ K b u 1) +ₗ K b v 1 := by
  have hu : 0 < ((u ^ k : Nat):ℝ) := by rw [Nat.cast_pow]; exact pow_pos (pos p).1 _
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Nat.cast_mul, L_mul hu.ne' (pos p).2.ne', Kpow]
  simp [K, RealTerm.add]

end Scale

theorem npowLog (b : Bool) (x : ℝ) (n : ℕ) :
    L b (x ^ n) = (n : ℝ) * L b x := by
  rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]

theorem npowLit (b : Bool) (x : ℝ) (n : ℕ) (hn : Nat.ble 1 n = true) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n ⋆ₗ L b x) ∧
    (0 ≤ x → x ≤ 0 → x ^ n = 0) :=
  ⟨fun p => pow_nonneg p n, fun p => pow_pos p n, npowLog b x n,
    fun p q => by rw [le_antisymm q p, zero_pow (show 0 < n from Nat.le_of_ble_eq_true hn).ne']⟩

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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

-- Plain comparisons, including negated comparisons (for goals)
theorem realNLe (a b : ℝ) (h : ¬a ≤ b) : b < a := lt_of_not_ge h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ844VE.Transcendence_MatrixApprox_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approximation modulo low rank: shared definitions

`Near r h A B` means the matrices over a normed field differ by
a sum of a matrix of rank at most `r` and a matrix with entries of
norm at most `exp h`. No norm bound on the low rank part is required.

Absolute rather than relative rank; natural logs throughout. Keep
track that a sum over `d` terms may cost `Real.log d` in norm.

`Coord m n K` packages a change of coordinates from `n` to `m`.
`piKronecker` is the finite family variant of the Kronecker product.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

variable {m n K : Type*}

/-- Entrywise bound in log scale. -/
def MatSmall [Norm K] (h : ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ Real.exp h

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_MatrixApprox_Det
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Determinant and inverse bounds -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {n K : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n K} {h : ℝ}

section
variable [NormedCommRing K] [NormMulClass K] [Nontrivial K]

theorem MatSmall.norm_det_le (ha : MatSmall h A) :
    ‖A.det‖ ≤ exp (Fintype.card n * (log (Fintype.card n) + h)) := by
  refine le_trans (Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue
    (norm : K → ℝ)) ha) ?_
  rw [nsmul_eq_mul, Real.exp_nat_mul, Real.exp_add, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) (Real.le_exp_log _) _)
  exact_mod_cast Nat.factorial_le_pow _

end

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size bounds for the labels

Uniform polynomial bounds in the Witt length control the log sizes of
the auxiliary coordinates. The same estimate applies to the target
and to lifts at a smaller scale.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry.Jacobian
open Real (exp log)

/-- Log size bound. -/
@[expose] def Short (r : ℝ) (z : ℤ) : Prop := ‖z‖ ≤ exp r

variable {r s n : ℝ} {I : Type} [Fintype I]

namespace Short

variable {a b : ℤ}

lemma mono (ha : Short r a) (h : r ≤ s) : Short s a :=
  le_trans ha (Real.exp_le_exp.mpr h)

lemma pow (ha : Short r a) (k : ℕ) : Short (k * r) (a ^ k) := by
  rw [Short, Real.exp_nat_mul, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ha k

lemma sub (ha : Short r a) (hb : Short r b) : Short (r + 1) (a - b) := by
  refine (norm_sub_le ..).trans ((add_le_add ha hb).trans ?_)
  rw [Real.exp_add, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos r).le

end Short

namespace Frame

variable {A : Type} [Fintype A] (C : Frame I A)

/-- Coarse parameters and size of the polynomials in the frame. -/
structure Bounds (n r : ℝ) : Prop where
  n0 : 10 ≤ n
  ci : Fintype.card I ≤ n
  ca : Fintype.card A ≤ n
  long : n ^ 10 ≤ C.m
  scale : C.T = C.m ^ 3
  one : 1 ≤ r
  den : IntMvSize n r C.Z
  num : ∀ a i, IntMvSize n r (C.N a i)

variable {C}

namespace Bounds

local notation "M" => (C.m : ℝ)

lemma mono (h : C.Bounds n r) (hrs : r ≤ s) : C.Bounds n s :=
  { h with
    one := h.one.trans hrs
    den := h.den.mono le_rfl hrs
    num a i := (h.num a i).mono le_rfl hrs }

lemma n_le (h : C.Bounds n r) : n ≤ M :=
  (le_self_pow₀ (by linarith only [h.n0]) (by decide)).trans h.long

variable (h : C.Bounds n r) {x : I → ℤ}
include h

-- Common coarse bounds for chart evaluations.
omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_0 :
    OfNat.{0} Real (nat_lit 1) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 337))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_20 :
    OfNat.{0} Real (nat_lit 10) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_28 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_29 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_30 :
    (I : Type) → Fintype.{0} I → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @Fintype.card.{0} I ec_h0

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_36 :
    Real → Real :=
  fun (r : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_40 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_42 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 10) → OfNat.{0} Real (nat_lit 10) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 10)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_52 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_55 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_56 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70991_4962_1_31

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70991_4962_1_32

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_59 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_2

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_4

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_45

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_66 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_9

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_14

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_69 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_71 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec70991_4962_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70991_4962_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec70991_4962_1_31

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec70991_4962_1_8

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_74 :
    Real :=
  ec70991_4962_1_0 (@One.toOfNat1.{0} Real Real.instOne)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_76 :
    @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70991_4962_1_50

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_81 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_4962_1_28 (ec70991_4962_1_30 I ec_h0)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_68

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_87 :
    Real → Real → Real :=
  ec70991_4962_1_52 (@instHMul.{0} Real Real.instMul)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70991_4962_1_58

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_93 :
    Real → Real → Real :=
  ec70991_4962_1_56 (@instHAdd.{0} Real Real.instAdd)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_64

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_67

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_96 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_28 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec70991_4962_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70991_4962_1_57

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_62

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_60

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_107 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_81 I ec_h0)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_4962_1_74

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_101

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_115 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) (nat_lit 1) ec70991_4962_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42928))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_118 :
    Real → Real → Real :=
  fun (r n : Real) ↦ ec70991_4962_1_93 r n

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_95

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_94

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) (nat_lit 1) ec70991_4962_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13200))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_127 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_96 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_4962_1_96 I A C) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_96 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_4962_1_96 I A C) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_4962_1_96 I A C) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_96 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_96 I A C) → @LE.le.{0} Real Real.instLE (ec70991_4962_1_96 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_4962_1_96 I A C) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec70991_4962_1_96 I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_100

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec70991_4962_1_47 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec70991_4962_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_86

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_137 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_96 I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_114

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_136

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) (nat_lit 1) ec70991_4962_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21136))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_128

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) (nat_lit 1) ec70991_4962_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17040))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec70991_4962_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_155 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_4962_1_77 ec70991_4962_1_47

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_119

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_122

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_158 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70991_4962_1_137 I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_165 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_141

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_156

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_142

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_149

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_157

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_182 :
    Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_4962_1_87 (ec70991_4962_1_81 I ec_h0) n

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_169

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_177

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_174

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_173

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_171

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_194 :
    Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_182 n I ec_h0)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_189

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_184

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_186

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_185

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_202 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70991_4962_1_31) :=
  fun (n : Real) ↦ ec70991_4962_1_71 n ec70991_4962_1_153

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_190

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_204 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_96 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_4962_1_96 I A C) ec70991_4962_1_66)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_4962_1_96 I A C) ec70991_4962_1_66)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_4962_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_96 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_96 I A C) → @LE.le.{0} Real Real.instLE (ec70991_4962_1_96 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_4962_1_96 I A C) ec70991_4962_1_66) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_4962_1_127 I A C ec70991_4962_1_66 (@Eq.refl.{1} Bool Bool.true)).2

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_205 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_96 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_4962_1_96 I A C) ec70991_4962_1_59)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_4962_1_96 I A C) ec70991_4962_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_4962_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_96 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_96 I A C) → @LE.le.{0} Real Real.instLE (ec70991_4962_1_96 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_4962_1_96 I A C) ec70991_4962_1_59) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_4962_1_127 I A C ec70991_4962_1_59 (@Eq.refl.{1} Bool Bool.true)).2

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70991_4962_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec70991_4962_1_32 ec70991_4962_1_50 ec70991_4962_1_135

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_210 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_4962_1_96 I A C) ec70991_4962_1_66)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_4962_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_96 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_4962_1_204 I A C).2.1

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_211 :
    Real :=
  ec70991_4962_1_20 (ec70991_4962_1_42 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_214 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_55 (ec70991_4962_1_40 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_4962_1_96 I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_203

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_197

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_199

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_196

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) ec70991_4962_1_2 ec70991_4962_1_53 ec70991_4962_1_151

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) ec70991_4962_1_9 ec70991_4962_1_74 ec70991_4962_1_126

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) ec70991_4962_1_4 ec70991_4962_1_53 ec70991_4962_1_145

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec70991_4962_1_14 ec70991_4962_1_74 ec70991_4962_1_115

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_218

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_229 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec70991_4962_1_69 ec70991_4962_1_76)))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_221

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_217

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_220

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_235 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_4962_1_211

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_233

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_228

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_230

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_231

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_252 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_214 I A C ec70991_4962_1_59

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_253 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_214 I A C ec70991_4962_1_66

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_254 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec70991_4962_1_99 (ec70991_4962_1_202 n)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_245

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_240

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_242

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_270 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_4962_1_211) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec70991_4962_1_211 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_271 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_252 I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_272 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_253 I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_259

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_263

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_283

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_280

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_299 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70991_4962_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec70991_4962_1_58 ec70991_4962_1_47 ec70991_4962_1_206

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_302 :
    Real → Real → (I : Type) → Fintype.{0} I → Real :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_4962_1_93 (ec70991_4962_1_182 n I ec_h0) (ec70991_4962_1_118 r n)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_305 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_295

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_306 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_295

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_307 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_272 I A C) (ec70991_4962_1_36 r)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_309 :
    Nat :=
  ec70991_4962_1_306 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) ec70991_4962_1_67 ec70991_4962_1_50 ec70991_4962_1_224

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_316 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec70991_4962_1_68 ec70991_4962_1_50 ec70991_4962_1_227

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) ec70991_4962_1_62 ec70991_4962_1_50 ec70991_4962_1_226

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_323 :
    Nat :=
  ec70991_4962_1_305 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_324 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_87 (ec70991_4962_1_253 I A C) r

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_325 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70991_4962_1_229) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec70991_4962_1_74)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70991_4962_1_229 ec70991_4962_1_74 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_327 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_87 (ec70991_4962_1_252 I A C) r

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_328 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_4962_1_323

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_334 :
    Nat :=
  ec70991_4962_1_306 ec70991_4962_1_4

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_343 :
    Nat :=
  ec70991_4962_1_305 ec70991_4962_1_4

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_346 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_324 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_347 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_327 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_349 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec70991_4962_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec70991_4962_1_8 ec70991_4962_1_229 ec70991_4962_1_129

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_352 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70991_4962_1_31) :=
  ec70991_4962_1_71 ec70991_4962_1_211 ec70991_4962_1_153

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_357 :
    Nat :=
  ec70991_4962_1_306 ec70991_4962_1_62

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_358 :
    Nat :=
  ec70991_4962_1_305 ec70991_4962_1_62

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_362 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) ec70991_4962_1_60 ec70991_4962_1_111 ec70991_4962_1_222

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_366 :
    Nat :=
  ec70991_4962_1_19 ec70991_4962_1_328

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_368 :
    Nat :=
  ec70991_4962_1_305 ec70991_4962_1_100

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_370 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_4962_1_357

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_371 :
    Nat :=
  ec70991_4962_1_306 ec70991_4962_1_100

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_383 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_392 :
    Nat :=
  ec70991_4962_1_305 ec70991_4962_1_128

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_397 :
    Nat :=
  ec70991_4962_1_306 ec70991_4962_1_128

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_400 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_4962_1_368

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_405 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_87 n (ec70991_4962_1_327 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_411 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_4962_1_397

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_424 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70991_4962_1_73 ec70991_4962_1_349

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_425 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec70991_4962_1_99 ec70991_4962_1_352

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_427 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_405 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_436 :
    Nat :=
  ec70991_4962_1_305 ec70991_4962_1_174

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_439 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_100) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) ec70991_4962_1_100 ec70991_4962_1_47 ec70991_4962_1_320

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_442 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) (nat_lit 1)) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) (nat_lit 1) (ec70991_4962_1_405 r n I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_452 :
    Nat :=
  ec70991_4962_1_305 ec70991_4962_1_199

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_456 :
    Nat :=
  ec70991_4962_1_306 ec70991_4962_1_199

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_101) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) ec70991_4962_1_101 ec70991_4962_1_50 ec70991_4962_1_362

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_460 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_95) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) ec70991_4962_1_95 (ec70991_4962_1_137 I A C) ec70991_4962_1_313

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_464 :
    Nat :=
  Nat.mul (nat_lit 4) ec70991_4962_1_456

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_467 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_4962_1_452

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_468 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_86) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec70991_4962_1_86 (ec70991_4962_1_137 I A C) ec70991_4962_1_316

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_473 :
    Nat :=
  ec70991_4962_1_305 ec70991_4962_1_233

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_486 :
    Nat :=
  ec70991_4962_1_306 ec70991_4962_1_259

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_491 :
    Nat :=
  ec70991_4962_1_306 ec70991_4962_1_280

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_493 :
    Nat :=
  ec70991_4962_1_305 ec70991_4962_1_280

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_499 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_114) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) ec70991_4962_1_114 ec70991_4962_1_47 ec70991_4962_1_458

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_501 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_45) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec70991_4962_1_45 (ec70991_4962_1_182 n I ec_h0) (ec70991_4962_1_442 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_502 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_119) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) ec70991_4962_1_119 ec70991_4962_1_47 (ec70991_4962_1_460 I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_510 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_136) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec70991_4962_1_136 ec70991_4962_1_111 (ec70991_4962_1_468 I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_514 :
    Nat :=
  Nat.add ec70991_4962_1_309 ec70991_4962_1_392

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_524 :
    Nat :=
  ec70991_4962_1_19 ec70991_4962_1_514

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_526 :
    Nat :=
  Nat.add ec70991_4962_1_397 ec70991_4962_1_358

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_528 :
    Nat :=
  Nat.add ec70991_4962_1_370 ec70991_4962_1_371

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_128) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) ec70991_4962_1_128 ec70991_4962_1_229 ec70991_4962_1_439

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_533 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_93 (ec70991_4962_1_302 r n I ec_h0) (ec70991_4962_1_405 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_538 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_526

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_546 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_64) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec70991_4962_1_64 (ec70991_4962_1_118 r n) (ec70991_4962_1_501 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_549 :
    Nat :=
  Nat.add ec70991_4962_1_411 ec70991_4962_1_400

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_558 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_142) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec70991_4962_1_142 ec70991_4962_1_47 (ec70991_4962_1_510 I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_569 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_94) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec70991_4962_1_94 n (ec70991_4962_1_546 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_574 :
    Nat :=
  Nat.add ec70991_4962_1_334 ec70991_4962_1_493

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_577 :
    Nat :=
  Nat.add ec70991_4962_1_464 ec70991_4962_1_436

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_580 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_574

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_582 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_577

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_585 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_141) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) ec70991_4962_1_141 ec70991_4962_1_229 ec70991_4962_1_499

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_586 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_156) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) ec70991_4962_1_156 ec70991_4962_1_229 (ec70991_4962_1_502 I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_595 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_122) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec70991_4962_1_122 r (ec70991_4962_1_569 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_600 :
    Nat :=
  Nat.add ec70991_4962_1_486 ec70991_4962_1_467

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_604 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_600

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_606 :
    Nat :=
  Nat.add ec70991_4962_1_528 ec70991_4962_1_343

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_607 :
    Nat :=
  Nat.add ec70991_4962_1_491 ec70991_4962_1_473

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_611 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_606

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_612 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_607

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_619 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_171) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) ec70991_4962_1_171 (ec70991_4962_1_29 n) (ec70991_4962_1_586 I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_623 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_173) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec70991_4962_1_173 ec70991_4962_1_229 (ec70991_4962_1_558 I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_624 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_149) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) ec70991_4962_1_149 (ec70991_4962_1_346 r I A C) ec70991_4962_1_529

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_634 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_189) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec70991_4962_1_189 (ec70991_4962_1_29 n) (ec70991_4962_1_623 I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_640 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_169) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) ec70991_4962_1_169 (ec70991_4962_1_346 r I A C) ec70991_4962_1_585

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_641 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_157) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec70991_4962_1_157 (ec70991_4962_1_324 r I A C) (ec70991_4962_1_595 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_651 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_174) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) ec70991_4962_1_174 (ec70991_4962_1_272 I A C) (ec70991_4962_1_624 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_654 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_190) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) ec70991_4962_1_190 (ec70991_4962_1_346 r I A C) (ec70991_4962_1_619 n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_660 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_186) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) ec70991_4962_1_186 (ec70991_4962_1_36 r) (ec70991_4962_1_651 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_662 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_184) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) ec70991_4962_1_184 (ec70991_4962_1_272 I A C) (ec70991_4962_1_640 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_664 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_196) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec70991_4962_1_196 (ec70991_4962_1_346 r I A C) (ec70991_4962_1_634 n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_665 :
    Nat :=
  Nat.add ec70991_4962_1_549 ec70991_4962_1_612

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_667 :
    Nat :=
  Nat.add ec70991_4962_1_582 ec70991_4962_1_604

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_669 :
    Nat :=
  Nat.add ec70991_4962_1_580 ec70991_4962_1_611

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_670 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_203) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) ec70991_4962_1_203 ec70991_4962_1_235 (ec70991_4962_1_654 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_672 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_197) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) ec70991_4962_1_197 (ec70991_4962_1_36 r) (ec70991_4962_1_662 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_673 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_199) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) ec70991_4962_1_199 (ec70991_4962_1_137 I A C) (ec70991_4962_1_660 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_675 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_221) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec70991_4962_1_221 ec70991_4962_1_235 (ec70991_4962_1_664 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_678 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_177) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec70991_4962_1_177 (ec70991_4962_1_533 r n I ec_h0 A C) (ec70991_4962_1_641 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_679 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_218) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) ec70991_4962_1_218 (ec70991_4962_1_137 I A C) (ec70991_4962_1_672 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_684 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_217) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) ec70991_4962_1_217 (ec70991_4962_1_272 I A C) (ec70991_4962_1_670 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_686 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_228) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) ec70991_4962_1_228 (ec70991_4962_1_29 n) (ec70991_4962_1_679 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_688 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_220) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) ec70991_4962_1_220 (ec70991_4962_1_427 r n I A C) (ec70991_4962_1_673 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_689 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) ec70991_4962_1_231) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) ec70991_4962_1_231 (ec70991_4962_1_36 r) (ec70991_4962_1_684 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_691 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_230) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec70991_4962_1_230 (ec70991_4962_1_272 I A C) (ec70991_4962_1_675 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_692 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec70991_4962_1_185) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec70991_4962_1_185 (ec70991_4962_1_302 r n I ec_h0) (ec70991_4962_1_678 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_694 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_233) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) ec70991_4962_1_233 (ec70991_4962_1_29 n) (ec70991_4962_1_688 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_698 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_700 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_719 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_242) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) ec70991_4962_1_242 (ec70991_4962_1_194 n I ec_h0) (ec70991_4962_1_686 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_721 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) ec70991_4962_1_245) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) ec70991_4962_1_245 (ec70991_4962_1_36 r) (ec70991_4962_1_691 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_725 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_736 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_263) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) ec70991_4962_1_263 (ec70991_4962_1_107 I ec_h0) (ec70991_4962_1_719 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_738 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_240) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) ec70991_4962_1_240 (ec70991_4962_1_347 r I A C) (ec70991_4962_1_694 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_740 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) ec70991_4962_1_283) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) ec70991_4962_1_283 ec70991_4962_1_235 (ec70991_4962_1_736 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_742 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_259) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) ec70991_4962_1_259 (ec70991_4962_1_271 I A C) (ec70991_4962_1_738 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_744 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_759 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) ec70991_4962_1_280) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) ec70991_4962_1_280 ec70991_4962_1_235 (ec70991_4962_1_742 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_760 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_761 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) d t :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_762 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_763 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_295 d) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_764 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21136) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21136) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21136) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_295 d) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_765 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_4962_1_760 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_766 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_4962_1_760 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_767 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_4962_1_760 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_768 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_4962_1_760 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_770 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_4962_1_760 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_771 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_4962_1_760 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_773 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_4962_1_760 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_797 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_280 (ec70991_4962_1_742 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_761 r n I A C ec70991_4962_1_280 ec70991_4962_1_235 (ec70991_4962_1_742 r n I A C) (ec70991_4962_1_762 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_805 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_259 (ec70991_4962_1_738 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_761 r n I A C ec70991_4962_1_259 (ec70991_4962_1_271 I A C) (ec70991_4962_1_738 r n I A C) (ec70991_4962_1_797 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_814 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_240 (ec70991_4962_1_694 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_761 r n I A C ec70991_4962_1_240 (ec70991_4962_1_347 r I A C) (ec70991_4962_1_694 r n I A C) (ec70991_4962_1_805 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_827 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_233 (ec70991_4962_1_688 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_761 r n I A C ec70991_4962_1_233 (ec70991_4962_1_29 n) (ec70991_4962_1_688 r n I A C) (ec70991_4962_1_814 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_834 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_220 (ec70991_4962_1_673 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_761 r n I A C ec70991_4962_1_220 (ec70991_4962_1_427 r n I A C) (ec70991_4962_1_673 r I A C) (ec70991_4962_1_827 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_838 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_199 (ec70991_4962_1_660 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_761 r n I A C ec70991_4962_1_199 (ec70991_4962_1_137 I A C) (ec70991_4962_1_660 r I A C) (ec70991_4962_1_834 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_839 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C)) (ec70991_4962_1_137 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_295 ec70991_4962_1_199) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_764 r n I A C ec70991_4962_1_199 (ec70991_4962_1_137 I A C) (ec70991_4962_1_660 r I A C) (ec70991_4962_1_834 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_842 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_186 (ec70991_4962_1_651 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_761 r n I A C ec70991_4962_1_186 (ec70991_4962_1_36 r) (ec70991_4962_1_651 r I A C) (ec70991_4962_1_838 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_846 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_174 (ec70991_4962_1_624 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_761 r n I A C ec70991_4962_1_174 (ec70991_4962_1_272 I A C) (ec70991_4962_1_624 r I A C) (ec70991_4962_1_842 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_849 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_149 ec70991_4962_1_529 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_761 r n I A C ec70991_4962_1_149 (ec70991_4962_1_346 r I A C) ec70991_4962_1_529 (ec70991_4962_1_846 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_851 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_4962_1_229) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_295 ec70991_4962_1_128) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_763 r n I A C ec70991_4962_1_128 ec70991_4962_1_229 ec70991_4962_1_439 (ec70991_4962_1_849 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_852 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C)) ec70991_4962_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_295 ec70991_4962_1_128) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_764 r n I A C ec70991_4962_1_128 ec70991_4962_1_229 ec70991_4962_1_439 (ec70991_4962_1_849 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_853 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_128 ec70991_4962_1_439 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_761 r n I A C ec70991_4962_1_128 ec70991_4962_1_229 ec70991_4962_1_439 (ec70991_4962_1_849 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_855 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_100 ec70991_4962_1_320 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_761 r n I A C ec70991_4962_1_100 ec70991_4962_1_47 ec70991_4962_1_320 (ec70991_4962_1_853 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_856 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_62 ec70991_4962_1_226 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_761 r n I A C ec70991_4962_1_62 ec70991_4962_1_50 ec70991_4962_1_226 (ec70991_4962_1_855 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_857 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C) ec70991_4962_1_4 ec70991_4962_1_145 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_761 r n I A C ec70991_4962_1_4 ec70991_4962_1_53 ec70991_4962_1_145 (ec70991_4962_1_856 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_860 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_4962_1_74) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_295 (nat_lit 1)) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_763 r n I A C (nat_lit 1) ec70991_4962_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21136)) (ec70991_4962_1_857 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_861 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C)) ec70991_4962_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_295 (nat_lit 1)) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_764 r n I A C (nat_lit 1) ec70991_4962_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21136)) (ec70991_4962_1_857 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_867 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_4962_1_47) ec70991_4962_1_371 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_4962_1_77 ec70991_4962_1_47)) (Nat.add ec70991_4962_1_370 ec70991_4962_1_371) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_771 r n I A C ec70991_4962_1_77 ec70991_4962_1_47 ec70991_4962_1_370 ec70991_4962_1_371 (ec70991_4962_1_767 r n I A C ec70991_4962_1_50 ec70991_4962_1_357 (nat_lit 1) (ec70991_4962_1_763 r n I A C ec70991_4962_1_62 ec70991_4962_1_50 ec70991_4962_1_226 (ec70991_4962_1_855 r n I A C)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_868 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) ec70991_4962_1_235 ec70991_4962_1_493 → @Eq.{1} Real ec70991_4962_1_235 ec70991_4962_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_334 ec70991_4962_1_493) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_768 r n I A C ec70991_4962_1_53 ec70991_4962_1_235 ec70991_4962_1_334 ec70991_4962_1_493 (ec70991_4962_1_763 r n I A C ec70991_4962_1_4 ec70991_4962_1_53 ec70991_4962_1_145 (ec70991_4962_1_856 r n I A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_890 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) ec70991_4962_1_229 ec70991_4962_1_392 → @Eq.{1} Real ec70991_4962_1_229 ec70991_4962_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_309 ec70991_4962_1_392) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_768 r n I A C ec70991_4962_1_74 ec70991_4962_1_229 ec70991_4962_1_309 ec70991_4962_1_392 (ec70991_4962_1_860 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_896 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add (nat_lit 0) ec70991_4962_1_323) Bool.true :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_4962_1_760 r n I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_74 (nat_lit 0) ec70991_4962_1_323 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_4962_1_760 r n I A C)) (ec70991_4962_1_861 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_897 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add (nat_lit 0) ec70991_4962_1_323) Bool.true :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_896 r n I A C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_902 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_4962_1_235 ec70991_4962_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_334 ec70991_4962_1_493) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_868 r n I A C (ec70991_4962_1_764 r n I A C ec70991_4962_1_280 ec70991_4962_1_235 (ec70991_4962_1_742 r n I A C) (ec70991_4962_1_762 r n I A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_903 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.mul (Nat.succ (nat_lit 337)) ec70991_4962_1_328) Bool.true :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_773 r n I A C ec70991_4962_1_328 Bool.true (nat_lit 337) (ec70991_4962_1_897 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_904 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_334 ec70991_4962_1_493) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_902 r n I A C ec70991_4962_1_270

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_910 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) ec70991_4962_1_524 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_366 ec70991_4962_1_524) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_766 r n I A C ec70991_4962_1_366 ec70991_4962_1_524 Bool.true Bool.false (ec70991_4962_1_903 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_911 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_4962_1_574) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_773 r n I A C ec70991_4962_1_574 Bool.false (nat_lit 255) (ec70991_4962_1_904 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_913 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) ec70991_4962_1_611 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_580 ec70991_4962_1_611) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_766 r n I A C ec70991_4962_1_580 ec70991_4962_1_611 Bool.false Bool.false (ec70991_4962_1_911 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_918 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_4962_1_272 I A C) (ec70991_4962_1_158 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_464 ec70991_4962_1_436) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_768 r n I A C (ec70991_4962_1_158 I A C) (ec70991_4962_1_272 I A C) ec70991_4962_1_464 ec70991_4962_1_436 (ec70991_4962_1_767 r n I A C (ec70991_4962_1_137 I A C) ec70991_4962_1_456 (nat_lit 4) (ec70991_4962_1_763 r n I A C ec70991_4962_1_199 (ec70991_4962_1_137 I A C) (ec70991_4962_1_660 r I A C) (ec70991_4962_1_834 r n I A C))) (ec70991_4962_1_764 r n I A C ec70991_4962_1_174 (ec70991_4962_1_272 I A C) (ec70991_4962_1_624 r I A C) (ec70991_4962_1_842 r n I A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_919 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_464 ec70991_4962_1_436) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_918 r n I A C (ec70991_4962_1_210 I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_925 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_4962_1_577) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_773 r n I A C ec70991_4962_1_577 Bool.false (nat_lit 255) (ec70991_4962_1_919 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_933 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) ec70991_4962_1_604 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_582 ec70991_4962_1_604) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_766 r n I A C ec70991_4962_1_582 ec70991_4962_1_604 Bool.false Bool.false (ec70991_4962_1_925 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_960 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_4962_1_50 ec70991_4962_1_229 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_397 ec70991_4962_1_358) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_768 r n I A C ec70991_4962_1_229 ec70991_4962_1_50 ec70991_4962_1_397 ec70991_4962_1_358 (ec70991_4962_1_851 r n I A C) (ec70991_4962_1_764 r n I A C ec70991_4962_1_62 ec70991_4962_1_50 ec70991_4962_1_226 (ec70991_4962_1_855 r n I A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_961 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_397 ec70991_4962_1_358) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_960 r n I A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_969 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_4962_1_229 ec70991_4962_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_309 ec70991_4962_1_392) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_890 r n I A C (ec70991_4962_1_852 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_970 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_309 ec70991_4962_1_392) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_969 r n I A C ec70991_4962_1_325

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_971 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_4962_1_77 ec70991_4962_1_47)) (Nat.add ec70991_4962_1_370 ec70991_4962_1_371) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_867 r n I A C (ec70991_4962_1_763 r n I A C ec70991_4962_1_100 ec70991_4962_1_47 ec70991_4962_1_320 (ec70991_4962_1_853 r n I A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_976 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.mul (Nat.succ (nat_lit 337)) ec70991_4962_1_514) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_773 r n I A C ec70991_4962_1_514 Bool.false (nat_lit 337) (ec70991_4962_1_970 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_977 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) ec70991_4962_1_53 ec70991_4962_1_343 → @Eq.{1} Real ec70991_4962_1_53 ec70991_4962_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_528 ec70991_4962_1_343) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_768 r n I A C ec70991_4962_1_155 ec70991_4962_1_53 ec70991_4962_1_528 ec70991_4962_1_343 (ec70991_4962_1_971 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_992 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_582 ec70991_4962_1_604) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_933 r n I A C (ec70991_4962_1_773 r n I A C ec70991_4962_1_600 Bool.false (nat_lit 255) (ec70991_4962_1_770 r n I A C (ec70991_4962_1_271 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70991_4962_1_137 I A C)) ec70991_4962_1_486 ec70991_4962_1_467 (ec70991_4962_1_763 r n I A C ec70991_4962_1_259 (ec70991_4962_1_271 I A C) (ec70991_4962_1_738 r n I A C) (ec70991_4962_1_797 r n I A C)) (ec70991_4962_1_765 r n I A C (ec70991_4962_1_137 I A C) ec70991_4962_1_452 (nat_lit 2) (ec70991_4962_1_839 r n I A C)) (ec70991_4962_1_205 I A C).2.1))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_995 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) ec70991_4962_1_669 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_667 ec70991_4962_1_669) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_766 r n I A C ec70991_4962_1_667 ec70991_4962_1_669 Bool.false Bool.false (ec70991_4962_1_992 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1003 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_4962_1_53 ec70991_4962_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_528 ec70991_4962_1_343) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_977 r n I A C (ec70991_4962_1_764 r n I A C ec70991_4962_1_4 ec70991_4962_1_53 ec70991_4962_1_145 (ec70991_4962_1_856 r n I A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1004 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_528 ec70991_4962_1_343) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_1003 r n I A C ec70991_4962_1_165

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1005 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_4962_1_606) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_773 r n I A C ec70991_4962_1_606 Bool.false (nat_lit 255) (ec70991_4962_1_1004 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1009 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_366 ec70991_4962_1_524) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_910 r n I A C (ec70991_4962_1_976 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1019 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_580 ec70991_4962_1_611) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_913 r n I A C (ec70991_4962_1_1005 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1029 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_667 ec70991_4962_1_669) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_995 r n I A C (ec70991_4962_1_1019 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_1055 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_324 r I A C

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_1056 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_405 r n I A C

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_1058 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_533 r n I ec_h0 A C

variable [DecidableEq I]

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_0 :
    (I : Type) → (inst : CommSemiring.{0} Int) → I → @Derivation.{0, 0, 0} Int (@MvPolynomial.{0, 0} I Int inst) (@MvPolynomial.{0, 0} I Int inst) inst (@AddMonoidAlgebra.commSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) inst (@Finsupp.instAddCommMonoid.{0, 0} I Nat Nat.instAddCommMonoid)) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int inst)) (@AddMonoidAlgebra.algebra.{0, 0, 0} Int Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) inst (@CommSemiring.toSemiring.{0} Int inst) (@Algebra.id.{0} Int inst) (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{0, 0} I Nat Nat.instAddCommMonoid))) (@Semiring.toModule.{0} (@MvPolynomial.{0, 0} I Int inst) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} I Int inst) (@AddMonoidAlgebra.commSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) inst (@Finsupp.instAddCommMonoid.{0, 0} I Nat Nat.instAddCommMonoid)))) (@AddMonoidAlgebra.instModule.{0, 0, 0} Int Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int inst) (@CommSemiring.toSemiring.{0} Int inst) (@Semiring.toModule.{0} Int (@CommSemiring.toSemiring.{0} Int inst))) :=
  fun (I : Type) ↦ @MvPolynomial.pderiv.{0, 0} Int I

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_5 :
    (I : Type) → Fintype.{0} I → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @Fintype.card.{0} I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_8 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_9 :
    Real → Real :=
  fun (r : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_14 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_16 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_19 :
    Semiring.{0} Int :=
  @CommSemiring.toSemiring.{0} Int Int.instCommSemiring

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_21 :
    CommSemiring.{0} Int :=
  @CommRing.toCommSemiring.{0} Int Int.instCommRing

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_22 :
    (I : Type) → Fintype.{0} I → DecidableEq.{1} I → {R : Type} → CommRing.{0} R → Matrix.{0, 0, 0} I I R → R :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : DecidableEq.{1} I) ↦ @Matrix.det.{0, 0} I ec_h2 ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_24 :
    (I : Type) → AddCommMonoid.{0} (@Finsupp.{0, 0} I Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) :=
  fun (I : Type) ↦ @Finsupp.instAddCommMonoid.{0, 0} I Nat Nat.instAddCommMonoid

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_25 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.T I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_29 :
    (I : Type) → I → @Derivation.{0, 0, 0} Int (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int.instCommSemiring (@AddMonoidAlgebra.commSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int.instCommSemiring (@Finsupp.instAddCommMonoid.{0, 0} I Nat Nat.instAddCommMonoid)) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)) (@AddMonoidAlgebra.algebra.{0, 0, 0} Int Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int.instCommSemiring (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Algebra.id.{0} Int Int.instCommSemiring) (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{0, 0} I Nat Nat.instAddCommMonoid))) (@Semiring.toModule.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@AddMonoidAlgebra.commSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int.instCommSemiring (@Finsupp.instAddCommMonoid.{0, 0} I Nat Nat.instAddCommMonoid)))) (@AddMonoidAlgebra.instModule.{0, 0, 0} Int Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Semiring.toModule.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) :=
  fun (I : Type) ↦ ec70991_5798_1_0 I Int.instCommSemiring

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_30 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → @MvPolynomial.{0, 0} I Int Int.instCommSemiring :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Z I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_31 :
    (I : Type) → AddMonoid.{0} (@Finsupp.{0, 0} I Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (I : Type) ↦ @Finsupp.instAddMonoid.{0, 0} I Nat Nat.instAddMonoid

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_32 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_34 :
    (I : Type) → CommSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) → Semiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) :=
  fun (I : Type) ↦ @CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_35 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_36 :
    NonAssocSemiring.{0} Int :=
  @Semiring.toNonAssocSemiring.{0} Int ec70991_5798_1_19

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70991_5798_1_15

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec70991_5798_1_1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_39 :
    Semiring.{0} Int :=
  @CommSemiring.toSemiring.{0} Int ec70991_5798_1_21

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_40 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A → I → @MvPolynomial.{0, 0} I Int Int.instCommSemiring :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (a : A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C a

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_42 :
    SubtractionMonoid.{0} Int :=
  @SubtractionCommMonoid.toSubtractionMonoid.{0} Int (@AddCommGroup.toDivisionAddCommMonoid.{0} Int Int.instAddCommGroup)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_10

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_4

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_47 :
    (I : Type) → (I → Int) → @RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)) :=
  fun (I : Type) (x : I → Int) ↦ @MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring x

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_48 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_49 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_50 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_5798_1_14 (ec70991_5798_1_5 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_51 :
    (I : Type) → {x : NonAssocSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring)} → {x_1 : NonAssocSemiring.{0} Int} → FunLike.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int x x_1) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int :=
  fun (I : Type) ↦ @RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_52 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_53 :
    (I : Type) → I → @Derivation.{0, 0, 0} Int (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) ec70991_5798_1_21 (@AddMonoidAlgebra.commSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_21 (@Finsupp.instAddCommMonoid.{0, 0} I Nat Nat.instAddCommMonoid)) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int ec70991_5798_1_21)) (@AddMonoidAlgebra.algebra.{0, 0, 0} Int Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_21 (@CommSemiring.toSemiring.{0} Int ec70991_5798_1_21) (@Algebra.id.{0} Int ec70991_5798_1_21) (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{0, 0} I Nat Nat.instAddCommMonoid))) (@Semiring.toModule.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@AddMonoidAlgebra.commSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_21 (@Finsupp.instAddCommMonoid.{0, 0} I Nat Nat.instAddCommMonoid)))) (@AddMonoidAlgebra.instModule.{0, 0, 0} Int Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int ec70991_5798_1_21) (@CommSemiring.toSemiring.{0} Int ec70991_5798_1_21) (@Semiring.toModule.{0} Int (@CommSemiring.toSemiring.{0} Int ec70991_5798_1_21))) :=
  fun (I : Type) ↦ ec70991_5798_1_0 I ec70991_5798_1_21

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_45

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_41

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_60 :
    NonAssocSemiring.{0} Int :=
  @Semiring.toNonAssocSemiring.{0} Int ec70991_5798_1_39

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec70991_5798_1_38

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_44

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_66 :
    Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_67 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ Real.log (ec70991_5798_1_50 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_68 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_14 (ec70991_5798_1_32 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_71 :
    Int → Int → Int :=
  @HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_72 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_74 :
    (I : Type) → (inst : Ring.{0} Int) → AddMonoid.{0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) → Ring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Ring.toSemiring.{0} Int inst)) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.ring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_75 :
    (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → DecidableEq.{1} I → A → Int :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (ec_h2 : DecidableEq.{1} I) (a : A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.jac I A C ec_h0 ec_h2 x a

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_77 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_50 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_78 :
    (I : Type) → (inst : Semiring.{0} Int) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) inst) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.instAddCommMonoid.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_79 :
    (I : Type) → (inst : CommSemiring.{0} Int) → AddCommMonoid.{0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) → CommSemiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int inst)) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.commSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_5798_1_52

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_84 :
    (I : Type) → (inst inst_1 : Semiring.{0} Int) → @Module.{0, 0} Int Int inst (@Semiring.toAddCommMonoid.{0} Int inst_1) → @Module.{0, 0} Int (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) inst_1) inst (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) inst_1) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.instModule.{0, 0, 0} Int Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_85 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_77 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_86 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_68 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_59

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec70991_5798_1_62

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_92 :
    (I : Type) → (inst : CommSemiring.{0} Int) → (inst_1 : Semiring.{0} Int) → @Algebra.{0, 0} Int Int inst inst_1 → (inst_3 : AddMonoid.{0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) inst_1) inst (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) inst_1 inst_3) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.algebra.{0, 0, 0} Int Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_63

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_58

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) (nat_lit 1) ec70991_5798_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21648))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_100 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70991_5798_1_86 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_101 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70991_5798_1_86 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec70991_5798_1_89

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) (nat_lit 1) ec70991_5798_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14992))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec70991_5798_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_105 :
    (I : Type) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_19) :=
  fun (I : Type) ↦ ec70991_5798_1_78 I ec70991_5798_1_19

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_106 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec70991_5798_1_86 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_107 :
    (I : Type) → AddMonoid.{0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) :=
  fun (I : Type) ↦ @AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (ec70991_5798_1_24 I)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_87

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_97

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) (nat_lit 1) ec70991_5798_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81104))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_96

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_113 :
    (I : Type) → Fintype.{0} I → DecidableEq.{1} I → NonAssocSemiring.{0} (Matrix.{0, 0, 0} I I Int) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : DecidableEq.{1} I) ↦ @Matrix.nonAssocSemiring.{0, 0} I Int ec70991_5798_1_60 ec_h0 ec_h2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_109

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_118 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_5798_1_72 (ec70991_5798_1_50 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_108

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec70991_5798_1_102

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_121 :
    (I : Type) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_39) :=
  fun (I : Type) ↦ ec70991_5798_1_78 I ec70991_5798_1_39

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_112

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_123 :
    (I : Type) → CommSemiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)) :=
  fun (I : Type) ↦ ec70991_5798_1_79 I Int.instCommSemiring (ec70991_5798_1_24 I)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_124 :
    (I : Type) → CommRing.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int (@CommRing.toCommSemiring.{0} Int Int.instCommRing))) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.commRing.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int.instCommRing (ec70991_5798_1_24 I)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_127 :
    (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → DecidableEq.{1} I → A → @MvPolynomial.{0, 0} I Int (@CommRing.toCommSemiring.{0} Int Int.instCommRing) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ec_h2 : DecidableEq.{1} I) (a : A) ↦ @OAI.NumberTheory.Vojta.Geometry.Jacobian.clearedJacobian I Int ec_h0 ec_h2 Int.instCommRing (ec70991_5798_1_30 I A C) (ec70991_5798_1_40 I A C a)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_122

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_129 :
    (I : Type) → CommSemiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int ec70991_5798_1_21)) :=
  fun (I : Type) ↦ ec70991_5798_1_79 I ec70991_5798_1_21 (ec70991_5798_1_24 I)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_119

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_117

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_134 :
    Int → Int → Int :=
  @HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int (@SubNegMonoid.toSub.{0} Int (@SubtractionMonoid.toSubNegMonoid.{0} Int ec70991_5798_1_42)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_136 :
    (I : Type) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_19) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_19 (@Finsupp.instAddZeroClass.{0, 0} I Nat ec70991_5798_1_16)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_133

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_128

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_132

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_137

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_149 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_5798_1_118 I ec_h0 (ec70991_5798_1_50 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_151 :
    (I : Type) → Mul.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_39) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.instMul.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_39 (@Finsupp.instAdd.{0, 0} I Nat ec70991_5798_1_16)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_152 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_139

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_157 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_140

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_160 :
    (I : Type) → @Module.{0, 0} Int (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_19) ec70991_5798_1_19 (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_19) :=
  fun (I : Type) ↦ ec70991_5798_1_84 I ec70991_5798_1_19 ec70991_5798_1_19 (@Semiring.toModule.{0} Int ec70991_5798_1_19)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_162 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_5798_1_152

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_158

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_168 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec70991_5798_1_32 I A C) ec70991_5798_1_48

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_148

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_171 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec70991_5798_1_162

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_166

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_175 :
    (I : Type) → @Module.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_5798_1_34 I (ec70991_5798_1_123 I)) (@Semiring.toAddCommMonoid.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_5798_1_34 I (ec70991_5798_1_123 I))) :=
  fun (I : Type) ↦ @Semiring.toModule.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_5798_1_34 I (ec70991_5798_1_123 I))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_164

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70991_5798_1_162

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_169

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_182 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_10 ec70991_5798_1_80 ec70991_5798_1_110

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_183 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_14 (ec70991_5798_1_168 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_184 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_157 I A C ec70991_5798_1_49

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_185 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_157 I A C ec70991_5798_1_48

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_186 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_157 I A C ec70991_5798_1_35

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec70991_5798_1_4 ec70991_5798_1_80 ec70991_5798_1_103

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_176

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_181

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_174

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_195 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_183 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_196 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_185 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_197 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_184 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_199 :
    (I : Type) → @Module.{0, 0} Int (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_39) ec70991_5798_1_39 (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_39) :=
  fun (I : Type) ↦ ec70991_5798_1_84 I ec70991_5798_1_39 ec70991_5798_1_39 (@Semiring.toModule.{0} Int ec70991_5798_1_39)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_200 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_186 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_191

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_202 :
    (I : Type) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_19) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_19 (ec70991_5798_1_107 I)) :=
  fun (I : Type) ↦ ec70991_5798_1_92 I Int.instCommSemiring ec70991_5798_1_19 (@Algebra.id.{0} Int Int.instCommSemiring) (ec70991_5798_1_107 I)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_188

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_192

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_208 :
    (I : Type) → NonAssocSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) :=
  fun (I : Type) ↦ @Semiring.toNonAssocSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_5798_1_34 I (@CommRing.toCommSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_5798_1_124 I)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_209 :
    (I : Type) → @Module.{0, 0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (ec70991_5798_1_129 I)) (@Semiring.toAddCommMonoid.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (ec70991_5798_1_129 I))) :=
  fun (I : Type) ↦ @Semiring.toModule.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (ec70991_5798_1_129 I))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_201

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_205

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_206

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_215 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_200 I A C) (ec70991_5798_1_9 r)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_218 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_197 I A C) (ec70991_5798_1_9 r)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_213

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_212

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_223 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_72 (ec70991_5798_1_186 I A C) r

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_224 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_72 (ec70991_5798_1_184 I A C) r

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_228 :
    (I : Type) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_39) ec70991_5798_1_21 (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_5798_1_39 (ec70991_5798_1_107 I)) :=
  fun (I : Type) ↦ ec70991_5798_1_92 I ec70991_5798_1_21 ec70991_5798_1_39 (@Algebra.id.{0} Int ec70991_5798_1_21) (ec70991_5798_1_107 I)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_220

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_222

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_233 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_223 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_234 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_224 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_229

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70991_5798_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec70991_5798_1_15 ec70991_5798_1_152 ec70991_5798_1_104

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_231

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_243 :
    (I : Type) → Fintype.{0} I → DecidableEq.{1} I → NonAssocSemiring.{0} (Matrix.{0, 0, 0} I I (@MvPolynomial.{0, 0} I Int Int.instCommSemiring)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : DecidableEq.{1} I) ↦ @Matrix.nonAssocSemiring.{0, 0} I (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_5798_1_208 I) ec_h0 ec_h2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_238

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_247 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_2 ec70991_5798_1_162 ec70991_5798_1_99

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_240

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_248

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_268 :
    (I : Type) → FunLike.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int :=
  fun (I : Type) ↦ @ec70991_5798_1_51 I (ec70991_5798_1_208 I) ec70991_5798_1_60

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_272 :
    ∀ (I : Type), @RingHomClass.{0, 0, 0} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60 (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60) :=
  fun (I : Type) ↦ @RingHom.instRingHomClass.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_274 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70991_5798_1_37 ec70991_5798_1_239

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_286 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_85 I ec_h0 (ec70991_5798_1_234 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_292 :
    (I : Type) → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 :=
  fun (I : Type) ↦ @HMul.hMul.{0, 0, 0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@instHMul.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (ec70991_5798_1_151 I))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_294 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_118 I ec_h0 (ec70991_5798_1_224 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_305 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_294 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_310 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70991_5798_1_294 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_312 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec70991_5798_1_294 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_315 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_305 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_44 ec70991_5798_1_162 ec70991_5798_1_182

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec70991_5798_1_45 ec70991_5798_1_162 ec70991_5798_1_187

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_394 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_315 r I ec_h0 A C ec70991_5798_1_171

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_397 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_315 r I ec_h0 A C ec70991_5798_1_179

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_398 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_66 (ec70991_5798_1_224 r I A C) (ec70991_5798_1_224 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_400 :
    (I : Type) → (I → Int) → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → Int :=
  fun (I : Type) (x : I → Int) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_136 I) ec70991_5798_1_36) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@ec70991_5798_1_51 I (ec70991_5798_1_136 I) ec70991_5798_1_36) (ec70991_5798_1_47 I x)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_409 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) ↦ ec70991_5798_1_400 I x (ec70991_5798_1_30 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_418 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_66 (ec70991_5798_1_398 r I A C) ec70991_5798_1_52

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_420 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_118 I ec_h0 (ec70991_5798_1_398 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_423 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ Real.exp (ec70991_5798_1_418 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_424 :
    (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → DecidableEq.{1} I → A → Int :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (ec_h2 : DecidableEq.{1} I) (a : A) ↦ ec70991_5798_1_400 I x (ec70991_5798_1_127 I ec_h0 A C ec_h2 a)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_431 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_41) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_41 (ec70991_5798_1_305 r I ec_h0 A C) ec70991_5798_1_247

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_432 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_420 r I ec_h0 A C) (ec70991_5798_1_50 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_433 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_294 r I ec_h0 A C) (ec70991_5798_1_294 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_436 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_63) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_63 (ec70991_5798_1_233 r I A C) ec70991_5798_1_331

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_438 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_66 (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_418 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_440 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_118 I ec_h0 (ec70991_5798_1_418 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_441 :
    (I : Type) → (I → Int) → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → Int :=
  fun (I : Type) (x : I → Int) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (ec70991_5798_1_268 I) (ec70991_5798_1_47 I x)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_443 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_66 (ec70991_5798_1_67 I ec_h0) (ec70991_5798_1_418 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_445 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_438 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_465 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → Int → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) ↦ ec70991_5798_1_71 (ec70991_5798_1_441 I x (ec70991_5798_1_30 I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_466 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_58) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec70991_5798_1_58 (ec70991_5798_1_305 r I ec_h0 A C) ec70991_5798_1_332

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_472 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_118 I ec_h0 (ec70991_5798_1_438 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_474 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_118 I ec_h0 (ec70991_5798_1_443 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_479 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_472 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_482 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) (nat_lit 1)) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) (nat_lit 1) (ec70991_5798_1_472 r I ec_h0 A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 192))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_485 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_149 I ec_h0) (ec70991_5798_1_440 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_496 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_72 (ec70991_5798_1_14 (ec70991_5798_1_25 I A C)) (ec70991_5798_1_472 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_500 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_96) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_96 ec70991_5798_1_163 (ec70991_5798_1_436 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_506 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_59) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_59 (ec70991_5798_1_233 r I A C) (ec70991_5798_1_431 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_510 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec70991_5798_1_1) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec70991_5798_1_1 (ec70991_5798_1_149 I ec_h0) (ec70991_5798_1_482 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_511 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_195 I A C) (ec70991_5798_1_479 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_513 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_97) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec70991_5798_1_97 ec70991_5798_1_163 (ec70991_5798_1_466 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_515 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_72 (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_518 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_515 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_533 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_109) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec70991_5798_1_109 (ec70991_5798_1_8 n) (ec70991_5798_1_513 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_539 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_87) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_87 ec70991_5798_1_163 (ec70991_5798_1_506 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_540 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_112) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_112 (ec70991_5798_1_200 I A C) (ec70991_5798_1_500 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_544 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_117) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec70991_5798_1_117 ec70991_5798_1_26 (ec70991_5798_1_533 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_548 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_122) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_122 (ec70991_5798_1_8 n) (ec70991_5798_1_540 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_553 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_133) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec70991_5798_1_133 (ec70991_5798_1_9 r) (ec70991_5798_1_544 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_558 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_108) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_108 (ec70991_5798_1_200 I A C) (ec70991_5798_1_539 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_559 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_128) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_128 ec70991_5798_1_26 (ec70991_5798_1_548 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_568 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_137) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec70991_5798_1_137 ec70991_5798_1_27 (ec70991_5798_1_553 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_569 :
    (I : Type) → @Derivation.{0, 0, 0} Int (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int.instCommSemiring (ec70991_5798_1_123 I) (ec70991_5798_1_105 I) (ec70991_5798_1_202 I) (ec70991_5798_1_175 I) (ec70991_5798_1_160 I) → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → @MvPolynomial.{0, 0} I Int Int.instCommSemiring :=
  fun (I : Type) ↦ @DFunLike.coe.{1, 1, 1} (@Derivation.{0, 0, 0} Int (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int.instCommSemiring (ec70991_5798_1_123 I) (ec70991_5798_1_105 I) (ec70991_5798_1_202 I) (ec70991_5798_1_175 I) (ec70991_5798_1_160 I)) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ @MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@Derivation.instFunLike.{0, 0, 0} Int (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int.instCommSemiring (ec70991_5798_1_123 I) (ec70991_5798_1_105 I) (ec70991_5798_1_202 I) (ec70991_5798_1_175 I) (ec70991_5798_1_160 I))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_570 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_119) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_119 (ec70991_5798_1_8 n) (ec70991_5798_1_558 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_572 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_139) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_139 (ec70991_5798_1_9 r) (ec70991_5798_1_559 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_573 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec70991_5798_1_38) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec70991_5798_1_38 (ec70991_5798_1_440 r I ec_h0 A C) (ec70991_5798_1_510 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_574 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_132) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_132 (ec70991_5798_1_9 r) (ec70991_5798_1_570 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_575 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_148) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec70991_5798_1_148 ec70991_5798_1_23 (ec70991_5798_1_568 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_576 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_155) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_155 ec70991_5798_1_27 (ec70991_5798_1_572 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_577 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_140) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_140 ec70991_5798_1_26 (ec70991_5798_1_574 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_581 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_169) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec70991_5798_1_169 (ec70991_5798_1_86 I A C) (ec70991_5798_1_575 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_582 :
    Real → Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_166) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_166 ec70991_5798_1_23 (ec70991_5798_1_576 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_584 :
    (I : Type) → @Derivation.{0, 0, 0} Int (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) ec70991_5798_1_21 (ec70991_5798_1_129 I) (ec70991_5798_1_121 I) (ec70991_5798_1_228 I) (ec70991_5798_1_209 I) (ec70991_5798_1_199 I) → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 :=
  fun (I : Type) ↦ @DFunLike.coe.{1, 1, 1} (@Derivation.{0, 0, 0} Int (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) ec70991_5798_1_21 (ec70991_5798_1_129 I) (ec70991_5798_1_121 I) (ec70991_5798_1_228 I) (ec70991_5798_1_209 I) (ec70991_5798_1_199 I)) (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (fun (x : @MvPolynomial.{0, 0} I Int ec70991_5798_1_21) ↦ @MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@Derivation.instFunLike.{0, 0, 0} Int (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) ec70991_5798_1_21 (ec70991_5798_1_129 I) (ec70991_5798_1_121 I) (ec70991_5798_1_228 I) (ec70991_5798_1_209 I) (ec70991_5798_1_199 I))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_586 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_158) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_158 ec70991_5798_1_27 (ec70991_5798_1_577 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_591 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_181) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec70991_5798_1_181 (ec70991_5798_1_77 I ec_h0) (ec70991_5798_1_581 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_593 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_164) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_164 ec70991_5798_1_23 (ec70991_5798_1_586 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_598 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec70991_5798_1_62) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec70991_5798_1_62 (ec70991_5798_1_420 r I ec_h0 A C) (ec70991_5798_1_573 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_599 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_191) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec70991_5798_1_191 (ec70991_5798_1_234 r I A C) (ec70991_5798_1_591 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_601 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec70991_5798_1_89) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec70991_5798_1_89 (ec70991_5798_1_294 r I ec_h0 A C) (ec70991_5798_1_598 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_604 :
    ∀ (I : Type) (x : I → Int) (x_1 y : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @Eq.{1} Int (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (ec70991_5798_1_268 I) (ec70991_5798_1_47 I x) (@HMul.hMul.{0, 0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@instHMul.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_5798_1_151 I)) x_1 y)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (ec70991_5798_1_268 I) (ec70991_5798_1_47 I x) x_1) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (ec70991_5798_1_268 I) (ec70991_5798_1_47 I x) y)) :=
  fun (I : Type) (x : I → Int) ↦ @map_mul.{0, 0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60) (ec70991_5798_1_151 I) Int.instMul (ec70991_5798_1_268 I) (@NonUnitalRingHomClass.toMulHomClass.{0, 0, 0} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_5798_1_208 I)) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} Int ec70991_5798_1_60) (ec70991_5798_1_268 I) (@RingHomClass.toNonUnitalRingHomClass.{0, 0, 0} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_268 I) (ec70991_5798_1_208 I) ec70991_5798_1_60 (ec70991_5798_1_272 I))) (ec70991_5798_1_47 I x)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_605 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec70991_5798_1_102) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec70991_5798_1_102 (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_601 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_606 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec70991_5798_1_201) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec70991_5798_1_201 (ec70991_5798_1_197 I A C) (ec70991_5798_1_599 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_610 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_620 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_174) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_174 (ec70991_5798_1_518 r I ec_h0 A C) (ec70991_5798_1_582 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_621 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_634 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_176) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_176 (ec70991_5798_1_518 r I ec_h0 A C) (ec70991_5798_1_593 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_636 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_192) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_192 (ec70991_5798_1_195 I A C) (ec70991_5798_1_620 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_639 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_188) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_188 (ec70991_5798_1_195 I A C) (ec70991_5798_1_634 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_641 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_206) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_206 (ec70991_5798_1_479 r I ec_h0 A C) (ec70991_5798_1_636 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_643 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_205) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_205 (ec70991_5798_1_479 r I ec_h0 A C) (ec70991_5798_1_639 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_644 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_213) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_213 (ec70991_5798_1_86 I A C) (ec70991_5798_1_641 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_646 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_212) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_212 (ec70991_5798_1_86 I A C) (ec70991_5798_1_643 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_647 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_220) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_220 (ec70991_5798_1_77 I ec_h0) (ec70991_5798_1_644 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_648 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_222) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_222 (ec70991_5798_1_77 I ec_h0) (ec70991_5798_1_646 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_649 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A → I → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (a : A) (i j : I) ↦ @HSub.hSub.{0, 0, 0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@instHSub.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@SubNegMonoid.toSub.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@AddGroup.toSubNegMonoid.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@AddGroupWithOne.toAddGroup.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@Ring.toAddGroupWithOne.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (ec70991_5798_1_74 I (@CommRing.toRing.{0} Int Int.instCommRing) (ec70991_5798_1_31 I))))))) (ec70991_5798_1_292 I (ec70991_5798_1_30 I A C) (ec70991_5798_1_584 I (ec70991_5798_1_53 I j) (ec70991_5798_1_40 I A C a i))) (ec70991_5798_1_292 I (ec70991_5798_1_40 I A C a i) (ec70991_5798_1_584 I (ec70991_5798_1_53 I j) (ec70991_5798_1_30 I A C)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_653 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_231) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_231 (ec70991_5798_1_196 I A C) (ec70991_5798_1_648 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_654 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_229) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_229 (ec70991_5798_1_445 r I ec_h0 A C) (ec70991_5798_1_647 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_655 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A → Matrix.{0, 0, 0} I I (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (a : A) ↦ @DFunLike.coe.{1, 1, 1} (Equiv.{1, 1} (I → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (Matrix.{0, 0, 0} I I (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21))) (I → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (fun (x : I → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21) ↦ Matrix.{0, 0, 0} I I (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21)) (@EquivLike.toFunLike.{1, 1, 1} (Equiv.{1, 1} (I → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (Matrix.{0, 0, 0} I I (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21))) (I → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (Matrix.{0, 0, 0} I I (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21)) (@Equiv.instEquivLike.{1, 1} (I → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (Matrix.{0, 0, 0} I I (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21)))) (@Matrix.of.{0, 0, 0} I I (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21)) (ec70991_5798_1_649 I A C a)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_656 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_240) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_240 (ec70991_5798_1_234 r I A C) (ec70991_5798_1_653 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_657 :
    (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → DecidableEq.{1} I → A → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ec_h2 : DecidableEq.{1} I) (a : A) ↦ @ec70991_5798_1_22 I ec_h0 ec_h2 (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (ec70991_5798_1_124 I) (ec70991_5798_1_655 I A C a)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_658 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) ec70991_5798_1_238) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) ec70991_5798_1_238 (ec70991_5798_1_196 I A C) (ec70991_5798_1_654 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_660 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) ec70991_5798_1_248) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) ec70991_5798_1_248 (ec70991_5798_1_197 I A C) (ec70991_5798_1_656 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_663 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_678 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → Matrix.{0, 0, 0} I I Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) ↦ @Matrix.map.{0, 0, 0, 0} I I (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_655 I A C a) (ec70991_5798_1_441 I x)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_680 :
    Real → Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_694 :
    (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → DecidableEq.{1} I → A → Matrix.{0, 0, 0} I I Int :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (ec_h2 : DecidableEq.{1} I) (a : A) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (Matrix.{0, 0, 0} I I (@MvPolynomial.{0, 0} I Int Int.instCommSemiring)) (Matrix.{0, 0, 0} I I Int) (ec70991_5798_1_243 I ec_h0 ec_h2) (ec70991_5798_1_113 I ec_h0 ec_h2)) (Matrix.{0, 0, 0} I I (@MvPolynomial.{0, 0} I Int Int.instCommSemiring)) (fun (x : Matrix.{0, 0, 0} I I (@MvPolynomial.{0, 0} I Int Int.instCommSemiring)) ↦ Matrix.{0, 0, 0} I I Int) (@RingHom.instFunLike.{0, 0} (Matrix.{0, 0, 0} I I (@MvPolynomial.{0, 0} I Int Int.instCommSemiring)) (Matrix.{0, 0, 0} I I Int) (ec70991_5798_1_243 I ec_h0 ec_h2) (ec70991_5798_1_113 I ec_h0 ec_h2)) (@RingHom.mapMatrix.{0, 0, 0} I (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int ec_h0 ec_h2 (ec70991_5798_1_208 I) ec70991_5798_1_60 (ec70991_5798_1_47 I x)) (ec70991_5798_1_655 I A C a)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_695 :
    (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → DecidableEq.{1} I → A → Int :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (ec_h2 : DecidableEq.{1} I) (a : A) ↦ @ec70991_5798_1_22 I ec_h0 ec_h2 Int Int.instCommRing (ec70991_5798_1_694 I ec_h0 A C x ec_h2 a)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1033 :
    ∀ (I : Type) (x : I → Int) (x_1 y : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @Eq.{1} Int (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (ec70991_5798_1_268 I) (ec70991_5798_1_47 I x) (@HMul.hMul.{0, 0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@instHMul.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_5798_1_151 I)) x_1 y)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (ec70991_5798_1_268 I) (ec70991_5798_1_47 I x) x_1) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_5798_1_208 I) ec70991_5798_1_60) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (ec70991_5798_1_268 I) (ec70991_5798_1_47 I x) y)) :=
  fun (I : Type) (x : I → Int) ↦ ec70991_5798_1_604 I x

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1034 :
    (I : Type) → (I → Int) → @RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)) :=
  fun (I : Type) (x : I → Int) ↦ ec70991_5798_1_47 I x

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1035 :
    (I : Type) → (I → Int) → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → Int :=
  fun (I : Type) (x : I → Int) ↦ ec70991_5798_1_441 I x

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1036 :
    (I : Type) → (I → Int) → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → Int :=
  fun (I : Type) (x : I → Int) ↦ ec70991_5798_1_400 I x

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1037 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → @MvPolynomial.{0, 0} I Int Int.instCommSemiring :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_30 I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1038 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A → Matrix.{0, 0, 0} I I (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (a : A) ↦ ec70991_5798_1_655 I A C a

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1040 :
    (I : Type) → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 :=
  fun (I : Type) (j : I) ↦ ec70991_5798_1_584 I (ec70991_5798_1_53 I j)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1041 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_423 r I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1042 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) ↦ ec70991_5798_1_409 I A C x

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1043 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → Matrix.{0, 0, 0} I I Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) ↦ ec70991_5798_1_678 I A C x a

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1044 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A → I → @MvPolynomial.{0, 0} I Int Int.instCommSemiring :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (a : A) (i : I) ↦ ec70991_5798_1_40 I A C a i

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1045 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A → I → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (a : A) (i j : I) ↦ ec70991_5798_1_1038 I A C a i j

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1046 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → I → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) (i j : I) ↦ ec70991_5798_1_1043 I A C x a i j

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1047 :
    (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → DecidableEq.{1} I → A → Matrix.{0, 0, 0} I I Int :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (ec_h2 : DecidableEq.{1} I) (a : A) ↦ ec70991_5798_1_694 I ec_h0 A C x ec_h2 a

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1048 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) (i : I) ↦ ec70991_5798_1_1036 I x (ec70991_5798_1_1044 I A C a i)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1049 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (j : I) ↦ ec70991_5798_1_1040 I j (ec70991_5798_1_1037 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1050 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → I → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) (i j : I) ↦ ec70991_5798_1_1035 I x (ec70991_5798_1_1045 I A C a i j)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1052 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A → I → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (a : A) (i j : I) ↦ ec70991_5798_1_1040 I j (ec70991_5798_1_1044 I A C a i)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1053 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (j : I) ↦ ec70991_5798_1_1035 I x (ec70991_5798_1_1049 I A C j)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1054 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → I → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) (i j : I) ↦ ec70991_5798_1_1036 I x (ec70991_5798_1_569 I (ec70991_5798_1_29 I j) (ec70991_5798_1_1044 I A C a i))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1055 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A → I → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (a : A) (i j : I) ↦ ec70991_5798_1_292 I (ec70991_5798_1_1044 I A C a i) (ec70991_5798_1_1049 I A C j)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1056 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A → I → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (a : A) (i j : I) ↦ ec70991_5798_1_292 I (ec70991_5798_1_1037 I A C) (ec70991_5798_1_1052 I A C a i j)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1057 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → I → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) (i j : I) ↦ ec70991_5798_1_465 I A C x (ec70991_5798_1_1035 I x (ec70991_5798_1_1052 I A C a i j))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1058 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → I → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) (i j : I) ↦ ec70991_5798_1_1035 I x (ec70991_5798_1_1055 I A C a i j)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1059 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → I → I → Int → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) (i j : I) ↦ ec70991_5798_1_134 (ec70991_5798_1_1057 I A C x a i j)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1060 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → I → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) (i j : I) ↦ ec70991_5798_1_71 (ec70991_5798_1_1035 I x (ec70991_5798_1_1044 I A C a i)) (ec70991_5798_1_1053 I A C x j)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1061 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → I → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) (i j : I) ↦ ec70991_5798_1_134 (ec70991_5798_1_1035 I x (ec70991_5798_1_1056 I A C a i j)) (ec70991_5798_1_1058 I A C x a i j)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1062 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A → I → I → @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (a : A) (i j : I) ↦ @HSub.hSub.{0, 0, 0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@instHSub.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@SubNegMonoid.toSub.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@AddGroup.toSubNegMonoid.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@AddGroupWithOne.toAddGroup.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (@Ring.toAddGroupWithOne.{0} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) (ec70991_5798_1_74 I (@CommRing.toRing.{0} Int Int.instCommRing) (ec70991_5798_1_31 I))))))) (ec70991_5798_1_1056 I A C a i j) (ec70991_5798_1_1055 I A C a i j)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1063 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) ↦ ec70991_5798_1_1042 I A C x

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1065 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A → I → @MvPolynomial.{0, 0} I Int Int.instCommSemiring :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (a : A) (i : I) ↦ ec70991_5798_1_1044 I A C a i

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1066 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) (i : I) ↦ ec70991_5798_1_1048 I A C x a i

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1067 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → I → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) (i j : I) ↦ ec70991_5798_1_1054 I A C x a i j

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1068 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → I → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) (i j : I) ↦ ec70991_5798_1_1060 I A C x a i j

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1069 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) ↦ ec70991_5798_1_1063 I A C x

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1071 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → I → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (a : A) (i j : I) ↦ ec70991_5798_1_1067 I A C x a i j

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PresentingProjectiveMaps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Presenting maps to projective space

On an affine patch, every morphism to projective space can be presented
by local polynomial tuples on principal opens. Correctness of the
coordinates on every stalk determines the morphism on such an open.
For validity of the resulting recipe it suffices to check field points.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {ι : Type} {n : ℕ}

/-- A local law tuple: the polynomial defining a principal open,
then the homogeneous coordinates on it. -/
structure LocalLaw (n : ℕ) where
  q : Poly
  ps : Fin n → Poly

def LocalLaw.clause (l : LocalLaw n) : Clause :=
  (0, [], [l.q], List.ofFn l.ps)

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Scheme_Separated
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A few basic facts for uniqueness of extensions. -/

section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

universe u
variable {X Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]

lemma sep_of_sep (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from f]
  infer_instance

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Statements
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Truncated Vojta inequalities and strong Bombieri–Lang

The point field, counting function and Weil heights below fix the normalizations
in the bounded-degree height inequalities.
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical nonZeroDivisors TensorProduct

namespace OAI.NumberTheory.Vojta

variable {X Y : Scheme.{0}} {k : Type} [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Line bundles -/

def Ample (L : X.Modules) : Prop :=
  ∀ x : X, ∃ (n : ℕ) (_ : 0 < n), let M := tensorPow L n
    ∃ (s : Γ(M, ⊤)) (U : X.affineOpens), x ∈ U.1 ∧ (∀ y, y ∈ U.1 ↔ Generates M s y trivial)

/-! ### Divisors and canonical line -/

def HasSimpleNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∀ x, Crossing (idealAt D x)

/-! ### Heights and counts -/

section Arithmetic
variable [NumberField k] {π : X ⟶ sp k} {L : X.Modules}

attribute [local instance] FieldOfDefinition.num

abbrev Primes (F : Type) [Field F] [NumberField F] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 F)

variable {F : Type} [Field F] [NumberField F] [Algebra k F]

abbrev dvr (w : Primes F) := (w.valuation F).valuationSubring

/-! ### Theorem A -/

end Arithmetic

/-! ### The exceptional locus -/

abbrev barMap (k : Type) [Field k] := spMap (algebraMap k (AlgebraicClosure k))
abbrev proj (π : X ⟶ sp k) := pullback.fst π (barMap k)

/-! ### Threshold -/

/-! ### Theorems B and C -/

attribute [local instance] FieldOfDefinition.num

/-! ### Setup

Further results to go with A, B, C; see `Setup` at the end.
-/

end OAI.NumberTheory.Vojta
end
end
end


