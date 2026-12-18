-- Prove2me | Definitions.hex_01.hex_a8.Def_YuQ9_Cert_LeafPolyBridgeEval
-- name    : YuQ9_Cert_LeafPolyBridgeEval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T12:22:16.516113+00:00
-- url     : https://prove2.me/theorems/01a88649-5779-55e6-9910-c043bb9ee7e2
-- title:
--   YuQ9.Cert.LeafPolyBridgeEval: clean re-lift of the upstream module, minimal header
-- statement:
--   Clean re-lift of the upstream module. The raw E-chain card for this module has a cumulative import closure that redeclares names the clean cards also declare, so it cannot sit in a closure next to them. This card carries the same declarations with a minimal header, so it can. The duplicate declaration is deliberate: the platform holds both, and no card imports both.

import Mathlib
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Definitions.hex_59.hex_c6.Def_QStab_Exterior_Poly3D_Kernel
import Definitions.hex_2d.hex_e9.Def_YuHalf_Cert_Ball96
import Definitions.hex_8e.hex_66.Def_YuQ9_Cert_Ball96Ext
import Definitions.hex_72.hex_37.Def_YuQ9_Cert_Base97Eval
import Definitions.hex_00.hex_18.Def_YuQ9_Cert_Part3DEval
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Zorn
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
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.WithTop

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.LeafPolyBridgeEval`: Pure-`Init` Dual-to-`Poly3DSpec` Coefficient Bridge & Leaf Checker

Pure Lean 4 computational kernel (`Init` + `Ball96` + `Ball96Ext` + `Part3DEval` + `Base97Eval` +
`Poly3DDefs` ONLY — **ZERO Mathlib imports**) bridging:
- `YuQ9.Cert.Base97Eval` dual inequalities (`h₀..h₄`, active Base97/HC/RHC rows `0..114`),
- Fourier–Khintchine rows (`98, 115..132`) referencing a finite `FourierCutEntry` table,
- Even-degree spectral rows (`weven`), Eaton–Pinelis cubic tail cuts (`ep3`), and active Lorenz
  hinge cuts (`lorenz`),
- Minus the `q = 9` section objective `sectionObjF9(a, b, r₀)`,
against already-verified `YuQ9.Cert.Poly3D.Poly3DSpec` positivity certificates across all 3 source
states `c ∈ {-1, 0, +1}`.

## Key Structural Property (Verified on All Exterior & Interior Leaves)
Every non-constant polynomial monomial `(ia, ib) ≠ (0, 0)`, `a · y^k`, `b · y^k`, `y^k` (`k ≥ 1`),
every `ep3` cubic weight, every `rhc` radical weight, and every Lorenz hinge is **100% exact
rational** and checked by exact rational cross-multiplication (`Int` arithmetic, zero `y → ∞`
rounding error). Only the constant `(0, 0, 0)` term can contain irrational secants (`rpow` / `sqrt`
from rows `40..49, 58..66, 76..96, 99..110`), which is enclosed in `Ball96` and bridged exactly by
the reflection-invariant affine cut `δ_const + δ_d · d` whose expectation shift
`δ_const + max(δ_d B_lo, δ_d B_hi)` cancels the `powupper`/`powlower` secant slope difference to
`< 10⁻²¹` and is folded directly into `Base97Eval.evalDualExpectGap`.

Real-number soundness proofs live in `YuQ9/Cert/LeafPolyBridge.lean`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.LeafPolyBridge

open YuHalf.Cert
open YuQ9.Cert (QInt Box3D PartTree3D RootGrid3D qNorm qAdd qSub qMul qDiv qNeg
  qAddN qSubN qMulN qDivN intBle intBlt intBeq)
open YuQ9.Cert.Base97Eval (RatPair BoxParams SrcState)
open YuQ9.Cert.Poly3D (Poly3DSpec LineI HingeSpec Ep3Spec RhcSpec RatQ)

/-! ## 1. Exact `QInt` / `RatPair` Helpers -/

/-- Short-circuiting Boolean conjunction (kernel-friendly). -/
def band (x y : Bool) : Bool := YuQ9.Cert.band x y

/-- Short-circuiting Boolean disjunction. -/
def bor (x y : Bool) : Bool := YuQ9.Cert.bor x y

/-- Conditional via `Bool.casesOn`. -/
def bsel {α : Type} (c : Bool) (t e : α) : α := YuQ9.Cert.bsel c t e

/-- Boolean negation. -/
def bnot (x : Bool) : Bool := bsel x false true

/-- Convert `RatPair` (`Int × Nat`) to `QInt`. -/
def rpToQ (q : RatPair) : QInt := ⟨q.1, q.2⟩

/-- Convert `QInt` to `RatPair`. -/
def qToRP (q : QInt) : RatPair := (q.n, q.d)

/-- Convert `RatQ` (`Poly3D`) to `QInt`. -/
def ratQToQ (q : RatQ) : QInt := ⟨q.num, q.den⟩

/-- Convert `Box3D` to `BoxParams` with default upper anchor `r0 := rHi`. -/
def boxToParams (box : Box3D) (allowW1Range allowW1Ge25 : Bool) : BoxParams :=
  BoxParams.mkDefault
    (qToRP box.rLo) (qToRP box.rHi)
    (qToRP box.bLo) (qToRP box.bHi)
    (qToRP box.vLo) (qToRP box.vHi)
    allowW1Range allowW1Ge25

/-- Exact rational equality of two `Box3D` boxes. -/
def boxEq (b1 b2 : Box3D) : Bool :=
  band (YuQ9.Cert.qEq b1.rLo b2.rLo)
  (band (YuQ9.Cert.qEq b1.rHi b2.rHi)
  (band (YuQ9.Cert.qEq b1.bLo b2.bLo)
  (band (YuQ9.Cert.qEq b1.bHi b2.bHi)
  (band (YuQ9.Cert.qEq b1.vLo b2.vLo)
        (YuQ9.Cert.qEq b1.vHi b2.vHi)))))

/-- Exact normalized power `q ^ n` on `QInt` (for small polynomial exponents `n ≤ 12`). -/
def qPow (q : QInt) : Nat → QInt
  | 0 => QInt.one
  | 1 => qNorm q
  | n + 1 => qMulN q (qPow q n)

/-- Exact integer `c` of `SrcState` (`-1, 0, 1`). -/
def srcCQ : SrcState → QInt
  | .neg1 => QInt.ofInt (-1)
  | .zero => QInt.zero
  | .pos1 => QInt.one

/-- Exact integer `d = 1 - c^2` of `SrcState` (`0, 1, 0`). -/
def srcDQ : SrcState → QInt
  | .neg1 => QInt.zero
  | .zero => QInt.one
  | .pos1 => QInt.zero

/-- Exact rational secant slope of `v ↦ v^j` on `[vLo, vHi]` matching `CoreRows.secSlope`. -/
def qSecSlope (vLo vHi : QInt) (j : Nat) : QInt :=
  bsel (YuQ9.Cert.qEq vLo vHi)
    (qMulN (QInt.ofNat j) (qPow vLo (Nat.sub j 1)))
    (qDivN (qSubN (qPow vHi j) (qPow vLo j)) (qSubN vHi vLo))

/-- Exact rational secant intercept of `v ↦ v^j` on `[vLo, vHi]` matching `CoreRows.secInt`. -/
def qSecInt (vLo vHi : QInt) (j : Nat) : QInt :=
  bsel (YuQ9.Cert.qEq vLo vHi)
    (qMulN (QInt.ofInt (Int.sub 1 (Int.ofNat j))) (qPow vLo j))
    (qSubN (qPow vLo j) (qMulN (qSecSlope vLo vHi j) vLo))

/-- Convert `QInt` to `Ball96` via `B.ofRat`. -/
def qIntToB (q : QInt) : B :=
  bsel q.valid (B.ofRat q.n q.d) ⟨0, 0, false⟩

/-- Safe list indexing (`Option`). -/
def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/-! ## 2. Exact Separable Non-Constant Polynomial + `Ball96` Constant Accumulator -/

/-- Exact rational non-constant monomials of `F(a, b) + a A(y) + b B(y) + C(y)`,
exact rational `√·`-RHC channel weights, and `Ball96` enclosure of the constant `(0, 0, 0)` term. -/
structure DualPolyAcc where
  fTerms : List (Nat × Nat × QInt)
  aTerms : List (Nat × QInt)
  bTerms : List (Nat × QInt)
  cTerms : List (Nat × QInt)
  c00B   : B
  wU     : QInt := QInt.zero
  wB     : QInt := QInt.zero
  wOB    : QInt := QInt.zero
  wV     : QInt := QInt.zero

namespace DualPolyAcc

def zero : DualPolyAcc :=
  ⟨[], [], [], [], B.zero, QInt.zero, QInt.zero, QInt.zero, QInt.zero⟩

def invalid : DualPolyAcc :=
  ⟨[], [], [], [], ⟨0, 0, false⟩, QInt.zero, QInt.zero, QInt.zero, QInt.zero⟩

def scaleBiQ (w : QInt) : List (Nat × Nat × QInt) → List (Nat × Nat × QInt)
  | [] => []
  | (ia, ib, q) :: rest => (ia, ib, qMulN w q) :: scaleBiQ w rest

def scaleUniQ (w : QInt) : List (Nat × QInt) → List (Nat × QInt)
  | [] => []
  | (iy, q) :: rest => (iy, qMulN w q) :: scaleUniQ w rest

def addQSkipZero (a b : QInt) : QInt :=
  bsel (intBeq b.n 0) a (bsel (intBeq a.n 0) b (qAddN a b))

/-- Accumulate `w * row` into `acc` (preserving all monomials verbatim). -/
def addScaled (w : QInt) (wB : B) (acc row : DualPolyAcc) : DualPolyAcc :=
  { fTerms := List.append (scaleBiQ w row.fTerms) acc.fTerms
    aTerms := List.append (scaleUniQ w row.aTerms) acc.aTerms
    bTerms := List.append (scaleUniQ w row.bTerms) acc.bTerms
    cTerms := List.append (scaleUniQ w row.cTerms) acc.cTerms
    c00B   := B.add acc.c00B (B.mul wB row.c00B)
    wU     := addQSkipZero acc.wU (bsel (intBeq row.wU.n 0) QInt.zero (qMulN w row.wU))
    wB     := addQSkipZero acc.wB (bsel (intBeq row.wB.n 0) QInt.zero (qMulN w row.wB))
    wOB    := addQSkipZero acc.wOB (bsel (intBeq row.wOB.n 0) QInt.zero (qMulN w row.wOB))
    wV     := addQSkipZero acc.wV (bsel (intBeq row.wV.n 0) QInt.zero (qMulN w row.wV)) }

end DualPolyAcc

/-! ## 3. Exact Rational Expansions: `-sectionObjF9`, HC Binomials, `h₀..h₄`, and Rows `0..114` -/

/-- Exact non-constant polynomial expansion of `-sectionObjF9(a, b, r0) = -(F₉(a + r0 b) + F₉(a - r0 b)) / 2`. -/
def negSectionObjF9Poly (r0 : QInt) : DualPolyAcc :=
  let r2 := qPow r0 2
  let r4 := qPow r2 2
  let r6 := qMulN r4 r2
  let r8 := qPow r4 2
  { fTerms :=
      [(2, 0, QInt.ofInt (-36)),
       (0, 2, qMulN (QInt.ofInt (-36)) r2),
       (4, 0, QInt.ofInt (-126)),
       (2, 2, qMulN (QInt.ofInt (-756)) r2),
       (0, 4, qMulN (QInt.ofInt (-126)) r4),
       (6, 0, QInt.ofInt (-84)),
       (4, 2, qMulN (QInt.ofInt (-1260)) r2),
       (2, 4, qMulN (QInt.ofInt (-1260)) r4),
       (0, 6, qMulN (QInt.ofInt (-84)) r6),
       (8, 0, QInt.ofInt (-9)),
       (6, 2, qMulN (QInt.ofInt (-252)) r2),
       (4, 4, qMulN (QInt.ofInt (-630)) r4),
       (2, 6, qMulN (QInt.ofInt (-252)) r6),
       (0, 8, qMulN (QInt.ofInt (-9)) r8)]
    aTerms := [], bTerms := [], cTerms := []
    c00B := B.zero }

/-- Exact non-constant terms of `(1 + s b)^m` (`l = 1..m`; the `l = 0` constant `1` goes to `c00B`). -/
def binomOnePlusQ (m : Nat) (negSign : Bool) : List (Nat × Nat × QInt) :=
  let rec go (l : Nat) : List (Nat × Nat × QInt) :=
    match l with
    | 0 => []
    | l' + 1 =>
      let cNat := Base97Eval.chooseNat m (l' + 1)
      let cInt : Int := bsel (band negSign (Nat.beq (Nat.mod (l' + 1) 2) 1))
                             (Int.neg (Int.ofNat cNat)) (Int.ofNat cNat)
      (0, l' + 1, QInt.ofInt cInt) :: go l'
  go m

/-- Exact non-constant terms of `2^{-k} ∑ C(k, 2j) a^{2j} (1 ± b)^{k - 2j}` (skipping `(0, 0)` which is `2^{-k}`). -/
def hcUVPolyQ (k : Nat) (negB : Bool) : List (Nat × Nat × QInt) :=
  let den := Nat.pow 2 k
  let rec goJ (j : Nat) : List (Nat × Nat × QInt) :=
    let twoJ := Nat.mul 2 j
    let rem := Nat.sub k twoJ
    let cJ := Base97Eval.chooseNat k twoJ
    let rec goL (l : Nat) : List (Nat × Nat × QInt) :=
      let cNat := Nat.mul cJ (Base97Eval.chooseNat rem l)
      let cInt : Int := bsel (band negB (Nat.beq (Nat.mod l 2) 1))
                             (Int.neg (Int.ofNat cNat)) (Int.ofNat cNat)
      let isConst := band (Nat.beq twoJ 0) (Nat.beq l 0)
      let tail := match l with | 0 => [] | l' + 1 => goL l'
      bsel isConst tail ((twoJ, l, qNorm ⟨cInt, den⟩) :: tail)
    let cur := goL rem
    match j with
    | 0 => cur
    | j' + 1 => List.append cur (goJ j')
  goJ (Nat.div k 2)

/-- Exact non-constant terms of `(f₁^k + (1 - f₁)^k + f₂^k + (1 - f₂)^k) / 4` (skipping `(0, 0)` which is `2^{-k}`). -/
def hcFPolyQ (k : Nat) (r0 : QInt) : List (Nat × Nat × QInt) :=
  let den := Nat.pow 2 k
  let r02 := qPow r0 2
  let rec goM (m : Nat) : List (Nat × Nat × QInt) :=
    let twoM := Nat.mul 2 m
    let cM := Base97Eval.chooseNat k twoM
    let rec goL (l : Nat) : List (Nat × Nat × QInt) :=
      let twoL := Nat.mul 2 l
      let cNat := Nat.mul cM (Base97Eval.chooseNat twoM twoL)
      let isConst := band (Nat.beq twoM 0) (Nat.beq twoL 0)
      let tail := match l with | 0 => [] | l' + 1 => goL l'
      let coeff := qMulN (qNorm ⟨Int.ofNat cNat, den⟩) (qPow r02 l)
      bsel isConst tail ((Nat.sub twoM twoL, twoL, coeff) :: tail)
    let cur := goL m
    match m with
    | 0 => cur
    | m' + 1 => List.append cur (goM m')
  goM (Nat.div k 2)

/-- Exact separable polynomial + `Ball96` constant of equality `h_j` (`j ∈ 0..4`) at `r = bp.r0`. -/
def eqExactPoly (bp : BoxParams) (j : Nat) (st : SrcState) : DualPolyAcc :=
  let cQ := srcCQ st
  let dB := st.dB
  let r0Q := rpToQ bp.r0
  match j with
  | 0 => { fTerms := [], aTerms := [], bTerms := [], cTerms := [], c00B := B.one }
  | 1 => { fTerms := [(0, 1, QInt.one)], aTerms := [], bTerms := [], cTerms := [], c00B := B.neg dB }
  | 2 => { fTerms := [], aTerms := [], bTerms := [],
           cTerms := [(1, cQ), (2, QInt.ofInt (-1))], c00B := B.zero }
  | 3 => { fTerms := [], aTerms := [(1, QInt.one)], bTerms := [],
           cTerms := [(2, qNeg r0Q)], c00B := B.zero }
  | 4 =>
    let r02 := qPow r0Q 2
    let r03 := qMulN r02 r0Q
    let inv3 : QInt := ⟨1, 3⟩
    { fTerms := []
      aTerms := [(3, inv3)]
      bTerms := []
      cTerms := [(3, qMulN (qNeg (qMulN r03 cQ)) inv3),
                 (4, qMulN (qNeg (qMulN r0Q (qSubN QInt.one r02))) inv3)]
      c00B := B.zero }
  | _ => DualPolyAcc.invalid

/-- Exact helper: `(B0, V0, σ)` in `QInt` for McCormick Rows `7..10`. -/
def mcCormickQ (bp : BoxParams) (idx : Nat) : QInt × QInt × QInt :=
  match idx with
  | 7 => (rpToQ bp.bLo, rpToQ bp.vLo, QInt.one)
  | 8 => (rpToQ bp.bHi, rpToQ bp.vHi, QInt.one)
  | 9 => (rpToQ bp.bLo, rpToQ bp.vHi, QInt.ofInt (-1))
  | _ => (rpToQ bp.bHi, rpToQ bp.vLo, QInt.ofInt (-1))

/-- Exact helper: `(z, B0, V0)` in `QInt` for coupled `(d, Y²)` Rows `26..33`. -/
def coupledDY2Q (bp : BoxParams) (idx : Nat) : QInt × QInt × QInt :=
  match idx with
  | 26 => (QInt.half,        rpToQ bp.bLo, rpToQ bp.vLo)
  | 27 => (QInt.half,        rpToQ bp.bHi, rpToQ bp.vHi)
  | 28 => (QInt.one,         rpToQ bp.bLo, rpToQ bp.vLo)
  | 29 => (QInt.one,         rpToQ bp.bHi, rpToQ bp.vHi)
  | 30 => (QInt.ofInt 2,     rpToQ bp.bLo, rpToQ bp.vLo)
  | 31 => (QInt.ofInt 2,     rpToQ bp.bHi, rpToQ bp.vHi)
  | 32 => (QInt.ofInt (-1),  rpToQ bp.bLo, rpToQ bp.vHi)
  | _  => (QInt.ofInt (-1),  rpToQ bp.bHi, rpToQ bp.vLo)

/-- Exact helper: `z` in `QInt` for coupled `(c, Y³)` Rows `34..37`. -/
def coupledCY3Q : Nat → QInt
  | 34 => ⟨1, 8⟩
  | 35 => ⟨1, 4⟩
  | 36 => QInt.half
  | _  => QInt.one

/-- Exact helper: `(z3, z5)` in `QInt` for chaos Rows `58..66`. -/
def chaosZ3Z5Q (idx : Nat) : QInt × QInt :=
  let off := Nat.sub idx 58
  let z3 : QInt := match Nat.div off 3 with | 0 => ⟨1, 8⟩ | 1 => ⟨1, 4⟩ | _ => QInt.half
  let z5 : QInt := match Nat.mod off 3 with | 0 => ⟨-1, 32⟩ | 1 => ⟨-1, 16⟩ | _ => ⟨-1, 8⟩
  (z3, z5)

/-- Exact separable non-constant polynomial + `Ball96` constant term of active Base97 / HC / RHC
row `idx ∈ [0..114]` anchored at `r = bp.r0`, matching `Base97Sound.rowPolyReal` verbatim. -/
def rowExactPoly (bp : BoxParams) (idx : Nat) (st : SrcState) : DualPolyAcc :=
  if bnot (Base97Eval.isRowAllowed bp idx) then DualPolyAcc.invalid
  else
  let cQ := srcCQ st; let dQ := srcDQ st
  let dB := st.dB
  let r0Q := rpToQ bp.r0; let r0B := bp.r0B
  let bLoQ := rpToQ bp.bLo; let bHiQ := rpToQ bp.bHi
  let vLoQ := rpToQ bp.vLo; let vHiQ := rpToQ bp.vHi
  let bSumQ := qAddN bLoQ bHiQ
  let bmQ := qMulN QInt.half bSumQ
  let vmQ := qMulN QInt.half (qAddN vLoQ vHiQ)
  let bSumB := B.add bp.bLoB bp.bHiB
  let bmB := B.scalePow2 bSumB (-1)
  let vmB := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
  let cbB := B.sub (B.mul bSumB dB) (B.mul bp.bLoB bp.bHiB)
  if Nat.beq idx 0 then { fTerms := [], aTerms := [], bTerms := [], cTerms := [], c00B := dB }
  else if Nat.beq idx 1 then { fTerms := [], aTerms := [], bTerms := [], cTerms := [], c00B := B.neg dB }
  else if Nat.beq idx 2 then { fTerms := [], aTerms := [], bTerms := [], cTerms := [(2, QInt.one)], c00B := B.zero }
  else if Nat.beq idx 3 then { fTerms := [], aTerms := [], bTerms := [], cTerms := [(2, QInt.ofInt (-1))], c00B := B.zero }
  else if Nat.beq idx 4 then { fTerms := [], aTerms := [], bTerms := [], cTerms := [(2, QInt.one)], c00B := dB }
  else if Nat.beq idx 5 then
    { fTerms := [], aTerms := [], bTerms := [], cTerms := [(2, QInt.one)],
      c00B := B.mul (B.scalePow2 bmB 1) dB }
  else if Nat.beq idx 6 then
    { fTerms := [], aTerms := [], bTerms := [], cTerms := [(2, QInt.ofInt (-1))],
      c00B := B.neg (B.mul bSumB dB) }
  else if Nat.ble idx 10 then
    let (b0Q, _, sigQ) := mcCormickQ bp idx
    let (_, v0B, sigB) := Base97Eval.mcCormickSpec bp idx
    let r02Q := qPow r0Q 2
    let omQ := qSubN QInt.one r02Q
    let omB := B.sub B.one (B.sq r0B)
    { fTerms := [], aTerms := []
      bTerms := [(2, qNeg sigQ)]
      cTerms := [(2, qMulN sigQ (qAddN (qMulN r02Q dQ) (qMulN omQ b0Q)))]
      c00B := B.mul sigB (B.mul omB (B.mul v0B dB)) }
  else if Nat.beq idx 11 then
    let r02Q := qPow r0Q 2
    let r04B := B.sq (B.sq r0B)
    { fTerms := [(2, 0, QInt.one)], aTerms := [], bTerms := []
      cTerms := [(2, qNeg (qMulN r02Q (qSubN QInt.one r02Q)))]
      c00B := B.mul r04B dB }
  else if Nat.beq idx 12 then
    let r02Q := qPow r0Q 2
    { fTerms := [(2, 0, QInt.one), (1, 0, qNeg (qMulN r02Q cQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, qNeg (qMulN r02Q (qSubN QInt.one r0Q)))]
      c00B := B.zero }
  else if Nat.beq idx 13 then
    { fTerms := [(0, 2, QInt.one), (0, 1, qNeg (qMulN r0Q dQ))]
      aTerms := [], bTerms := [], cTerms := []
      c00B := B.neg (B.mul (B.sub B.one r0B) cbB) }
  else if Nat.beq idx 14 then
    let qtr : QInt := ⟨1, 4⟩
    let odQ := qSubN QInt.one dQ
    let omB := B.sub B.one r0B
    let odB := B.sub B.one dB
    let c0B := B.scalePow2
      (B.sub (B.sub B.one (B.mul r0B odB))
             (B.mul omB (B.add (B.sub B.one (B.scalePow2 dB 1)) cbB))) (-2)
    { fTerms := [(2, 0, qtr), (1, 0, qMulN qtr (qNeg (qMulN r0Q cQ))),
                 (0, 2, qtr), (0, 1, qMulN qtr (qAddN (QInt.ofInt (-2)) (qMulN r0Q odQ)))]
      aTerms := [], bTerms := [], cTerms := [], c00B := c0B }
  else if Nat.beq idx 15 then
    let r02Q := qPow r0Q 2; let r03Q := qMulN r02Q r0Q
    let kQ := qMulN r02Q (qSubN QInt.one r0Q)
    let kB := B.mul (B.sq r0B) (B.sub B.one r0B)
    { fTerms := [(2, 0, QInt.one), (0, 2, r02Q), (1, 0, qNeg (qMulN r02Q cQ)),
                 (0, 1, qNeg (qMulN r03Q dQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, qNeg kQ)]
      c00B := B.neg (B.mul kB cbB) }
  else if Nat.beq idx 16 then
    let r02Q := qPow r0Q 2
    let kQ := qMulN r02Q (qSubN QInt.one r02Q)
    let kB := B.mul (B.sq r0B) (B.sub B.one (B.sq r0B))
    { fTerms := [(2, 0, QInt.one), (0, 2, r02Q)]
      aTerms := [], bTerms := []
      cTerms := [(2, qNeg kQ)]
      c00B := B.neg (B.mul kB cbB) }
  else if Nat.ble idx 21 then
    let j := Nat.sub idx 15
    let sQ := qSecSlope vLoQ vHiQ j
    let invDf : QInt := ⟨1, Base97Eval.dfactOddNat j⟩
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, qNeg sQ), (Nat.mul 2 j, invDf)]
      c00B := B.zero }
  else if Nat.beq idx 22 then
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, qSubN (qMulN (QInt.ofInt 6) vmQ) (qMulN (QInt.ofInt 2) (qPow bHiQ 2))),
                 (4, QInt.ofInt (-1))]
      c00B := B.zero }
  else if Nat.beq idx 23 then
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, qMulN (QInt.ofInt 2) vmQ), (4, QInt.ofInt (-1))]
      c00B := B.zero }
  else if Nat.beq idx 24 then
    let s3Q := qSecSlope vLoQ vHiQ 3
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, qNeg (qMulN (QInt.ofInt 2) s3Q)), (4, vLoQ), (6, ⟨-1, 15⟩)]
      c00B := B.zero }
  else if Nat.beq idx 25 then
    let s2Q := qSecSlope vLoQ vHiQ 2
    let c2Q := qSubN (qMulN (QInt.ofInt 6) (qPow vmQ 2))
                     (qMulN (qMulN ⟨8, 5⟩ (qPow bHiQ 2)) s2Q)
    let c4Q := qDivN (qSubN (qMulN (QInt.ofInt 8) (qPow bLoQ 2))
                            (qMulN (QInt.ofInt 15) vHiQ)) (QInt.ofInt 15)
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, c2Q), (4, c4Q), (6, ⟨1, 15⟩)]
      c00B := B.zero }
  else if Nat.ble idx 33 then
    let (zQ, b0Q, _) := coupledDY2Q bp idx
    let (zB, b0B, v0B) := Base97Eval.coupledDY2Spec bp idx
    let kQ := qMulN (qPow r0Q 3) (qSubN QInt.one r0Q)
    let kB := B.mul (B.powNat r0B 3) (B.sub B.one r0B)
    let z2Q := qPow zQ 2
    let z2B := B.sq zB
    let c0B := B.sub (B.neg (B.mul (B.sub B.one r0B) cbB))
                     (B.mul kB (B.add (B.mul (B.scalePow2 zB 1) (B.sub (B.mul b0B v0B) (B.mul v0B dB)))
                                      (B.mul z2B (B.sq vmB))))
    let c2Q := qNeg (qMulN kQ (qSubN (qMulN (qMulN (QInt.ofInt 2) zQ) (qSubN dQ b0Q))
                                     (qMulN (qMulN (QInt.ofInt 2) z2Q) vmQ)))
    let c4Q := qNeg (qMulN kQ z2Q)
    { fTerms := [(0, 2, QInt.one), (0, 1, qNeg (qMulN r0Q dQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, c2Q), (4, c4Q)]
      c00B := c0B }
  else if Nat.ble idx 37 then
    let zQ := coupledCY3Q idx
    let zB := Base97Eval.coupledCY3Z idx
    let r02Q := qPow r0Q 2
    let kQ := qMulN (qPow r0Q 5) (qSubN QInt.one r0Q)
    let kB := B.mul (B.powNat r0B 5) (B.sub B.one r0B)
    let z2Q := qPow zQ 2
    let z2B := B.sq zB
    let s3Q := qSecSlope vLoQ vHiQ 3
    let (_, i3B) := Base97Eval.secPowB bp 3
    let c0B := B.neg (B.mul (B.mul kB z2B) (B.mul (B.ofRat 3 2) i3B))
    let c2Q := qSubN (qNeg (qMulN r02Q (qSubN QInt.one r0Q)))
                     (qMulN (qMulN kQ z2Q) (qMulN ⟨3, 2⟩ s3Q))
    let c3Q := qNeg (qMulN kQ (qMulN (qMulN (QInt.ofInt 2) zQ) cQ))
    let c4Q := qMulN kQ (qAddN (qMulN (QInt.ofInt 2) zQ) (qMulN z2Q (qMulN ⟨9, 4⟩ vLoQ)))
    let c6Q := qNeg (qMulN (qMulN kQ z2Q) ⟨3, 4⟩)
    { fTerms := [(2, 0, QInt.one), (1, 0, qNeg (qMulN r02Q cQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, c2Q), (3, c3Q), (4, c4Q), (6, c6Q)]
      c00B := c0B }
  else if Nat.ble idx 49 then
    let off := Nat.sub idx 40
    let k := Base97Eval.hc40K (Nat.div off 2)
    let eB := Base97Eval.hcExpB bp k
    if Nat.beq (Nat.mod off 2) 0 then
      let vLoB := Base97Eval.rpow01Ball (B.scalePow2 (B.sub B.one bp.bLoB) (-1)) eB
      let vHiB := Base97Eval.rpow01Ball (B.scalePow2 (B.sub B.one bp.bHiB) (-1)) eB
      let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
      { fTerms := hcUVPolyQ k true
        aTerms := [], bTerms := [], cTerms := []
        c00B := B.sub (B.ofRat 1 (Nat.pow 2 k)) (B.mul mB dB) }
    else
      let vLoB := Base97Eval.rpow01Ball bp.bLoB eB
      let vHiB := Base97Eval.rpow01Ball bp.bHiB eB
      let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
      { fTerms := [(0, k, QInt.one)]
        aTerms := [], bTerms := [], cTerms := []
        c00B := B.neg (B.mul mB dB) }
  else if Nat.beq idx 50 then
    let r02Q := qPow r0Q 2; let r03Q := qMulN r02Q r0Q; let r05Q := qMulN r03Q r02Q
    let om2Q := qSubN QInt.one r02Q
    let kQ := qMulN r03Q om2Q
    let inv15 : QInt := ⟨1, 15⟩
    let s3Q := qSecSlope vLoQ vHiQ 3
    let c2Q := qNeg (qMulN kQ s3Q)
    let c3Q := qMulN inv15 (qNeg (qMulN (qMulN (QInt.ofInt 10) kQ) (qMulN vmQ cQ)))
    let c4Q := qMulN inv15 (qMulN (qMulN ⟨5, 2⟩ kQ) vmQ)
    let c5Q := qMulN inv15 (qNeg (qMulN r05Q cQ))
    let c6Q := qMulN inv15 (qNeg (qMulN QInt.half (qMulN (qMulN r0Q om2Q)
                 (qSubN (QInt.ofInt 2) (qMulN (QInt.ofInt 3) r02Q)))))
    { fTerms := [], aTerms := [(5, inv15)], bTerms := []
      cTerms := [(2, c2Q), (3, c3Q), (4, c4Q), (5, c5Q), (6, c6Q)]
      c00B := B.zero }
  else if Nat.beq idx 51 then
    let r02Q := qPow r0Q 2; let r03Q := qMulN r02Q r0Q; let r05Q := qMulN r03Q r02Q
    let om2Q := qSubN QInt.one r02Q
    let kQ := qMulN r03Q om2Q
    let inv15 : QInt := ⟨1, 15⟩
    let c2Q := qMulN (QInt.ofInt 3) (qMulN kQ (qPow vmQ 2))
    let c3Q := qMulN inv15 (qMulN (qMulN (QInt.ofInt 10) kQ) (qMulN vmQ cQ))
    let c4Q := qMulN inv15 (qNeg (qMulN (qMulN ⟨5, 2⟩ kQ) vmQ))
    let c5Q := qMulN inv15 (qMulN r05Q cQ)
    let c6Q := qMulN inv15 (qMulN QInt.half (qMulN (qMulN r0Q om2Q)
                 (qSubN (QInt.ofInt 2) (qMulN (QInt.ofInt 3) r02Q))))
    { fTerms := [], aTerms := [(5, qNeg inv15)], bTerms := []
      cTerms := [(2, c2Q), (3, c3Q), (4, c4Q), (5, c5Q), (6, c6Q)]
      c00B := B.zero }
  else if Nat.beq idx 52 then
    let r02Q := qPow r0Q 2; let r04Q := qPow r02Q 2
    let om2Q := qSubN QInt.one r02Q
    let k2Q := qMulN r02Q om2Q
    let hsQ := qMulN om2Q (qSubN QInt.one (qMulN (QInt.ofInt 3) r02Q))
    let inv3 : QInt := ⟨1, 3⟩
    let s2Q := qSecSlope vLoQ vHiQ 2
    let c2Q := qMulN inv3 (qSubN (qNeg (qMulN (QInt.ofInt 6) (qMulN k2Q (qMulN vmQ dQ))))
                                 (qMulN (QInt.ofInt 6) (qMulN k2Q (qMulN bHiQ s2Q))))
    let c4Q := qMulN inv3 (qSubN (qNeg (qMulN r04Q dQ)) (qMulN bmQ hsQ))
    { fTerms := [], aTerms := [], bTerms := [(4, inv3)]
      cTerms := [(2, c2Q), (4, c4Q)]
      c00B := B.zero }
  else if Nat.beq idx 53 then
    let r02Q := qPow r0Q 2; let r04Q := qPow r02Q 2
    let om2Q := qSubN QInt.one r02Q
    let k2Q := qMulN r02Q om2Q
    let hsQ := qMulN om2Q (qSubN QInt.one (qMulN (QInt.ofInt 3) r02Q))
    let inv3 : QInt := ⟨1, 3⟩
    let c2Q := qMulN inv3 (qAddN (qMulN (QInt.ofInt 6) (qMulN k2Q (qMulN vmQ dQ)))
                                 (qMulN (QInt.ofInt 12) (qMulN k2Q (qMulN bLoQ vmQ))))
    let c4Q := qMulN inv3 (qAddN (qMulN r04Q dQ) (qMulN bmQ hsQ))
    { fTerms := [], aTerms := [], bTerms := [(4, qNeg inv3)]
      cTerms := [(2, c2Q), (4, c4Q)]
      c00B := B.zero }
  else if Nat.beq idx 54 then
    let s2Q := qSecSlope vLoQ vHiQ 2
    let c2Q := qSubN (qMulN (QInt.ofInt 3) (qPow vmQ 2))
                     (qMulN (QInt.ofInt 2) (qMulN (qPow bHiQ 2) s2Q))
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, c2Q), (6, ⟨-1, 15⟩)]
      c00B := B.zero }
  else if Nat.ble idx 57 then
    let j := Nat.sub idx 51
    let cj := Base97Eval.chooseNat j 2
    let sjm1 := qSecSlope vLoQ vHiQ (Nat.sub j 1)
    let c2Q := qSubN (qMulN (QInt.ofNat j) (qPow vmQ (Nat.sub j 1)))
                     (qMulN (QInt.ofNat cj) (qMulN (qPow bHiQ 2) sjm1))
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, c2Q), (Nat.mul 2 j, ⟨-1, Base97Eval.dfactOddNat j⟩)]
      c00B := B.zero }
  else if Nat.ble idx 66 then
    let (z3Q, z5Q) := chaosZ3Z5Q idx
    let (z3B, z5B) := Base97Eval.chaosZ3Z5 idx
    let r02Q := qPow r0Q 2; let r03Q := qMulN r02Q r0Q
    let k3Q := qMulN (qPow r0Q 5) (qSubN QInt.one r0Q)
    let k5Q := qMulN (qPow r0Q 7) (qSubN QInt.one r03Q)
    let k3B := B.mul (B.powNat r0B 5) (B.sub B.one r0B)
    let k5B := B.mul (B.powNat r0B 7) (B.sub B.one (B.powNat r0B 3))
    let z32Q := qPow z3Q 2; let z52Q := qPow z5Q 2
    let z32B := B.sq z3B; let z52B := B.sq z5B
    let s3Q := qSecSlope vLoQ vHiQ 3
    let s5Q := qSecSlope vLoQ vHiQ 5
    let (_, i3B) := Base97Eval.secPowB bp 3
    let (_, i5B) := Base97Eval.secPowB bp 5
    let eaB := Base97Eval.eaB bp
    let c0B := B.add (B.neg (B.mul (B.mul k3B z32B) (B.mul (B.ofRat 3 2) i3B)))
                     (B.mul k5B (B.sub (B.add (B.mul (B.ofInt 30) (B.mul z5B i3B))
                                              (B.mul (B.scalePow2 z5B 1) eaB))
                                       (B.mul (B.ofInt 120) (B.mul z52B i5B))))
    let c2Q := qAddN (qSubN (qNeg (qMulN r02Q (qSubN QInt.one r0Q)))
                            (qMulN (qMulN k3Q z32Q) (qMulN ⟨3, 2⟩ s3Q)))
                     (qMulN k5Q (qSubN (qMulN (QInt.ofInt 30) (qMulN z5Q s3Q))
                                       (qMulN (QInt.ofInt 120) (qMulN z52Q s5Q))))
    let c3Q := qAddN (qNeg (qMulN k3Q (qMulN (qMulN (QInt.ofInt 2) z3Q) cQ)))
                     (qMulN k5Q (qMulN (QInt.ofInt 20) (qMulN z5Q (qMulN vmQ cQ))))
    let c4Q := qSubN (qMulN k3Q (qAddN (qMulN (QInt.ofInt 2) z3Q) (qMulN z32Q (qMulN ⟨9, 4⟩ vLoQ))))
                     (qMulN k5Q (qMulN (QInt.ofInt 5) (qMulN z5Q vmQ)))
    let c5Q := qNeg (qMulN k5Q (qMulN (QInt.ofInt 2) (qMulN z5Q cQ)))
    let c6Q := qSubN (qNeg (qMulN (qMulN k3Q z32Q) ⟨3, 4⟩))
                     (qMulN k5Q (qMulN (QInt.ofInt 3) z5Q))
    { fTerms := [(2, 0, QInt.one), (1, 0, qNeg (qMulN r02Q cQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, c2Q), (3, c3Q), (4, c4Q), (5, c5Q), (6, c6Q)]
      c00B := c0B }
  else if Nat.ble idx 96 then
    let wMinB := Base97Eval.rowWMinB bp
    let bHi2B := B.sq bp.bHiB
    let c0B := Base97Eval.khintchineC0B bHi2B wMinB
    let (sRP, capB) :=
      if Nat.ble idx 82 then (Base97Eval.tsRat (Nat.sub idx 76), c0B)
      else if Nat.ble idx 89 then (Base97Eval.tsRat (Nat.sub idx 83), Base97Eval.khintchineRefCapB c0B)
      else (Base97Eval.tsRat (Nat.sub idx 90), Base97Eval.khintchineSteinCapB bHi2B wMinB c0B)
    let aQ := qSubN (qMulN ⟨3, 2⟩ (rpToQ sRP)) ⟨399, 500⟩
    let aB := B.sub (B.mul (B.ofRat 3 2) (Base97Eval.qToB sRP)) Base97Eval.kappaB
    let dCoeffB := B.sub aB capB
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, aQ)]
      c00B := B.mul (B.mul dCoeffB bSumB) dB }
  else if Nat.ble idx 102 then
    let eB := Base97Eval.rhcExpB bp
    if Nat.beq idx 99 then
      let vLoB := B.neg (Base97Eval.rpow01Ball (B.scalePow2 (B.sub B.one bp.bLoB) (-1)) eB)
      let vHiB := B.neg (Base97Eval.rpow01Ball (B.scalePow2 (B.sub B.one bp.bHiB) (-1)) eB)
      let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
      { fTerms := [], aTerms := [], bTerms := [], cTerms := []
        c00B := B.neg (B.mul mB dB), wU := QInt.one }
    else if Nat.beq idx 100 then
      let vLoB := B.neg (Base97Eval.rpow01Ball bp.bLoB eB)
      let vHiB := B.neg (Base97Eval.rpow01Ball bp.bHiB eB)
      let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
      { fTerms := [], aTerms := [], bTerms := [], cTerms := []
        c00B := B.neg (B.mul mB dB), wB := QInt.one }
    else if Nat.beq idx 101 then
      let vLoB := B.neg (Base97Eval.rpow01Ball (B.sub B.one bp.bLoB) eB)
      let vHiB := B.neg (Base97Eval.rpow01Ball (B.sub B.one bp.bHiB) eB)
      let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
      { fTerms := [], aTerms := [], bTerms := [], cTerms := []
        c00B := B.neg (B.mul mB dB), wOB := QInt.one }
    else
      let vLoB := B.neg (Base97Eval.rpow01Ball (B.scalePow2 (B.add B.one bp.bLoB) (-1)) eB)
      let vHiB := B.neg (Base97Eval.rpow01Ball (B.scalePow2 (B.add B.one bp.bHiB) (-1)) eB)
      let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
      { fTerms := [], aTerms := [], bTerms := [], cTerms := []
        c00B := B.neg (B.mul mB dB), wV := QInt.one }
  else if Nat.ble idx 106 then
    let k := Base97Eval.hcCompK (Nat.sub idx 103)
    let eB := Base97Eval.hcExpB bp k
    let vLoB := Base97Eval.rpow01Ball (B.sub B.one bp.bLoB) eB
    let vHiB := Base97Eval.rpow01Ball (B.sub B.one bp.bHiB) eB
    let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
    { fTerms := binomOnePlusQ k true
      aTerms := [], bTerms := [], cTerms := []
      c00B := B.sub B.one (B.mul mB dB) }
  else if Nat.ble idx 110 then
    let k := Base97Eval.hcCompK (Nat.sub idx 107)
    let eB := Base97Eval.hcExpB bp k
    let vLoB := Base97Eval.rpow01Ball (B.scalePow2 (B.add B.one bp.bLoB) (-1)) eB
    let vHiB := Base97Eval.rpow01Ball (B.scalePow2 (B.add B.one bp.bHiB) (-1)) eB
    let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
    { fTerms := hcUVPolyQ k false
      aTerms := [], bTerms := [], cTerms := []
      c00B := B.sub (B.ofRat 1 (Nat.pow 2 k)) (B.mul mB dB) }
  else
    let k := Base97Eval.hcFullK (Nat.sub idx 111)
    { fTerms := hcFPolyQ k r0Q
      aTerms := [], bTerms := [], cTerms := []
      c00B := B.ofRat 1 (Nat.pow 2 k) }

/-! ## 4. Auxiliary Cut Specifications: Fourier (`98, 115..132`), `weven`, `ep3`, and `lorenz` -/

/-- Exact objective selector matching `YuQ9.Cert.FourierEval.FourierObj`. -/
inductive FourierObjKind where
  | w1d
  | coupled (m : RatPair)
  deriving Repr, DecidableEq

/-- One global 2D affine Fourier cut on `[bLo, bHi] × [vLo, vHi]`. -/
structure FourierCutEntry where
  bLo   : RatPair
  bHi   : RatPair
  vLo   : RatPair
  vHi   : RatPair
  obj   : FourierObjKind
  uGlob : RatPair
  gB    : RatPair
  gV    : RatPair
  deriving Repr, DecidableEq

/-- One `fourier_w1d` box exclusion entry on `[bLo, bHi] × [vLo, vHi]`. -/
structure FourierExclEntry where
  bLo : RatPair
  bHi : RatPair
  vLo : RatPair
  vHi : RatPair
  deriving Repr, DecidableEq

/-- One active Fourier row usage (`98, 115..132`) referencing `cutIdx` in the cover's cut table. -/
structure FourierRowUse where
  rowIdx : Nat
  w      : RatPair
  cutIdx : Nat
  deriving Repr

/-- The 5 coupled `(W₁(d), E[Y⁴])` slopes matching `exact_fourier_w1d.EY4_SLOPES`. -/
def ey4SlopeRP : Nat → RatPair
  | 0 => (2, 5)
  | 1 => (4, 5)
  | 2 => (7, 5)
  | 3 => (11, 5)
  | _ => (7, 2)

/-- Expected `FourierObjKind` for Fourier row index `rowIdx ∈ {98, 115..132}`. -/
def fourierRowExpectedObj (rowIdx : Nat) : Option FourierObjKind :=
  if bor (Nat.beq rowIdx 98) (bor (Nat.beq rowIdx 115) (Nat.beq rowIdx 116)) then
    some .w1d
  else if Nat.beq rowIdx 117 then
    some (.coupled (0, 1))
  else if band (Nat.ble 118 rowIdx) (Nat.ble rowIdx 132) then
    some (.coupled (ey4SlopeRP (Nat.div (Nat.sub rowIdx 118) 3)))
  else
    none

/-- Exact rational equality of two `FourierObjKind`s. -/
def fourierObjEq : FourierObjKind → FourierObjKind → Bool
  | .w1d, .w1d => true
  | .coupled m1, .coupled m2 => Base97Eval.qEq m1 m2
  | _, _ => false

/-- Validate a `FourierRowUse` against `bp` and `fTable`, returning the resolved `FourierCutEntry`. -/
def lookupFourierCut (bp : BoxParams) (fTable : List FourierCutEntry) (u : FourierRowUse) :
    Option FourierCutEntry :=
  match fourierRowExpectedObj u.rowIdx, listGet? fTable u.cutIdx with
  | some expObj, some e =>
    let ok :=
      band (Base97Eval.qLe (0, 1) u.w)
      (band (Base97Eval.qEq e.bLo bp.bLo)
      (band (Base97Eval.qEq e.bHi bp.bHi)
      (band (Base97Eval.qEq e.vLo bp.vLo)
      (band (Base97Eval.qEq e.vHi bp.vHi)
      (band (fourierObjEq e.obj expObj)
      (band (Base97Eval.qValid e.uGlob)
      (band (Base97Eval.qValid e.gB) (Base97Eval.qValid e.gV))))))))
    bsel ok (some e) none
  | _, _ => none

/-- Exact separable polynomial + `Ball96` constant of a validated Fourier row (`98, 115..132`). -/
def fourierRowExactPoly (bp : BoxParams) (rowIdx : Nat) (e : FourierCutEntry) (st : SrcState) :
    DualPolyAcc :=
  let dQ := srcDQ st; let dB := st.dB
  let r0Q := rpToQ bp.r0; let r02Q := qPow r0Q 2; let r04Q := qPow r02Q 2
  let bLoQ := rpToQ bp.bLo; let bHiQ := rpToQ bp.bHi
  let vLoQ := rpToQ bp.vLo; let vHiQ := rpToQ bp.vHi
  let bSumQ := qAddN bLoQ bHiQ
  let vSumQ := qAddN vLoQ vHiQ
  let gBQ := rpToQ e.gB; let gVQ := rpToQ e.gV
  let mWQ := qAddN (qMulN (qSubN QInt.one r04Q) bSumQ) r04Q
  let mTiltQ := qMulN (qSubN QInt.one r02Q) bSumQ
  let mDbQ := qAddN (qMulN (qSubN QInt.one r02Q) bSumQ) r02Q
  if Nat.beq rowIdx 98 then
    let cfac := qSubN r02Q r04Q
    let dCoeff := qAddN (qNeg mWQ) (qMulN cfac gBQ)
    { fTerms := [(0, 2, QInt.one)], aTerms := [], bTerms := []
      cTerms := [(2, qMulN cfac gVQ)]
      c00B := B.mul (qIntToB dCoeff) dB }
  else if Nat.beq rowIdx 115 then
    let cfac := qMulN r02Q (qSubN QInt.one r0Q)
    let dCoeff := qAddN (qNeg mTiltQ) (qMulN cfac gBQ)
    { fTerms := [(0, 2, QInt.one), (0, 1, qNeg (qMulN r02Q dQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, qMulN cfac gVQ)]
      c00B := B.mul (qIntToB dCoeff) dB }
  else if Nat.beq rowIdx 116 then
    let cfac := qSubN r0Q r02Q
    let dCoeff := qAddN (qNeg mDbQ) (qMulN cfac gBQ)
    { fTerms := [(0, 1, dQ)], aTerms := [], bTerms := []
      cTerms := [(2, qMulN cfac gVQ)]
      c00B := B.mul (qIntToB dCoeff) dB }
  else if Nat.beq rowIdx 117 then
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(4, QInt.one), (2, qAddN (qMulN (QInt.ofInt (-3)) vSumQ) gVQ)]
      c00B := B.mul (qIntToB gBQ) dB }
  else
    let off0 := Nat.sub rowIdx 118
    let kS := Nat.div off0 3
    let sub := Nat.mod off0 3
    let mSQ := rpToQ (ey4SlopeRP kS)
    let y2Coeff := qAddN (qMulN (QInt.ofInt (-3)) vSumQ) gVQ
    if Nat.beq sub 0 then
      let α := qDivN (qMulN r02Q (qSubN QInt.one r0Q)) mSQ
      let dCoeff := qAddN (qNeg mTiltQ) (qMulN α gBQ)
      { fTerms := [(0, 2, QInt.one), (0, 1, qNeg (qMulN r02Q dQ))]
        aTerms := [], bTerms := []
        cTerms := [(4, α), (2, qMulN α y2Coeff)]
        c00B := B.mul (qIntToB dCoeff) dB }
    else if Nat.beq sub 1 then
      let α := qDivN (qSubN r02Q r04Q) mSQ
      let dCoeff := qAddN (qNeg mWQ) (qMulN α gBQ)
      { fTerms := [(0, 2, QInt.one)]
        aTerms := [], bTerms := []
        cTerms := [(4, α), (2, qMulN α y2Coeff)]
        c00B := B.mul (qIntToB dCoeff) dB }
    else
      let α := qDivN (qSubN r0Q r02Q) mSQ
      let dCoeff := qAddN (qNeg mDbQ) (qMulN α gBQ)
      { fTerms := [(0, 1, dQ)]
        aTerms := [], bTerms := []
        cTerms := [(4, α), (2, qMulN α y2Coeff)]
        c00B := B.mul (qIntToB dCoeff) dB }

/-- `Ball96` RHS upper bound of a validated Fourier row (`98, 115..132`) uniformly over `r ∈ [0, r0]`. -/
def fourierRowRhsB (bp : BoxParams) (rowIdx : Nat) (e : FourierCutEntry) : B :=
  let r0B := bp.r0B; let r02B := B.sq r0B; let r04B := B.sq r02B
  let bProdB := B.mul bp.bLoB bp.bHiB
  let vProdB := B.mul bp.vLoB bp.vHiB
  let uB := Base97Eval.qToB e.uGlob
  let gBB := Base97Eval.qToB e.gB; let gVB := Base97Eval.qToB e.gV
  let shiftB := B.add (B.mul gBB bp.bLoB) (B.mul gVB bp.vLoB)
  if Nat.beq rowIdx 98 then
    B.add (B.neg (B.mul (B.sub B.one r04B) bProdB))
          (B.mul (B.sub r02B r04B) (B.add uB shiftB))
  else if Nat.beq rowIdx 115 then
    B.add (B.neg (B.mul (B.sub B.one r02B) bProdB))
          (B.mul (B.mul r02B (B.sub B.one r0B)) (B.add uB shiftB))
  else if Nat.beq rowIdx 116 then
    B.add (B.neg (B.mul (B.sub B.one r02B) bProdB))
          (B.mul (B.sub r0B r02B) (B.add uB shiftB))
  else if Nat.beq rowIdx 117 then
    B.add (B.add (B.mul (B.ofInt (-3)) vProdB) uB) shiftB
  else
    let off0 := Nat.sub rowIdx 118
    let kS := Nat.div off0 3
    let sub := Nat.mod off0 3
    let mSB := Base97Eval.qToB (ey4SlopeRP kS)
    let rhsBase := B.add (B.add uB (B.mul (B.ofInt (-3)) vProdB)) shiftB
    if Nat.beq sub 0 then
      let αB := B.div (B.mul r02B (B.sub B.one r0B)) mSB
      B.add (B.neg (B.mul (B.sub B.one r02B) bProdB)) (B.mul αB rhsBase)
    else if Nat.beq sub 1 then
      let αB := B.div (B.sub r02B r04B) mSB
      B.add (B.neg (B.mul (B.sub B.one r04B) bProdB)) (B.mul αB rhsBase)
    else
      let αB := B.div (B.sub r0B r02B) mSB
      B.add (B.neg (B.mul (B.sub B.one r02B) bProdB)) (B.mul αB rhsBase)

/-- Optional even-degree spectral cap cut (`weven`) on a certified leaf. -/
structure WevenLeafSpec where
  sigma : RatPair
  w1    : RatPair
  w2    : RatPair
  w3    : RatPair
  deriving Repr

/-- Exact polynomial + `Ball96` constant of the three `weven` spectral rows. -/
def wevenExactPoly (bp : BoxParams) (wev : WevenLeafSpec) (st : SrcState) (acc : DualPolyAcc) :
    DualPolyAcc :=
  let cQ := srcCQ st; let dB := st.dB
  let r0Q := rpToQ bp.r0; let r02Q := qPow r0Q 2; let r03Q := qMulN r02Q r0Q
  let r04Q := qPow r02Q 2; let r06Q := qMulN r04Q r02Q
  let r0B := bp.r0B
  let p1 : DualPolyAcc :=
    { fTerms := [(2, 0, QInt.one)], aTerms := [], bTerms := []
      cTerms := [(2, qNeg (qSubN r02Q r06Q))]
      c00B := B.mul (B.powNat r0B 6) dB }
  let p2 : DualPolyAcc :=
    { fTerms := [(1, 0, cQ)], aTerms := [], bTerms := []
      cTerms := [(2, qNeg (qSubN r0Q r03Q))]
      c00B := B.mul (B.powNat r0B 3) dB }
  let p3 : DualPolyAcc :=
    { fTerms := [(2, 0, QInt.one), (1, 0, qNeg (qMulN r03Q cQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, qNeg (qSubN r02Q r04Q))]
      c00B := B.zero }
  let a1 := bsel (intBeq wev.w1.1 0) acc (DualPolyAcc.addScaled (rpToQ wev.w1) (Base97Eval.qToB wev.w1) acc p1)
  let a2 := bsel (intBeq wev.w2.1 0) a1  (DualPolyAcc.addScaled (rpToQ wev.w2) (Base97Eval.qToB wev.w2) a1 p2)
  bsel (intBeq wev.w3.1 0) a2 (DualPolyAcc.addScaled (rpToQ wev.w3) (Base97Eval.qToB wev.w3) a2 p3)

/-- Validate `weven` parameters and compute its `Ball96` RHS upper bound via `wevenCapBall`. -/
def wevenEvalRhsB (bp : BoxParams) (wev : WevenLeafSpec) : Bool × B :=
  let ok :=
    band (Base97Eval.qLt (0, 1) wev.sigma)
    (band (Base97Eval.qLe (0, 1) wev.w1)
    (band (Base97Eval.qLe (0, 1) wev.w2) (Base97Eval.qLe (0, 1) wev.w3)))
  let sigB := Base97Eval.qToB wev.sigma
  let alphaB := Base97Eval.peanoSteinAlphaBall bp.bHiB bp.vLoB
  let wevB := Base97Eval.wevenCapBall bp.bLoB bp.bHiB bp.vLoB bp.vHiB sigB alphaB
  let r1 := B.mul (Base97Eval.qToB wev.w1) (Base97Eval.wevenRow1RhsBall bp.r0B wevB)
  let r2 := B.mul (Base97Eval.qToB wev.w2) (Base97Eval.wevenRow2RhsBall bp.r0B wevB)
  let r3 := B.mul (Base97Eval.qToB wev.w3) (Base97Eval.wevenRow3RhsBall bp.r0B wevB)
  (band ok wevB.ok, B.add (B.add r1 r2) r3)

/-- Active Lorenz channel selector (ready for interior leaves; empty on exterior covers). -/
inductive LorenzChan where
  | b
  | oneSubB
  | u
  | v
  | f
  deriving Repr, DecidableEq

/-- One active Lorenz hinge cut (`ch`, threshold `tau ∈ (0, 1)`, weight `w ≥ 0`, certified RHS `rhs`). -/
structure LorenzCutUse where
  ch  : LorenzChan
  tau : RatPair
  w   : RatPair
  rhs : RatPair
  deriving Repr

/-- Expected affine hinge forms `(c0, ca, cb, wEff)` representing `wEff * max(0, c0 + ca*a + cb*b)`. -/
def lorenzExpectedHinges (r0 : QInt) (u : LorenzCutUse) : List (QInt × QInt × QInt × QInt) :=
  let tau := rpToQ u.tau
  let w := rpToQ u.w
  let w2 := qMulN QInt.half w
  let w4 := qMulN ⟨1, 4⟩ w
  let halfSubTau := qSubN QInt.half tau
  let halfR0 := qMulN QInt.half r0
  match u.ch with
  | .b       => [(qNeg tau, QInt.zero, QInt.one, w)]
  | .oneSubB => [(qSubN QInt.one tau, QInt.zero, QInt.ofInt (-1), w)]
  | .u       => [(halfSubTau, QInt.half, QInt.ofInt (-1) |> qMulN QInt.half, w2),
                 (halfSubTau, qNeg QInt.half, qNeg QInt.half, w2)]
  | .v       => [(halfSubTau, QInt.half, QInt.half, w2),
                 (halfSubTau, qNeg QInt.half, QInt.half, w2)]
  | .f       => [(halfSubTau, QInt.half, halfR0, w4),
                 (halfSubTau, qNeg QInt.half, qNeg halfR0, w4),
                 (halfSubTau, QInt.half, qNeg halfR0, w4),
                 (halfSubTau, qNeg QInt.half, halfR0, w4)]

/-! ## 5. Exact Polynomial / Hinge / EP3 / RHC Comparison Against `Poly3DSpec` -/

/-- Check every monomial in `L : List (Nat × Nat × QInt)` has `1 ≤ ia + ib ≤ 8` and `q.valid`. -/
def biKeyOk (p : Nat × Nat × QInt) : Bool :=
  let s := Nat.add p.1 p.2.1
  band (Nat.ble 1 s) (band (Nat.ble s 8) p.2.2.valid)

/-- Check every monomial in `L : List (Nat × QInt)` has `1 ≤ iy ≤ maxDeg` and `q.valid`. -/
def uniKeyOk (maxDeg : Nat) (p : Nat × QInt) : Bool :=
  band (Nat.ble 1 p.1) (band (Nat.ble p.1 maxDeg) p.2.valid)

/-- Check every `spec.fTerms` monomial has `ia + ib ≤ 8`. -/
def specBiKeyOk (p : Nat × Nat × Int) : Bool :=
  Nat.ble (Nat.add p.1 p.2.1) 8

/-- Check every `spec.{a,b,c}Terms` monomial has `1 ≤ iy ≤ maxDeg` (or `0 ≤ iy ≤ maxDeg` for `cTerms`). -/
def specUniKeyOk (minDeg maxDeg : Nat) (p : Nat × Int) : Bool :=
  band (Nat.ble minDeg p.1) (Nat.ble p.1 maxDeg)

/-- Sum `QInt` coefficients matching `(ia, ib)` in `L`. -/
def sumBiQ (ia ib : Nat) : List (Nat × Nat × QInt) → QInt → QInt
  | [], acc => acc
  | (i, j, q) :: rest, acc =>
    let acc' := bsel (band (Nat.beq i ia) (Nat.beq j ib)) (DualPolyAcc.addQSkipZero acc q) acc
    sumBiQ ia ib rest acc'

/-- Sum `Int` numerators matching `(ia, ib)` in `spec.fTerms`. -/
def sumBiSpec (ia ib : Nat) : List (Nat × Nat × Int) → Int → Int
  | [], acc => acc
  | (i, j, c) :: rest, acc =>
    let acc' := bsel (band (Nat.beq i ia) (Nat.beq j ib)) (Int.add acc c) acc
    sumBiSpec ia ib rest acc'

/-- Sum `QInt` coefficients matching `iy` in `L`. -/
def sumUniQ (iy : Nat) : List (Nat × QInt) → QInt → QInt
  | [], acc => acc
  | (k, q) :: rest, acc =>
    let acc' := bsel (Nat.beq k iy) (DualPolyAcc.addQSkipZero acc q) acc
    sumUniQ iy rest acc'

/-- Sum `Int` numerators matching `iy` in `spec.{a,b,c}Terms`. -/
def sumUniSpec (iy : Nat) : List (Nat × Int) → Int → Int
  | [], acc => acc
  | (k, c) :: rest, acc =>
    let acc' := bsel (Nat.beq k iy) (Int.add acc c) acc
    sumUniSpec iy rest acc'

/-- Check `q == specNum / denP` via exact cross-multiplication (avoiding `gcd` with large `denP`). -/
def qEqIntDiv (q : QInt) (specNum : Int) (denP : Nat) : Bool :=
  band q.valid
    (band (Nat.blt 0 denP)
          (intBeq (Int.mul q.n (Int.ofNat denP)) (Int.mul specNum (Int.ofNat q.d))))

/-- Check all non-constant bivariate slots `1 ≤ ia + ib ≤ 8` match `spec.fTerms / spec.denP`. -/
def checkBiSlotsAux (accL : List (Nat × Nat × QInt)) (specL : List (Nat × Nat × Int)) (denP : Nat)
    (ia : Nat) : Nat → Bool
  | 0 =>
    bsel (Nat.beq ia 0) true
      (qEqIntDiv (sumBiQ ia 0 accL QInt.zero) (sumBiSpec ia 0 specL 0) denP)
  | ib + 1 =>
    band (qEqIntDiv (sumBiQ ia (ib + 1) accL QInt.zero) (sumBiSpec ia (ib + 1) specL 0) denP)
         (checkBiSlotsAux accL specL denP ia ib)

def checkBiAllLoop (accL : List (Nat × Nat × QInt)) (specL : List (Nat × Nat × Int)) (denP : Nat) :
    Nat → Bool
  | 0 => checkBiSlotsAux accL specL denP 0 8
  | ia + 1 =>
    band (checkBiSlotsAux accL specL denP (ia + 1) (Nat.sub 8 (ia + 1)))
         (checkBiAllLoop accL specL denP ia)

/-- Check all non-constant bivariate terms of `accL` match `specL / denP`. -/
def checkBiMatch (accL : List (Nat × Nat × QInt)) (specL : List (Nat × Nat × Int)) (denP : Nat) : Bool :=
  band (Nat.blt 0 denP)
  (band (accL.all biKeyOk)
  (band (specL.all specBiKeyOk)
        (checkBiAllLoop accL specL denP 8)))

/-- Check all univariate slots `1 ≤ iy ≤ deg` match `specL / denP`. -/
def checkUniSlotsLoop (accL : List (Nat × QInt)) (specL : List (Nat × Int)) (denP : Nat) :
    Nat → Bool
  | 0 => true
  | iy + 1 =>
    band (qEqIntDiv (sumUniQ (iy + 1) accL QInt.zero) (sumUniSpec (iy + 1) specL 0) denP)
         (checkUniSlotsLoop accL specL denP iy)

def checkUniMatch (minSpecDeg maxDeg : Nat) (accL : List (Nat × QInt)) (specL : List (Nat × Int))
    (denP : Nat) : Bool :=
  band (Nat.blt 0 denP)
  (band (accL.all (uniKeyOk maxDeg))
  (band (specL.all (specUniKeyOk minSpecDeg maxDeg))
        (checkUniSlotsLoop accL specL denP maxDeg)))

/-- Check `spec.ep3s` matches `ep3 : List (RatPair × RatPair)` lockstep. -/
def checkEp3Match : List (RatPair × RatPair) → List Ep3Spec → Bool
  | [], [] => true
  | (t, w) :: es, sp :: sps =>
    band (YuQ9.Cert.qEq (rpToQ t) (ratQToQ sp.t))
    (band (YuQ9.Cert.qEq (rpToQ w) ⟨sp.wNum, sp.wDen⟩)
          (checkEp3Match es sps))
  | _, _ => false

/-- Check one `HingeSpec` matches expected `(c0, ca, cb, wEff)` via exact rational scaling
`wSpec * (line.c0, line.ca, line.cb) = wEff * (c0, ca, cb)` with `wSpec ≥ 0`. -/
def checkOneHinge (exp : QInt × QInt × QInt × QInt) (h : HingeSpec) : Bool :=
  let (c0, ca, cb, wEff) := exp
  let wSp : QInt := ⟨h.wNum, h.wDen⟩
  band (YuQ9.Cert.qLe QInt.zero wSp)
  (band (YuQ9.Cert.qEq (qMulN wSp (QInt.ofInt h.line.c0)) (qMulN wEff c0))
  (band (YuQ9.Cert.qEq (qMulN wSp (QInt.ofInt h.line.ca)) (qMulN wEff ca))
        (YuQ9.Cert.qEq (qMulN wSp (QInt.ofInt h.line.cb)) (qMulN wEff cb))))

def checkHingeList : List (QInt × QInt × QInt × QInt) → List HingeSpec → Bool
  | [], [] => true
  | e :: es, h :: hs => band (checkOneHinge e h) (checkHingeList es hs)
  | _, _ => false

def expandLorenzHinges (r0 : QInt) : List LorenzCutUse → List (QInt × QInt × QInt × QInt)
  | [] => []
  | u :: us =>
    bsel (intBeq u.w.1 0) (expandLorenzHinges r0 us)
      (List.append (lorenzExpectedHinges r0 u) (expandLorenzHinges r0 us))

/-- Accumulate the 6 canonical `√·`-RHC channel weights `(u1, u2, b, 1-b, v1, v2)` from `spec.rhcs`. -/
structure RhcWeights6 where
  wU1 : QInt := QInt.zero
  wU2 : QInt := QInt.zero
  wB  : QInt := QInt.zero
  wOB : QInt := QInt.zero
  wV1 : QInt := QInt.zero
  wV2 : QInt := QInt.zero

def lineEq (L : LineI) (c0 ca cb : Int) : Bool :=
  band (intBeq L.c0 c0) (band (intBeq L.ca ca) (intBeq L.cb cb))

def accumSpecRhcs : List RhcSpec → RhcWeights6 → Bool × RhcWeights6
  | [], acc => (true, acc)
  | r :: rs, acc =>
    let wQ : QInt := ⟨r.wNum, r.wDen⟩
    if bnot wQ.valid then (false, acc)
    else if band (Nat.beq r.rDen 2) (lineEq r.line 1 1 (-1)) then
      accumSpecRhcs rs { acc with wU1 := DualPolyAcc.addQSkipZero acc.wU1 wQ }
    else if band (Nat.beq r.rDen 2) (lineEq r.line 1 (-1) (-1)) then
      accumSpecRhcs rs { acc with wU2 := DualPolyAcc.addQSkipZero acc.wU2 wQ }
    else if band (Nat.beq r.rDen 1) (lineEq r.line 0 0 1) then
      accumSpecRhcs rs { acc with wB := DualPolyAcc.addQSkipZero acc.wB wQ }
    else if band (Nat.beq r.rDen 1) (lineEq r.line 1 0 (-1)) then
      accumSpecRhcs rs { acc with wOB := DualPolyAcc.addQSkipZero acc.wOB wQ }
    else if band (Nat.beq r.rDen 2) (lineEq r.line 1 1 1) then
      accumSpecRhcs rs { acc with wV1 := DualPolyAcc.addQSkipZero acc.wV1 wQ }
    else if band (Nat.beq r.rDen 2) (lineEq r.line 1 (-1) 1) then
      accumSpecRhcs rs { acc with wV2 := DualPolyAcc.addQSkipZero acc.wV2 wQ }
    else (false, acc)

/-- Check `spec.rhcs` matches `acc`'s exact RHC channel weights `(wU/2, wU/2, wB, wOB, wV/2, wV/2)`. -/
def checkRhcMatch (acc : DualPolyAcc) (rhcs : List RhcSpec) : Bool :=
  match accumSpecRhcs rhcs {} with
  | (false, _) => false
  | (true, rw) =>
    let wUHalf := qMulN QInt.half acc.wU
    let wVHalf := qMulN QInt.half acc.wV
    band (YuQ9.Cert.qEq rw.wU1 wUHalf)
    (band (YuQ9.Cert.qEq rw.wU2 wUHalf)
    (band (YuQ9.Cert.qEq rw.wB  acc.wB)
    (band (YuQ9.Cert.qEq rw.wOB acc.wOB)
    (band (YuQ9.Cert.qEq rw.wV1 wVHalf)
          (YuQ9.Cert.qEq rw.wV2 wVHalf)))))

/-- Exact `Ball96` enclosure of `spec`'s constant term `(sumBiSpec 0 0 fTerms + sumUniSpec 0 cTerms) / denP`. -/
def specConstB (spec : Poly3DSpec) : B :=
  let cNum := Int.add (sumBiSpec 0 0 spec.fTerms 0) (sumUniSpec 0 spec.cTerms 0)
  bsel (Nat.blt 0 spec.denP) (B.ofRat cNum spec.denP) ⟨0, 0, false⟩

/-! ## 6. Complete Leaf Bridge & Expectation Gap Checker -/

/-- Complete dual certificate payload for one certified 3D leaf. -/
structure CertLeafData where
  lid     : Nat
  box     : Box3D
  eqs     : List (Nat × RatPair)
  lam     : List (Nat × RatPair)
  fourier : List FourierRowUse := []
  weven   : Option WevenLeafSpec := none
  ep3     : List (RatPair × RatPair) := []
  lorenz  : List LorenzCutUse := []

def foldEqsExact (bp : BoxParams) (st : SrcState) :
    List (Nat × RatPair) → DualPolyAcc → Bool × DualPolyAcc
  | [], acc => (true, acc)
  | (j, q) :: rest, acc =>
    let okJ := band (Nat.ble j 4) (Base97Eval.qValid q)
    if bnot okJ then (false, acc)
    else
      let acc' := DualPolyAcc.addScaled (rpToQ q) (Base97Eval.qToB q) acc (eqExactPoly bp j st)
      foldEqsExact bp st rest acc'

def foldRowsExact (bp : BoxParams) (st : SrcState) :
    List (Nat × RatPair) → DualPolyAcc → Bool × DualPolyAcc
  | [], acc => (true, acc)
  | (idx, q) :: rest, acc =>
    let okR := band (Base97Eval.isRowAllowed bp idx) (Base97Eval.qLe (0, 1) q)
    if bnot okR then (false, acc)
    else
      let acc' := DualPolyAcc.addScaled (rpToQ q) (Base97Eval.qToB q) acc (rowExactPoly bp idx st)
      foldRowsExact bp st rest acc'

def foldFourierExact (bp : BoxParams) (fTable : List FourierCutEntry) (st : SrcState) :
    List FourierRowUse → DualPolyAcc → Bool × DualPolyAcc
  | [], acc => (true, acc)
  | u :: rest, acc =>
    match lookupFourierCut bp fTable u with
    | none => (false, acc)
    | some e =>
      let acc' := DualPolyAcc.addScaled (rpToQ u.w) (Base97Eval.qToB u.w) acc
                    (fourierRowExactPoly bp u.rowIdx e st)
      foldFourierExact bp fTable st rest acc'

def foldFourierRhs (bp : BoxParams) (fTable : List FourierCutEntry) :
    List FourierRowUse → B → Bool × B
  | [], acc => (true, acc)
  | u :: rest, acc =>
    match lookupFourierCut bp fTable u with
    | none => (false, acc)
    | some e =>
      let acc' := B.add acc (B.mul (Base97Eval.qToB u.w) (fourierRowRhsB bp u.rowIdx e))
      foldFourierRhs bp fTable rest acc'

def foldEp3Rhs (bp : BoxParams) : List (RatPair × RatPair) → B → Bool × B
  | [], acc => (true, acc)
  | (t, w) :: rest, acc =>
    let ok := band (Base97Eval.qLt (0, 1) t) (Base97Eval.qLe (0, 1) w)
    if bnot ok then (false, acc)
    else
      let acc' := B.add acc (B.mul (Base97Eval.qToB w)
                    (Base97Eval.ep3RhsBall (Base97Eval.qToB t) bp.vHiB))
      foldEp3Rhs bp rest acc'

def foldLorenzRhs : List LorenzCutUse → B → Bool × B
  | [], acc => (true, acc)
  | u :: rest, acc =>
    let ok :=
      band (Base97Eval.qLt (0, 1) u.tau)
      (band (Base97Eval.qLt u.tau (1, 1))
      (band (Base97Eval.qLe (0, 1) u.w) (Base97Eval.qValid u.rhs)))
    if bnot ok then (false, acc)
    else
      let acc' := B.add acc (B.mul (Base97Eval.qToB u.w) (Base97Eval.qToB u.rhs))
      foldLorenzRhs rest acc'

/-- Check one discrete source state `st ∈ {cm1, c0, cp1}` against `spec : Poly3DSpec`,
returning `(ok, diffB)` where `diffB` encloses `spec_c00 - dual_c00(st)`. -/
def checkStateBridge (bp : BoxParams) (fTable : List FourierCutEntry) (lf : CertLeafData)
    (st : SrcState) (spec : Poly3DSpec) : Bool × B :=
  let initAcc := negSectionObjF9Poly (rpToQ bp.r0)
  match foldEqsExact bp st lf.eqs initAcc with
  | (false, _) => (false, ⟨0, 0, false⟩)
  | (true, acc1) =>
    match foldRowsExact bp st lf.lam acc1 with
    | (false, _) => (false, ⟨0, 0, false⟩)
    | (true, acc2) =>
      match foldFourierExact bp fTable st lf.fourier acc2 with
      | (false, _) => (false, ⟨0, 0, false⟩)
      | (true, acc3) =>
        let acc4 := match lf.weven with
          | none => acc3
          | some wev => wevenExactPoly bp wev st acc3
        let polyOk :=
          band (checkBiMatch acc4.fTerms spec.fTerms spec.denP)
          (band (checkUniMatch 1 5 acc4.aTerms spec.aTerms spec.denP)
          (band (checkUniMatch 1 4 acc4.bTerms spec.bTerms spec.denP)
          (band (checkUniMatch 0 12 acc4.cTerms spec.cTerms spec.denP)
          (band (checkRhcMatch acc4 spec.rhcs)
          (band (checkEp3Match lf.ep3 spec.ep3s)
                (checkHingeList (expandLorenzHinges (rpToQ bp.r0) lf.lorenz) spec.hinges))))))
        let diffB := B.sub (specConstB spec) acc4.c00B
        (band polyOk diffB.ok, diffB)

/-- **Master Pure-`Init` Certified Leaf Checker (`checkCertLeaf`)**:
Verifies:
1. Valid box parameters `bp` (`r0 := rHi`),
2. All Fourier, `weven`, `ep3`, and `lorenz` auxiliary cuts valid with `Ball96` RHS `auxRhsB`,
3. All 3 source states `c ∈ {-1, 0, +1}` match `sM1, s0, sP1` on EVERY non-constant monomial, RHC,
   EP3, and Lorenz hinge with 100% exact rational equality,
4. Constant-term bridge cut `δ_const + δ_d · d` adds `bridgeRhsB := δ_const + max(δ_d B_lo, δ_d B_hi)`,
5. `Base97Eval.evalDualExpectGap bp lf.eqs lf.lam (B.add auxRhsB bridgeRhsB) = true`. -/
def checkCertLeaf (fTable : List FourierCutEntry) (allowW1Range allowW1Ge25 : Bool)
    (lf : CertLeafData) (sM1 s0 sP1 : Poly3DSpec) : Bool :=
  let bp := boxToParams lf.box allowW1Range allowW1Ge25
  if bnot bp.valid then false
  else
  match foldFourierRhs bp fTable lf.fourier B.zero with
  | (false, _) => false
  | (true, rhs1) =>
    let (wevOk, wevRhs) := match lf.weven with
      | none => (true, B.zero)
      | some wev => wevenEvalRhsB bp wev
    if bnot wevOk then false
    else
    match foldEp3Rhs bp lf.ep3 (B.add rhs1 wevRhs) with
    | (false, _) => false
    | (true, rhs2) =>
      match foldLorenzRhs lf.lorenz rhs2 with
      | (false, _) => false
      | (true, auxRhsB) =>
        let (okM1, diffM1) := checkStateBridge bp fTable lf .neg1 sM1
        let (ok0,  diff0)  := checkStateBridge bp fTable lf .zero s0
        let (okP1, diffP1) := checkStateBridge bp fTable lf .pos1 sP1
        if bnot (band okM1 (band ok0 okP1)) then false
        else
          let deltaConstB := B.max B.zero (B.max diffM1 diffP1)
          let deltaDB := B.sub diff0 deltaConstB
          let bridgeRhsB := B.add deltaConstB
            (B.max (B.mul deltaDB bp.bLoB) (B.mul deltaDB bp.bHiB))
          Base97Eval.evalDualExpectGap bp lf.eqs lf.lam (B.add auxRhsB bridgeRhsB)

/-- Lockstep shard checker matching a `List CertLeafData` against an already-compiled
`Poly3D` shard `entries : List (Nat × Int × Poly3DSpec × Poly3DCert)` WITHOUT touching `Poly3DCert`! -/
def checkShardAgainstPoly3D (fTable : List FourierCutEntry) (allowW1Range allowW1Ge25 : Bool) :
    List CertLeafData → List (Nat × Int × Poly3DSpec × Poly3D.Poly3DCert) → Bool
  | [], [] => true
  | lf :: lfs, (id1, c1, s1, _) :: (id2, c2, s2, _) :: (id3, c3, s3, _) :: es =>
    band (Nat.beq lf.lid id1)
    (band (Nat.beq lf.lid id2)
    (band (Nat.beq lf.lid id3)
    (band (intBeq c1 (-1))
    (band (intBeq c2 0)
    (band (intBeq c3 1)
    (band (checkCertLeaf fTable allowW1Range allowW1Ge25 lf s1 s2 s3)
          (checkShardAgainstPoly3D fTable allowW1Range allowW1Ge25 lfs es)))))))
  | _, _ => false

/-! ## 7. Exterior Partition Leaf Payload & Grid Checker -/

/-- Leaf payload for exterior `PartTree3D` / `RootGrid3D` covers. -/
inductive ExtLeaf where
  /-- Excluded by `W₁ > 2/5` (`B_lo² + V_lo > 2/5`) in Claim 4 Mid. -/
  | exclW1Gt25
  /-- Excluded by any of the 5 standard non-Fourier exclusions (`exclAnyOK`). -/
  | exclNonFourier
  /-- Excluded by `fourier_w1d` at index `exclIdx` in `exclTable`. -/
  | exclFourier (exclIdx : Nat)
  /-- Certified leaf located at `(shardIdx, localIdx)` in `leafShards`. -/
  | cert (shardIdx localIdx : Nat)
  deriving Repr

/-- Pure-`Init` leaf checker for `Part3DEval.checkRootGrid3D` on exterior covers. -/
def checkExtLeaf (allowW1Range allowW1Ge25 : Bool)
    (exclTable : List FourierExclEntry) (leafShards : List (List CertLeafData))
    (box : Box3D) (lf : ExtLeaf) : Bool :=
  match lf with
  | .exclW1Gt25 =>
    Base97Eval.exclW1Gt25OK (boxToParams box allowW1Range allowW1Ge25)
  | .exclNonFourier =>
    Base97Eval.exclAnyOK (boxToParams box allowW1Range allowW1Ge25)
  | .exclFourier idx =>
    match listGet? exclTable idx with
    | none => false
    | some e =>
      let bp := boxToParams box allowW1Range allowW1Ge25
      band bp.valid
      (band (Base97Eval.qEq e.bLo bp.bLo)
      (band (Base97Eval.qEq e.bHi bp.bHi)
      (band (Base97Eval.qEq e.vLo bp.vLo)
            (Base97Eval.qEq e.vHi bp.vHi))))
  | .cert shardIdx localIdx =>
    match listGet? leafShards shardIdx with
    | none => false
    | some sh =>
      match listGet? sh localIdx with
      | none => false
      | some cLeaf => boxEq box cLeaf.box

end YuQ9.Cert.LeafPolyBridge


