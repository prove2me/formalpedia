-- Prove2me | Definitions.hex_22.hex_43.Def_GRHLeanT001
-- name    : GRHLeanT001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-27T10:52:54.596472+00:00
-- url     : https://prove2.me/theorems/2243bcb2-3aaa-468e-bfaf-c0c9aa52ab9d
-- title:
--   Definitions bundle GRHLeanT001 — parameters, the prime error R_M(x) and entireL (GRHLean, level 1)
-- statement:
--   A definitions bundle of the first top-down cut of the compact Lean proof of GRH for Dirichlet $L$-functions ([lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src) at commit 72fead1, folder `grh-compact/src`; Anthropic, Apache-2.0; the proof is Levent Alpöge's, with Claude), in its port to Lean 4.33.1 and Mathlib 0df444a3 with every declaration under the namespace `GRHLean`. It imports `Def_GRHLeanT000`.
--
--   It holds the definitions that the statements `GRHLean.eventually_primeError_le_rpow` and `GRHLean.entireL_ne_zero_of_primeError_le` and the reduction of `GRH.dirichlet_zero_free_bound` to them use, with the instances and theorems those definitions need:
--   - `Parameters`: natural numbers $N_0$ and $d$ with $18480 \mid N_0$, $d$ prime, $N_0 \mid 2(d+1)$ and $N_0 \nmid d+1$; the instances `Parameters.instNeZeroNatN₀` ($N_0 \neq 0$) and `Parameters.instHeegD` ($d$ is a prime $\equiv 7 \pmod 8$, the class `PrimeSevenModEight`); `towerDeg s` $= 3^{\lfloor \log_3 s\rfloor + 5} 2^s$ and `Parameters.N₁` $= N_0 \cdot$ `towerDeg s`, which the reduction uses.
--   - `chiK d`: Mathlib's quadratic character of $\mathbb Z/d\mathbb Z$ as an integer-valued Dirichlet character mod $d$, which is the Legendre symbol for an odd prime $d$ and the trivial character for $d = 2$; `quadTwist χ d`: the character mod $Nd$ that is the product of $\chi$ mod $N$ and $(\cdot/d)$.
--   - `entireL χ`: Mathlib's `DirichletCharacter.LFunction χ` for non-principal $\chi$, and `DirichletCharacter.LFunctionTrivChar₁` (the entire continuation of $(s-1)L(s,\chi)$) for the principal one.
--   - `lambdaClass d M ν` $= \Lambda(\nu)(1 - (\nu/d))$ on $\nu \equiv 1 \pmod M$ and $0$ elsewhere (Mathlib's `ArithmeticFunction.vonMangoldt.residueClass`); `lambdaSum d M r y` $= y^{-r}\sum_{1 \le k \le \lfloor y\rfloor} \lambda(k) k^{r-1}$; `logDerivMean d M s` $= \varphi(M)^{-1}\big(\sum_\xi (\mathrm{logDeriv}\,\tilde L(\cdot, \xi\cdot(\cdot/d))(s) - \mathrm{logDeriv}\,\tilde L(\cdot,\xi)(s)) - 1\big)$; and the prime error `primeError d M x` $=$ `lambdaSum d M 0 x` $-$ `lambdaSum d M 1 x` $- \log x/\varphi(M) - \operatorname{Re}$ `logDerivMean d M 1`.
--   - `DirichletLNonvanishingRightOfHalf`: for every $N \ge 1$, character $\chi$ mod $N$ and $s$ with $\operatorname{Re} s > 1/2$ and ($\chi \ne 1$ or $s \ne 1$), $L(s,\chi) \neq 0$ (from `Statements.lean`; the reduction's `New.grh` states it).
--   - The instances these need from the source's modules, among them `instFactPrimeValNat_solutions` (an element of `Nat.Primes` is prime), and `PlaceEmbedding`, `Subgroup.IsOpen` and a few topological instances that the source's modules declare.
--
--   The declarations are the source's, carved mechanically: the carve reorders them and restates the namespaces and `open`s each needs. The source's project options `maxHeartbeats 4000000` and `maxSynthPendingDepth 3` are stated as `set_option` lines.
--
--   **Contents.** 28 declarations: 11 definitions or abbreviations, 3 structures or classes, 11 instances and 3 theorems.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions, https://github.com/lsernau/grh-lean (commit 72fead1, folder grh-compact/src; Apache-2.0); ported to Lean 4.33.1 and Mathlib 0df444a3 and every declaration moved under the namespace GRHLean. The proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf); Statements.lean, Lib/General/NumberTheory/QuadField.lean, New/Endgame/PrimeError.lean, New/Data/Different.lean, the definitions the level-1 statements use (Parameters, primeError, entireL and their closure)

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Star
import Mathlib.Data.Rat.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Qify
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_a7.hex_a9.Def_GRHLeanT000

section
-- module Solutions.GRHLean.Lib.Adelic.Adeles.CoprimeValuation
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Places, completions, adeles, integral adeles, maps under field embeddings, CM
conjugation. -/

noncomputable section

open _root_.Ideal _root_.IsDedekindDomain _root_.Set _root_.Classical _root_.Filter _root_.IsLocalRing _root_.NumberField _root_.RestrictedProduct
  _root_.Valued _root_.GRHLean.WithZero _root_.WithZero _root_.WithZeroTopology _root_.Ideal.IsDedekindDomain _root_.IsDedekindDomain.HeightOneSpectrum
  _root_.UniformSpace.Completion _root_.IsDedekindDomain.HeightOneSpectrum.adicCompletion

/-- A choice, for each infinite place w of E, of a complex embedding Φ w of E that induces w. -/
class PlaceEmbedding (E : Type*) [Field E] where
  Φ : _ → E →+* ℂ
  mk_Φ w : InfinitePlace.mk (Φ w) = w

export _root_.GRHLean.PlaceEmbedding (Φ mk_Φ)

attribute [simp] mk_Φ

instance (priority := low) instPlaceEmbedding (E : Type*) [Field E] : PlaceEmbedding E :=
  ⟨_, InfinitePlace.mk_embedding⟩

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.NumberTheory.Embeddings
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Complex embeddings of a totally complex field come in conjugate pairs. -/

open _root_.NumberField _root_.Polynomial _root_.NumberField.ComplexEmbedding _root_.NumberField.InfinitePlace _root_.GRHLean.Finset _root_.Finset _root_.NumberField.IsTotallyComplex


variable {E} [Field E] [IsTotallyComplex E]

@[simp, grind] lemma conjugate_ne_self σ : @conjugate E _ σ ≠ σ := complexEmbedding_not_isReal _

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.NumberTheory.QuadField
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Imaginary quadratic field Q(√-d): degree, CM structure, integers, different, quadratic
character. -/

noncomputable section

open _root_.NumberField _root_.Complex _root_.Polynomial _root_.NumberField.InfinitePlace _root_.Module _root_.IntermediateField _root_.AddChar


instance instFactPrimeValNat_solutions (d : Nat.Primes) : Fact d.1.Prime := ⟨d.2⟩

variable {N} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-- The Legendre symbol (·/d) as an integer-valued Dirichlet character modulo the prime d; for d
≡ 3 mod 4 it is the character χ_K of K = ℚ(√−d). -/
def chiK : DirichletCharacter ℤ d := open Calc in quadraticChar _

/-- For a Dirichlet character χ mod N and a prime d, the character mod Nd that is the product of
χ and the Legendre symbol (·/d). -/
def quadTwist :=
  χ.changeLevel ⟨d, rfl⟩ * .changeLevel (by simp) ((chiK d).ringHomComp (algebraMap ..))

/-- The entire function equal to L(s, χ) if χ is not principal, and to the continuation of (s −
1)L(s, χ) if χ is principal. -/
def entireL := ite (χ = 1) (DirichletCharacter.LFunctionTrivChar₁ N) χ.LFunction

variable (d n : ℕ) [NeZero n] {M : Type} [Field M] [CharZero M] {x y : M}

/-- The natural number d is a prime congruent to 7 modulo 8. -/
class PrimeSevenModEight extends Fact d.Prime where mod_eight : d % 8 = 7

attribute [local simp] neg_eq_self NeZero.ne NeZero.pos mul_pow RingOfIntegers.ext_iff
attribute [local simp ←] ofReal_pow

namespace QuadField

instance instFactEqNatHModOfNatOfPrimeSevenModEight [PrimeSevenModEight d] : Fact (d % 4 = 3) := ⟨by grind [PrimeSevenModEight]⟩

variable [h : Fact (d % 4 = 3)]

instance instNeZeroNat : NeZero d := ⟨by grind [Fact]⟩

open _root_.Subalgebra _root_.Int _root_.Algebra _root_.Ideal _root_.NumberField.Ideal _root_.ZMod

@[simp] lemma four_dvd_d_add_one : 4 ∣ d + 1 := by grind [Fact]

end QuadField
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Analytic.Landau.PolarLandau
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Landau's lemma on Dirichlet integrals of one sign. The form here allows real
simple poles of non-negative residue. It concludes that no pole lies right of the exponent of the
one-sided bound. Source: Montgomery and Vaughan, Multiplicative Number Theory I, 2007, Lemma 15.1
(Widder, The Laplace Transform, 1941, II Thm 5b).

This file: Landau's lemma for one-sided bounds; Laplace transforms of
powers; logarithmic derivatives of
L-functions. -/

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.Set _root_.Filter _root_.MeasureTheory _root_.Metric _root_.ProbabilityTheory
  _root_.Nat _root_.Set.Nat _root_.Filter.Nat _root_.Topology _root_.ComplexOrder _root_.AnalyticOnNhd _root_.Real Calc


variable {N} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

@[fun_prop] lemma analyticAt_entireL s : AnalyticAt ℂ (entireL χ) s := Differentiable.analyticAt (by
  grind [entireL, differentiable_LFunctionTrivChar₁, differentiable_LFunction]) s

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.GaloisCohomology.ContinuousCocycles
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instFactPrimeValNat_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

This file: Continuous cocycles, coboundaries, H² and functoriality for discrete modules. -/

noncomputable section


open _root_.Submodule _root_.DistribMulAction
variable {R G M H N} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R G M) [Group H] [TopologicalSpace
  H] [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N] {ρ' : Representation R
  H N} (φ : H →ₜ* G) (u : M →ₗ[R] N) (h : ∀ g m, u (ρ (φ g) m) = ρ' g (u m) := by bound)

instance (priority := 100) instContinuousConstSMul_solutions : ContinuousConstSMul R M := ⟨by fun_prop⟩

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Places.GaloisDefs
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactPrimeValNat_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Profinite Galois groups, local fields, places, decomposition, inertia, Frobenius,
cyclotomic character. -/

noncomputable section

open _root_.NumberField _root_.Pointwise _root_.MulAction _root_.Units _root_.NumberField.Units _root_.MulSemiringAction _root_.ValuationSubring _root_.SetLike


variable (O Γ : Type*) (K Ω : outParam Type*) [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] (l : ℕ) [Fact l.Prime] [CommRing O] [Algebra ℤ_[l] O]

/-- A place `A` of `Ω` is read as its valuation: `A x`. -/
instance instCoeFunValuationSubringForallValueGroup_solutions : CoeFun (ValuationSubring Ω) (Ω → ·.ValueGroup) := ⟨(·.valuation)⟩

attribute [local simp↓] mul_smul smul_sub

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Analysis.OstrowskiTaussky
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactPrimeValNat_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of real and complex analysis (textbook or folklore).

This file: Elementary lower bound n ≤ φ(n)(2 log n + 1) for Euler's totient. Schur polynomials in
polynomial coefficients; bialternant formula with the Vandermonde determinant. Tube lemma for a
jointly continuous map over a compact set. Strong integral of a family of bounded operators; small
calculus helpers. Ostrowski-Taussky determinant inequality; operator norm versus matrix entries. -/

open _root_.GRHLean.Finset _root_.Finset _root_.Real _root_.Nat _root_.Finset.Nat _root_.Prime _root_.Nat.Prime _root_.GRHLean.Matrix _root_.Matrix _root_.Polynomial _root_.Real.Polynomial _root_.Fin _root_.Matrix.Fin _root_.Lagrange _root_.MeasureTheory _root_.Function

variable {a} (l : Fin a → ℕ) {R S : Type} [CommRing R] [CommRing S] (r : Fin a → R)
  (s : Multiset R)

open _root_.Subgroup in
/-- The subgroup U of G is an open subset of G. -/
@[to_additive AddSubgroup.IsOpen] protected abbrev Subgroup.IsOpen {G} [Group G] [TopologicalSpace G]
  (U : Subgroup G) := @IsOpen G _ U

open _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.Fintype

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Places.ProfiniteGalois
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instFactPrimeValNat_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Infinite Galois theory for an abstract profinite group: fixed fields, restriction,
continuity. -/

open _root_.Function _root_.MulSemiringAction _root_.InfiniteGalois _root_.GRHLean.Subgroup _root_.Subgroup _root_.Units _root_.IntermediateField _root_.IsScalarTower _root_.Module
  _root_.Fact _root_.Subtype _root_.DFunLike _root_.MulAction _root_.Topology _root_.algebraMap


variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]

section

variable (H U : Subgroup Γ) [h : @IsClosed Γ _ H] [Fact (@IsOpen Γ _ U)]

instance instFactIsOpenCoeSubgroup_solutions (U : OpenSubgroup Γ) : Fact (@IsOpen Γ _ U.1) := ⟨U.2⟩

instance instIsClosedCoeSubgroupOfContinuousMul_solutions [ContinuousMul Γ] : @IsClosed Γ _ U := U.isClosed_of_isOpen out

instance instCompactSpaceSubtypeMemSubgroup_solutions [CompactSpace Γ] : CompactSpace H := h.isCompact.compactSpace

end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Endgame.PrimeError
attribute [-instance] _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! The remainder `primeError` written as an exact finite prime sum. For an integer a and 0 < z ≤ a,
the normalised error at z in the class 1 mod M equals the sum over ν ≤ a, ν ≡ 1, of
Λ(ν)(1−χ_K(ν))(a/ν − a/z)₊, divided by a, less log z/φ(M) and a constant. This standard rewriting of
a weighted prime sum in a residue class as an exact finite identity turns the divisibility sums
∑ λ(ν)(a/ν − a/z)₊ over ν ≤ a into `primeError` at a single z ≤ a. Related work: Davenport,
Multiplicative Number Theory.

Part of: One-sided bound for non-split primes gives a zero-free half-plane (see
New.Endgame.OneSidedCriterion).

This file: Weighted non-split prime sums; their Mellin transform has poles at zeros of
L-functions. -/

noncomputable section

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.GRHLean.Finset _root_.Finset _root_.Filter _root_.MeasureTheory _root_.Nat _root_.Finset.Nat _root_.Filter.Nat _root_.Real _root_.ArithmeticFunction.vonMangoldt


variable (d : ℕ) [Fact d.Prime] (M : ℕ)

/-- The weight λ(ν) = Λ(ν)(1 − (ν/d)) for ν ≡ 1 mod M, and 0 otherwise; Λ is von Mangoldt's
function and (ν/d) the Legendre symbol. -/
def lambdaClass ν := @residueClass M 1 ν * (1 - chiK d ν)

/-- The sum y^{−r} ∑_{1≤ν≤y} λ(ν) ν^{r−1}, with λ = `lambdaClass`: for r = 0 it is ∑ λ(ν)/ν, for r
= 1 it is y⁻¹ ∑ λ(ν). -/
def lambdaSum r y := (∑ k ∈ Icc 1 ⌊y⌋₊, lambdaClass d M k / k * k ^ r) / y ^ r

/-- The function φ(M)⁻¹(∑_ξ (L̃′/L̃(s, ξ·(·/d)) − L̃′/L̃(s, ξ)) − 1), summed over the characters
ξ mod M, where L̃ is `entireL`. -/
def logDerivMean [NeZero M] s :=
  (∑ ξ, (logDeriv (entireL (quadTwist ξ d)) s - logDeriv (@entireL M _ ξ) s) - 1) / φ M

/-- The remainder R_M(x) = ∑_{ν≤x} λ(ν)(1/ν − 1/x) − log x/φ(M) − Re `logDerivMean`(1), where λ(ν)
= Λ(ν)(1 − (ν/d)) for ν ≡ 1 mod M, else 0. -/
def primeError [NeZero M]
    x := lambdaSum d M 0 x - lambdaSum d M 1 x - x.log / φ M - (logDerivMean d M 1).re

end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Data.Different
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Parameters N₀, d; fields K, E; infinite places as a group; CM type. Dictionary between
places, Galois elements and residue classes; counts of all infinite places of E and of those
congruent to 1 modulo N₀. Permutation of infinite
places of E by an automorphism of ℂ over K. Roots of unity of K(ζ) are powers of ζ; the norm to K.
Different of K(ζ) over K and ℚ, monogenicity, imaginary generator, its size. -/

noncomputable section

section

open _root_.NumberField _root_.Polynomial _root_.IsCyclotomicExtension _root_.jacobiSym _root_.NumberField.InfinitePlace _root_.GRHLean.IsAlgClosed _root_.IsAlgClosed _root_.Polynomial.cyclotomic
  _root_.NeZero _root_.IsMulCommutative

/-- The fixed parameters: a positive multiple N₀ of 18480 and a prime d ≡ N₀/2 − 1 mod N₀
(stated as: N₀ divides 2(d + 1), not d + 1). -/
@[local grind] structure Parameters where
  (N₀ d : ℕ)
  dvd_N₀ : 18480 ∣ N₀
  d_prime : d.Prime
  /-- `d ≡ N₀/2 - 1 mod N₀`. -/
  d_congr : N₀ ∣ 2 * (d + 1) ∧ ¬N₀ ∣ d + 1

namespace Parameters

variable (P : Parameters) (s) {p : ℕ}

instance instNeZeroNatN₀ : NeZero P.N₀ := ⟨by grind [zero_dvd_iff]⟩

@[local grind! .] instance instHeegD : PrimeSevenModEight P.d :=
  @.mk _ ⟨P.4⟩ (by grind [→ dvd_trans])

/-- The natural number 3^c 2^s with c = ⌊log₃ s⌋ + 5, so that 81s < 3^c ≤ 243s for s ≥ 1; c = 5
for s = 0. -/
def _root_.GRHLean.towerDeg := 3 ^ (.log 3 s + 5) * 2 ^ s deriving NeZero

/-- The natural number N₁ = 3^c 2^s N₀, where 3^c 2^s = `towerDeg` s. -/
abbrev N₁ := P.N₀ * towerDeg s

end Parameters

open _root_.GRHLean.Finset _root_.Finset _root_.Fintype _root_.IsCoprime _root_.ZMod

end

end

end GRHLean
end

section
-- module Solutions.GRHLean.Statements
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceForallComplexOfFintype_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeSortSubmoduleType_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instDivisionMonoidSubtypeMemSubgroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsCharPMatrixRingChar_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instMonoidSubtypeMemSubgroup_solutions _root_.GRHLean.instMulOneClassSubtypeMemSubgroup_solutions _root_.GRHLean.instSecondCountableTopologyComplex_solutions _root_.GRHLean.instSecondCountableTopologyForallComplexOfFintype_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

end GRHLean
end


