-- Prove2me | Definitions.hex_92.hex_98.Def_DefocusingNLSTorus
-- name    : DefocusingNLSTorus
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T22:24:29.940088+00:00
-- url     : https://prove2.me/theorems/92986053-f34a-5732-851c-aa3ffbb95143
-- title:
--   The twelve-torus, Gaussian data, the Schrödinger flow and its blowup predicates (OpenAI's DefocusingNLS challenge)
-- statement:
--   All the definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/DefocusingNLS.lean` (openai/math, result family 371), copied unchanged except that `import Mathlib` is narrowed to the Mathlib modules they use (each declaration elaborates to the same term) and that the challenge's `run_cmd` lines, which the platform rejects, are left out. The declarations up to `sobolevProductCoefficient` are also published, verbatim, in the bundle `DefocusingNLS` of another user, which imports all of Mathlib. The two bundles declare the same names, so they cannot be imported together.
--
--   The paper writes, on p. 1: “Consider the defocusing nonlinear Schrödinger equation $$i\partial_t u + \Delta u = |u|^{p-1}u \qquad \text{on } \mathbb T^d = (\mathbb R/2\pi\mathbb Z)^d,$$ where $p \ge 3$ is odd.” It also writes: “For odd $p$, the Sobolev algebra property and a Duhamel fixed point give local well-posedness in $H^k(\mathbb T^d)$ for $k > d/2$.” Theorem 1.1 (p. 1) asserts: “For every $u_0 \in \mathcal U$, the unique local solution of (1.1) extends to $$u \in C([0,T); H^k) \cap C^1([0,T); H^{k-2})$$ for some finite $T > 0$, but has no continuous $H^k$ extension through $T$. More precisely, there are $x_* \in \mathbb T^{12}$ and $c_0 > 0$ such that $$\lim_{t \uparrow T} (T-t)^{1/(p-1)} |u(t, x_*)| = c_0.$$” On p. 2: “Here the spatial scale is $(T-t)^{1/2}$, the amplitude is $(T-t)^{-1/(p-1)}$, and there is a logarithmic phase rotation. This is the meaning of self-similar, or type-I, blowup in this paper.” And: “Let $g_n$, $n \in \mathbb Z^d$, be independent standard complex Gaussian variables, and let $\langle n\rangle = (1+|n|^2)^{1/2}$.” Corollary 1.2 (p. 2) then asserts: “For the fixed power $p$ and index $k$ in Theorem 1.1, and for every $\alpha > k+6$, the initial datum $$u_0^\omega(x) = \sum_{n \in \mathbb Z^{12}} g_n(\omega) \langle n\rangle^{-\alpha} e^{in\cdot x}$$ belongs to $H^k$ almost surely and has positive probability of finite-time blowup.” `weightedGaussianVector` and `weightedGaussianLaw` below are this datum and its law.
--
--   **Lattice and torus.** `frequencyLattice` is the integer span of the standard basis of $\mathbb R^{12}$, that is $\mathbb Z^{12}$ with the Euclidean norm $|n|$; it is registered as discrete and as a lattice in $\mathbb R^{12}$. `SchrodingerTorus` is $(\mathbb R/2\pi\mathbb Z)^{12}$. `frequencyCoordinates` gives the integer coordinates of $n$, and `torusCharacter` $n$ is the continuous function $x \mapsto \prod_j e^{i n_j x_j} = e^{in\cdot x}$.
--
--   **Coefficients.** `FourierL2` is $\ell^2(\mathbb Z^{12})$ with complex entries and its Borel σ-algebra. An element $f$ stands, for a Sobolev index $k$, for the Fourier coefficients $a_n = (1+|n|^2)^{-k/2} f_n$ (`sobolevFourierCoefficient`). `sobolevTorusFunction` $k$ $f$ is the function $\sum_n a_n e^{in\cdot x}$, summed unconditionally in the uniform norm on the torus, and $0$ if that sum does not converge (`sobolevTorusTerm` is its $n$-th term).
--
--   **Gaussian data.** `complexGaussian` $v$ is the law of $X + iY$ with $X$ and $Y$ independent centred real Gaussians of variance $v$. `fourierGaussianLaw` is the product over $\mathbb Z^{12}$ of copies of `complexGaussian` $(1/2)$, the law of a family $(g_n)$ of independent complex Gaussians with $\mathbb E|g_n|^2 = 1$. `sobolevVariance` $k$ $\alpha$ $n$ is $(1+|n|^2)^{k-\alpha}$, and `weightedGaussianCoefficient` multiplies $g_n$ by its square root. `weightedGaussianVector` $k$ $\alpha$ $g$ is the sum in $\ell^2$ of these coefficients placed at their frequencies, and $0$ if the sum does not converge; `weightedGaussianLaw` $k$ $\alpha$ is the image of `fourierGaussianLaw` under it.
--
--   **Product and powers.** `sobolevProductWeight` $k$ $n$ is $(1+|n|^2)^{k/2}$, and `sobolevProductCoefficient` $k$ $f$ $g$ $n$ is $\sum_m a_m b_{n-m}$ (unconditional, $0$ if not summable), for the coefficients $a$, $b$ of $f$, $g$. For $k > 6$, `sobolevProduct` $k$ of $f$ and $g$ is the sequence $(1+|n|^2)^{k/2} \sum_m a_m b_{n-m}$ if that sequence is square summable, and $0$ otherwise. `fourierConjugate` $f$ is $n \mapsto \overline{f_{-n}}$. `sobolevOddPower` $k$ $m$ starts with $f$ and multiplies $m$ times by the conjugate of $f$ and then by $f$; it stands for $|u|^{2m}u$.
--
--   **Linear parts.** `schrodingerFlow` $t$ is the isometry $f_n \mapsto e^{-it|n|^2} f_n$. `fourierContraction` is multiplication by a sequence of modulus at most $1$. `lowerSobolevInclusion` multiplies by $(1+|n|^2)^{-1}$, which presents the inclusion $H^k \to H^{k-2}$ in the same coefficient space, and `lowerSobolevGenerator` multiplies by $-i|n|^2/(1+|n|^2)$, which presents $i\Delta : H^k \to H^{k-2}$.
--
--   **Solutions.** `schrodingerInteractionField` at time $t$ is $-i\,S(-t)\,N(S(t)f)$, where $S$ is `schrodingerFlow` and $N$ the odd power. A `SobolevInteractionPatch` of the datum $f_0$ is an interval $(\ell, r)$ around $0$ with a curve $w$, $w(0) = f_0$, differentiable on it with $w'(t)$ equal to that field at $w(t)$. `maximalSobolevInteractionDomain` is the union of the intervals of all patches; `maximalSobolevInteractionFlow` takes at each time of the domain the value of a patch chosen there, and $0$ outside; `maximalSobolevSchrodingerFlow` is $u(t) = S(t)\,w(t)$.
--
--   **Predicates.** `IsClassicalDefocusingFlow` requires $u(0) = f$, continuity of $u$ on the domain $D$, $C^1$ regularity on $D$ of $u$ followed by `lowerSobolevInclusion` $J$, and, for every $t \in D$, $$\frac{d}{dt} J u(t) = G\,u(t) - i\,J\,N(u(t)),$$ with $G$ the `lowerSobolevGenerator`. `HasFiniteTimeSelfSimilarBlowup` with exponent $a$ requires $T > 0$, a point $x$ of the torus and $c > 0$ with $[0,T) \subseteq D$, $D$ bounded above with supremum $T$, $(T-t)^a$ times the modulus at $x$ of the torus function of $u(t)$ tending to $c$ as $t \uparrow T$, and $u$ not continuous at $T$ from the left.
--
--   *Formalization note.* “Standard complex Gaussian” is read as $\mathbb E|g_n|^2 = 1$. These definitions state no theorem about them: neither that $H^k$ with $k > 6$ is closed under the product (so that the value $0$ of `sobolevProduct` is not used) or embeds in the continuous functions, nor that a local solution exists or is unique. A patch is chosen at each time by an arbitrary choice. The name `HasFiniteTimeSelfSimilarBlowup` covers only what the predicate requires: the rate at one point, the maximal time, and the failure of left continuity at $T$. Since the flow is $0$ at $T$ by definition, that last clause excludes only $u(t) \to 0$ as $t \uparrow T$: a nonzero limit would satisfy it, so by itself it is weaker than the paper's “no continuous $H^k$ extension through $T$”. The exponent $a$ of the predicate is any real number. It asks for no spatial scale $(T-t)^{1/2}$ and no logarithmic phase, the other features of the paper's meaning of self-similar blowup.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release preprint, September 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf, p. 1, (1.1), Theorem 1.1 and Corollary 1.2 (the torus, the Gaussian data, the Sobolev solution, the blowup); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DefocusingNLS.lean (result family 371), Apache License 2.0

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.Common
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Hom.ContinuousEval
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Defs

namespace OAI

/-! # Stable self-similar blowup on the twelve-dimensional torus

Theorem 1.1 and Corollary 1.2 of OpenAI, *Stable self-similar blowup for a
supercritical defocusing Schrödinger equation on the torus* (September 2026).
The Sobolev space is represented by its weighted square-summable Fourier
coefficients. The maximal flow is the union of classical interaction solutions.
-/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate ContDiff

attribute [local instance 2000] instPolynormableSpace
  TopologicalSpace.PseudoMetrizableSpace.regularSpace

namespace DefocusingNLS

noncomputable def frequencyLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 12)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis)

instance : DiscreteTopology frequencyLattice := by
  unfold frequencyLattice
  infer_instance

instance : IsZLattice ℝ frequencyLattice := by
  unfold frequencyLattice
  infer_instance

noncomputable def complexGaussian (v : ℝ≥0) : Measure ℂ :=
  ((gaussianReal 0 v).prod (gaussianReal 0 v)).map
    Complex.equivRealProdCLM.symm

instance complexGaussian_isProbabilityMeasure (v : ℝ≥0) :
    IsProbabilityMeasure (complexGaussian v) := by
  unfold complexGaussian
  infer_instance

noncomputable def fourierGaussianLaw : Measure (frequencyLattice → ℂ) :=
  Measure.infinitePi (fun _ : frequencyLattice => complexGaussian (1 / 2))

noncomputable def sobolevVariance (k α : ℝ) (n : frequencyLattice) : ℝ :=
  (1 + ‖n‖ ^ 2) ^ (k - α)

noncomputable def weightedGaussianCoefficient (k α : ℝ)
    (g : frequencyLattice → ℂ) (n : frequencyLattice) : ℂ :=
  Real.sqrt (sobolevVariance k α n) • g n

abbrev FourierL2 := lp (fun _ : frequencyLattice => ℂ) (2 : ℝ≥0∞)

instance : MeasurableSpace FourierL2 := borel FourierL2
instance : BorelSpace FourierL2 := ⟨rfl⟩

noncomputable def weightedGaussianVector (k α : ℝ)
    (g : frequencyLattice → ℂ) : FourierL2 :=
  ∑' n, lp.single 2 n (weightedGaussianCoefficient k α g n)

noncomputable def sobolevFourierCoefficient (k : ℝ) (f : FourierL2)
    (n : frequencyLattice) : ℂ :=
  (1 + ‖n‖ ^ 2) ^ (-k / 2) • f n

noncomputable def weightedGaussianLaw (k α : ℝ) : Measure FourierL2 :=
  fourierGaussianLaw.map (weightedGaussianVector k α)

abbrev SchrodingerTorus := Fin 12 → AddCircle (2 * Real.pi)

instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable def frequencyCoordinates (n : frequencyLattice) : Fin 12 → ℤ :=
  ((EuclideanSpace.basisFun (Fin 12) ℝ).toBasis.restrictScalars ℤ).repr n

noncomputable def torusCharacter (n : frequencyLattice) : C(SchrodingerTorus, ℂ) where
  toFun x := ∏ j : Fin 12, fourier (frequencyCoordinates n j) (x j)
  continuous_toFun := by fun_prop

noncomputable def sobolevTorusTerm (k : ℝ) (f : FourierL2) (n : frequencyLattice) :
    C(SchrodingerTorus, ℂ) :=
  sobolevFourierCoefficient k f n • torusCharacter n

noncomputable def sobolevTorusFunction (k : ℝ) (f : FourierL2) : C(SchrodingerTorus, ℂ) :=
  ∑' n, sobolevTorusTerm k f n

noncomputable def sobolevProductWeight (k : ℝ) (n : frequencyLattice) : ℝ :=
  (1 + ‖n‖ ^ 2) ^ (k / 2)

noncomputable def sobolevProductCoefficient (k : ℝ) (f g : FourierL2)
    (n : frequencyLattice) : ℂ :=
  ∑' m, sobolevFourierCoefficient k f m * sobolevFourierCoefficient k g (n - m)

noncomputable def sobolevProduct (k : ℝ) (_hk : 6 < k) (f g : FourierL2) : FourierL2 := by
  classical
  exact if h : Memℓp (fun n => (sobolevProductWeight k n : ℂ) *
      sobolevProductCoefficient k f g n) ((2 : ℕ) : ℝ≥0∞) then
    ⟨fun n => (sobolevProductWeight k n : ℂ) * sobolevProductCoefficient k f g n, h⟩
  else 0

noncomputable def fourierConjugate (f : FourierL2) : FourierL2 :=
  ⟨fun n => conj (f (-n)), by
    apply memℓp_gen
    simpa only [Complex.norm_conj, Function.comp_def, Equiv.neg_apply] using
      (Equiv.neg frequencyLattice).summable_iff.mpr
        ((lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))⟩

noncomputable def sobolevOddPower (k : ℝ) (hk : ((6 : ℕ) : ℝ) < k) :
    ℕ → FourierL2 → FourierL2
  | 0, f => f
  | m + 1, f => sobolevProduct k hk
      (sobolevProduct k hk (sobolevOddPower k hk m f) (fourierConjugate f)) f

noncomputable def schrodingerMultiplier (t : ℝ) (n : frequencyLattice) : ℂ :=
  Complex.exp (-Complex.I * ((t * ‖n‖ ^ 2 : ℝ) : ℂ))

noncomputable def schrodingerFlow (t : ℝ) : FourierL2 →ₗᵢ[ℂ] FourierL2 where
  toFun f := ⟨fun n => schrodingerMultiplier t n * f n, by
    apply (lp.memℓp f).mono'
    intro n
    simp only [norm_mul, schrodingerMultiplier, Complex.norm_exp, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero,
      sub_zero, Real.exp_zero, one_mul]
    exact le_rfl⟩
  map_add' f g := by
    ext n
    change schrodingerMultiplier t n * (f n + g n) =
      schrodingerMultiplier t n * f n + schrodingerMultiplier t n * g n
    exact mul_add _ _ _
  map_smul' c f := by ext n; simp [mul_left_comm]
  norm_map' f := by
    have hm (n : frequencyLattice) : ‖schrodingerMultiplier t n‖ = 1 := by
      simp only [schrodingerMultiplier, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        neg_zero, zero_mul, mul_zero, sub_zero, Real.exp_zero]
    apply le_antisymm
    · apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖schrodingerMultiplier t n * f n‖ ≤ ‖f n‖
      rw [norm_mul, hm, one_mul]
    · apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖f n‖ ≤ ‖schrodingerMultiplier t n * f n‖
      rw [norm_mul, hm, one_mul]

noncomputable def fourierContraction (m : frequencyLattice → ℂ)
    (hm : ∀ n, ‖m n‖ ≤ 1) : FourierL2 →L[ℂ] FourierL2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun n => m n * f n, (lp.memℓp f).mono' (by
        intro n
        rw [norm_mul]
        simpa using mul_le_mul_of_nonneg_right (hm n) (norm_nonneg (f n)))⟩
      map_add' := by
        intro f g
        ext n
        change m n * (f n + g n) = m n * f n + m n * g n
        exact mul_add _ _ _
      map_smul' := by
        intro c f
        ext n
        change m n * (c * f n) = c * (m n * f n)
        ring }
    1 (by
      intro f
      simp only [one_mul]
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖m n * f n‖ ≤ ‖f n‖
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right (hm n) (norm_nonneg (f n)))

noncomputable def lowerSobolevInclusion : FourierL2 →L[ℂ] FourierL2 :=
  fourierContraction (fun n => (((1 + ‖n‖ ^ 2)⁻¹ : ℝ) : ℂ)) (by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))

noncomputable def lowerSobolevGenerator : FourierL2 →L[ℂ] FourierL2 :=
  fourierContraction (fun n => -Complex.I * (((‖n‖ ^ 2 / (1 + ‖n‖ ^ 2)) : ℝ) : ℂ)) (by
    intro n
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith [sq_nonneg ‖n‖]))

noncomputable def schrodingerInteractionField (k : ℝ) (hk : 6 < k) (m : ℕ)
    (t : ℝ) (f : FourierL2) : FourierL2 :=
  (-Complex.I) • schrodingerFlow (-t) (sobolevOddPower k hk m (schrodingerFlow t f))

structure SobolevInteractionPatch (k : ℝ) (hk : 6 < k) (m : ℕ) (f₀ : FourierL2) where
  left : ℝ
  right : ℝ
  left_neg : left < 0
  right_pos : 0 < right
  curve : ℝ → FourierL2
  initial : curve 0 = f₀
  solves : ∀ t ∈ Ioo left right,
    HasDerivAt curve (schrodingerInteractionField k hk m t (curve t)) t

def maximalSobolevInteractionDomain (k : ℝ) (hk : 6 < k) (m : ℕ) (f₀ : FourierL2) : Set ℝ :=
  ⋃ P : SobolevInteractionPatch k hk m f₀, Ioo P.left P.right

noncomputable def maximalSobolevInteractionFlow (k : ℝ) (hk : 6 < k) (m : ℕ)
    (f₀ : FourierL2) (t : ℝ) : FourierL2 := by
  classical
  exact if ht : t ∈ maximalSobolevInteractionDomain k hk m f₀ then
    (Classical.choose (mem_iUnion.mp ht)).curve t
  else 0

noncomputable def maximalSobolevSchrodingerFlow (k : ℝ) (hk : 6 < k) (m : ℕ)
    (f₀ : FourierL2) (t : ℝ) : FourierL2 :=
  schrodingerFlow t (maximalSobolevInteractionFlow k hk m f₀ t)

def IsClassicalDefocusingFlow (k : ℝ) (hk : 6 < k) (m : ℕ) (f : FourierL2) : Prop :=
  let u := maximalSobolevSchrodingerFlow k hk m f
  let D := maximalSobolevInteractionDomain k hk m f
  u 0 = f ∧ ContinuousOn u D ∧
    ContDiffOn ℝ 1 (fun t => lowerSobolevInclusion (u t)) D ∧
    ∀ t ∈ D, HasDerivAt (fun s => lowerSobolevInclusion (u s))
      (lowerSobolevGenerator (u t) - Complex.I • lowerSobolevInclusion
        (sobolevOddPower k hk m (u t))) t

def HasFiniteTimeSelfSimilarBlowup (k : ℝ) (hk : 6 < k) (m : ℕ)
    (a : ℝ) (f : FourierL2) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ x : SchrodingerTorus, ∃ c : ℝ, 0 < c ∧
    Ico 0 T ⊆ maximalSobolevInteractionDomain k hk m f ∧
    BddAbove (maximalSobolevInteractionDomain k hk m f) ∧
    sSup (maximalSobolevInteractionDomain k hk m f) = T ∧
    Tendsto (fun t => (T - t) ^ a *
      ‖sobolevTorusFunction k (maximalSobolevSchrodingerFlow k hk m f t) x‖)
      (𝓝[<] T) (𝓝 c) ∧
    ¬ ContinuousWithinAt (maximalSobolevSchrodingerFlow k hk m f) (Iio T) T

end DefocusingNLS

end

end OAI


