-- Prove2me | Definitions.hex_3c.hex_9b.Def_EuclideanLocalSmoothing
-- name    : EuclideanLocalSmoothing
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T08:34:56.57418+00:00
-- url     : https://prove2.me/theorems/3c9b1b69-5418-5447-9142-352902b04e29
-- title:
--   Half-wave propagator, spherical extension, Kakeya tubes and Bochner–Riesz means (OpenAI's local smoothing challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/LocalSmoothing.lean` (openai/math, result family 079), copied unchanged except that `import Mathlib` is narrowed to the four Mathlib modules they use (each definition elaborates to the same term). Throughout, `Space n` is Euclidean $\mathbb R^n$ with its Lebesgue measure; functions are complex-valued and the definitions apply to every function (the statements restrict the data; the paper says on p. 1: “We state the wave estimates for complex Schwartz data; density gives the indicated extensions, and conjugation gives the other sign of the half wave.”), with Mathlib's conventions that a Bochner integral of a non-integrable function is $0$ and that integrals of $[0,\infty]$-valued functions are lower Lebesgue integrals.
--
--   **Wave operators.** OpenAI, p. 1: “Write $U(T) = e^{-\mathrm iT|D|}$ for the half-wave propagator, with $|D| = \sqrt{-\Delta}$. Put $I = [1, 2]$, $J = (1 - \Delta)^{1/2}$, and $s_+(p) = \max\left\{0, \frac{n-1}{2} - \frac{n}{p}\right\}$.” and p. 4: “Our Fourier convention is $\widehat f(\xi) = \int_{\mathbb R^n} e^{-\mathrm iX\cdot\xi} f(X)\,\mathrm dX$, so $U(T)$ has phase $X \cdot \xi - T|\xi|$ and inverse Fourier factor $(2\pi)^{-n}$.”
--   - `angularFourier f ξ` is $\int_{\mathbb R^n} e^{-\mathrm i\,x\cdot\xi} f(x)\,\mathrm dx$, and `angularInverse g x` is $(2\pi)^{-n} \int_{\mathbb R^n} e^{\mathrm i\,x\cdot\xi} g(\xi)\,\mathrm d\xi$.
--   - `halfWaveIntegral t f` is the inverse transform of $\xi \mapsto e^{-\mathrm it|\xi|}\,\widehat f(\xi)$.
--   - `besselPotential s f` is the inverse transform of $\xi \mapsto (1+|\xi|^2)^{s/2}\,\widehat f(\xi)$.
--   - `observationMeasure n` is the product of Lebesgue measure on $\mathbb R^n$ and Lebesgue measure on $\mathbb R$ restricted to $[1,2]$.
--
--   **Spherical extension.** OpenAI, p. 3: “We obtain the full interior range of global Fourier extension estimates $L^a \to L^b$: for $1 < a \leq \infty$, $b < \infty$, it is given by $b > \frac{2n}{n-1}$, $b > \frac{n+1}{n-1} a'$, $\frac1a + \frac1{a'} = 1$.” And p. 27: “For $g$ on $S^{n-1}$ write $Eg(X) = \int_{S^{n-1}} e^{\mathrm iX\cdot\omega} g(\omega)\,\mathrm d\sigma(\omega)$. Let $K_\delta f(\omega)$ be the supremum of the averages of $|f|$ over unit tubes of radius $\delta$ parallel to $\omega$.”
--   - `sphereMeasure n` is the surface measure of the unit sphere $S^{n-1}$ (not normalized), viewed as a measure on $\mathbb R^n$: Mathlib's `MeasureTheory.Measure.toSphere` of Lebesgue measure, pushed forward by the inclusion.
--   - `sphericalExtension g x` is $\int e^{\mathrm i\,x\cdot\omega} g(\omega)\,\mathrm d\sigma(\omega)$ for that measure $\sigma$.
--   - `conjugateExponent a`, for $a \in [0,\infty]$, is the real number $1$ if $a = \infty$ and $a/(a-1)$ otherwise, with division by zero equal to $0$; for $1 < a \le \infty$ it is the exponent $a'$ with $1/a + 1/a' = 1$.
--
--   **Tubes and Kakeya sets.** OpenAI, p. 29: “Let $T_\delta(\omega, x)$ be the open $\delta$-neighborhood of $x + [-1/2, 1/2]\omega$. Its volume is comparable to $\delta^d$ for $0 < \delta \le 1$. Thus $K_\delta f(\omega)$ is the supremum over $x$ of $|T_\delta(\omega, x)|^{-1} \int_{T_\delta(\omega,x)} |f|$.” (here $d = n - 1$)
--   - `unitSegment ω x` is $\{x + t\omega : t \in [-1/2, 1/2]\}$.
--   - `tube δ ω x` is the union of the open balls of radius $\delta$ centred at the points of that segment.
--   - `kakeyaMaximal δ f ω` is the supremum over all centres $x \in \mathbb R^n$ of $\int_{T} |f| \,/\, |T|$, where $T$ is `tube δ ω x`, with values in $[0,\infty]$.
--   - `IsKakeyaSet F` formalizes the sets of p. 27, “Every subset of $\mathbb R^n$ containing a unit line segment in each direction has Hausdorff dimension $n$”: it says that for every $\omega$ with $|\omega| = 1$ some $x$ has `unitSegment ω x` contained in $F$.
--
--   **Bochner–Riesz means and the square function.** OpenAI, p. 32: “The Bochner–Riesz mean $B^\alpha_r f$ has Fourier multiplier $(1 - |\xi|^2/r^2)^\alpha_+$”, and pp. 33–34: “Stein introduced a square function to study the convergence of Bochner–Riesz means [73, §18, (18.1)]. For the Euclidean means $B^\alpha_r$, with multiplier $(1 - |\xi|^2/r^2)^\alpha_+$, it measures the change with radius: $\mathcal G_\alpha f(x) = \left(\int_0^\infty |r\partial_r B^\alpha_r f(x)|^2 \frac{\mathrm dr}{r}\right)^{1/2}$.”
--   - `bochnerRieszSymbol δ R ξ` is $\big(\max(1 - (|\xi|/R)^2, 0)\big)^{\delta}$, and `bochnerRiesz δ R f` is the inverse transform of that symbol times $\widehat f$.
--   - `literalSteinSquareFunction α f x` is $\left(\int_{(0,\infty)} |r\,D(r)|^2 / r \,\mathrm dr\right)^{1/2}$, where $D(r)$ is the derivative at $s = r$ of $s \mapsto$ `bochnerRiesz α s f x` (Mathlib's `deriv`, which is $0$ at a point of non-differentiability).
--
--   *Formalization note.* Neither the definitions nor the statements assert that $s \mapsto$ `bochnerRiesz α s f x` is differentiable, although `literalSteinSquareFunction` is defined through `deriv`. The operators are the literal Fourier integrals: no extension by density to larger function spaces is defined, and the other sign of the half wave is not defined. In particular, for a function $f$ that is not integrable, `angularFourier f` is $0$ by Mathlib's convention, so `bochnerRiesz δ R f` is the zero function; the statements apply these multiplier operators to Schwartz functions only.
-- source:
--   OpenAI, Local smoothing for the Euclidean wave equation, OpenAI Math Release preprint, October 25, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf, p. 1, §1, §9, §10 and §11 (half-wave propagator, spherical extension, Kakeya tubes, Bochner–Riesz means, Stein square function); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LocalSmoothing.lean (result family 079), Apache License 2.0

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Order.CompletePartialOrder

/-!
# Euclidean local smoothing and its consequences

Standalone Comparator reference: six independent targets, no definition holes.
Fourier transforms use angular frequency; all dimensions satisfy `2 ≤ n`.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace OAI.Analysis.Fourier.LocalSmoothing.Comparator

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def angularFourier {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x

def angularInverse {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ

def halfWaveIntegral {n : ℕ} (t : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    angularFourier f ξ)

def besselPotential {n : ℕ} (s : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • angularFourier f ξ)

def observationMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Icc 1 2))

namespace Implications

/-- Surface measure on the unit sphere, viewed as a measure on ambient space. -/
def sphereMeasure (n : ℕ) : Measure (Space n) :=
  (volume : Measure (Space n)).toSphere.map Subtype.val

def sphericalExtension {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂sphereMeasure n

def conjugateExponent (a : ℝ≥0∞) : ℝ :=
  if a = ∞ then 1 else a.toReal / (a.toReal - 1)

def bochnerRieszSymbol {n : ℕ} (δ R : ℝ) (ξ : Space n) : ℝ :=
  (max (1 - (‖ξ‖ / R) ^ 2) 0) ^ δ

def bochnerRiesz {n : ℕ} (δ R : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ bochnerRieszSymbol δ R ξ • angularFourier f ξ)

def unitSegment {n : ℕ} (ω x : Space n) : Set (Space n) :=
  {y | ∃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), y = x + t • ω}

/-- Open radius-`δ` neighbourhood of the unit segment in direction `ω`. -/
def tube {n : ℕ} (δ : ℝ) (ω x : Space n) : Set (Space n) :=
  ⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ

def kakeyaMaximal {n : ℕ} (δ : ℝ) (f : Space n → ℂ) (ω : Space n) : ℝ≥0∞ :=
  ⨆ x : Space n,
    (∫⁻ y in tube δ ω x, ‖f y‖ₑ) / volume (tube δ ω x)

def IsKakeyaSet {n : ℕ} (F : Set (Space n)) : Prop :=
  ∀ ω : Space n, ‖ω‖ = 1 → ∃ x, unitSegment ω x ⊆ F

end Implications

namespace Stein

/-- The square function with the actual radius derivative `r ∂ᵣ Bᵅᵣ f`. -/
def literalSteinSquareFunction {n : ℕ} (α : ℝ) (f : Space n → ℂ)
    (x : Space n) : ℝ≥0∞ :=
  (∫⁻ r in Set.Ioi (0 : ℝ),
    ‖r • deriv (fun s => Implications.bochnerRiesz α s f x) r‖ₑ ^ 2 /
      ENNReal.ofReal r) ^ (1 / 2 : ℝ)

end Stein

end OAI.Analysis.Fourier.LocalSmoothing.Comparator


