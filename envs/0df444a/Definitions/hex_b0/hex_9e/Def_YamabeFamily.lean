-- Prove2me | Definitions.hex_b0.hex_9e.Def_YamabeFamily
-- name    : YamabeFamily
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T17:48:56.309396+00:00
-- url     : https://prove2.me/theorems/b09eb241-2572-5cf0-814f-3b8b90903672
-- title:
--   Exotic four-spheres, smooth metrics, the Yamabe invariant and the bounds of OpenAI's Yamabe-family challenge
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/YamabeFamily.lean` (openai/math, result family 381), copied unchanged except that the `public import Mathlib` of the module is narrowed to six Mathlib modules (each declaration elaborates to the same term; dropping one of them, the Mathlib module Geometry.Manifold.Sheaf.Basic, would change which `ChartedSpace` instance on the coordinate space is found). The paper sets out the objects on p. 1: “To state the result, let $R_g$ and $dV_g$ be the scalar curvature and volume form of a metric $g$ on a closed smooth four-manifold $M$. The Yamabe constant of its conformal class and the smooth Yamabe invariant of $M$ are $Y(M,[g]) = \inf_{u \in C^\infty(M),\, u>0} \frac{\int_M (6|du|_g^2 + R_g u^2)\, dV_g}{(\int_M u^4\, dV_g)^{1/2}}$, $Y(M) = \sup_{[g]} Y(M,[g])$.” (1.1) On p. 2: “Write $R_g^- = \max\{-R_g, 0\}$.” The paper's Theorem 1.1 speaks of “smoothings $X$ of $S^4$”.
--
--   **Spaces.** `Coord4` is $\mathbb{R}^4$ with its Euclidean norm; `Sphere4` is the unit sphere of $\mathbb{R}^5$ with Mathlib's standard smooth structure (stereographic charts).
--
--   **Exotic four-spheres.** A type $X$ with a topology and a chosen chart at each point (a `ChartedSpace` over `Coord4`) satisfies `ExoticFourSphere` when the charts are smoothly compatible ($C^\infty$, no boundary), there is a homeomorphism from $X$ onto `Sphere4`, and there is no diffeomorphism from $X$ onto `Sphere4`. The diffeomorphism is unoriented.
--
--   **Smooth metrics.** For a smooth four-manifold $X$, `SmoothMetric X` is Mathlib's type of smooth Riemannian metrics on the tangent bundle. In what follows every quantity is computed in the single chart chosen at the point in question: `SmoothMetric.coeff` is the matrix $g_{ij}$ of the metric in that chart, `partialCoord` a coordinate partial derivative, `christoffel` and `ricci` the Christoffel symbols and Ricci components of a matrix-valued function, `scalarCurvature` the contraction $\sum_{i,j} g^{ij} R_{ij}$ (positive on the round sphere), and `gradSq` the squared gradient $|du|_g^2$ of an arbitrary function. Mathlib's total functions supply junk values where a derivative does not exist or a matrix is not invertible.
--
--   **Volume.** On a type with a $\sigma$-algebra, `SmoothMetric.IsVolume g μ` says that in the chart chosen at each point $x$, the measure of the image of every measurable set $s$ inside the chart target is $\int_s \sqrt{\det g_{ij}}\,dy$ (Lebesgue measure on $\mathbb{R}^4$). `SmoothMetric.vol g` is a measure chosen by Hilbert's epsilon operator among those satisfying this; the definition does not assert that one exists or that it is unique.
--
--   **Curvature and the Yamabe quotient.** `SmoothMetric.negNorm g` is $\|R_g^-\|_{L^2} = (\int (\max\{-R_g, 0\})^2\, d\mathrm{vol}_g)^{1/2}$. `SmoothMetric.yamabeQuotient g u` is the quotient of (1.1), $\int (6|du|_g^2 + R_g u^2)\, d\mathrm{vol}_g$ divided by $(\int u^4\, d\mathrm{vol}_g)^{1/2}$, as a real number (Bochner integrals, $0$ when not integrable). `SmoothMetric.yamabeConstant g` is the infimum of the quotient, in the extended reals, over smooth functions $u>0$; `yamabeInvariant X` is the supremum of `yamabeConstant g` over all smooth metrics $g$ on $X$. The paper takes the supremum over conformal classes of the infimum for one representative; the infimum depends only on the class.
--
--   **The bounds.** For a real $c$, `YamabeBounds X c` says three things: for every smooth metric $g$ there is exactly one measure that is a volume for $g$, and $c \le \|R_g^-\|_{L^2}$; $-8\sqrt{2}\,\pi \le Y(X)$; and $Y(X) \le -c$. The measurable structure on $X$ is an arbitrary $\sigma$-algebra, tied to the topology only where a statement adds `BorelSpace`.
-- source:
--   OpenAI, Polynomial monopole degrees and infinitely many exotic four-spheres, OpenAI Math Release preprint, December 4, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026/paper.pdf, p. 1-2, §1 (the Yamabe constant, the Yamabe invariant, R_g^-, and smoothings of S^4); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/YamabeFamily.lean (result family 381), Apache License 2.0

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public noncomputable section

open scoped Manifold Topology ContDiff
open MeasureTheory

namespace OAI.Yamabe

abbrev Coord4 := EuclideanSpace ℝ (Fin 4)

abbrev Sphere4 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)

/-- Exoticity is unoriented. The homeomorphism also implies compactness,
Hausdorff separation and second countability. -/
def ExoticFourSphere (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X] : Prop :=
  IsManifold (𝓡 4) ∞ X ∧ Nonempty (X ≃ₜ Sphere4) ∧ ¬ Nonempty (X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere4)

section

variable (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X]
  [IsManifold (𝓡 4) ∞ X]

/-- Mathlib smooth Riemannian metric on a four-manifold. -/
abbrev SmoothMetric :=
  Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ Coord4 (TangentSpace (𝓡 4) (M := X))

variable {X}

namespace SmoothMetric

/-- Standard coordinate vector. -/
def e (i : Fin 4) : Coord4 := EuclideanSpace.single i 1

/-- A four-by-four real matrix. -/
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- Metric components in a chart. Evaluate at `y` in its target. -/
def coeff (g : SmoothMetric X) (x : X) (y : Coord4) : Mat :=
  let ψ := (chartAt Coord4 x).symm
  let dψ := mfderiv (𝓡 4) (𝓡 4) ψ y
  Matrix.of fun i j ↦ g.inner (ψ y) (dψ (e i)) (dψ (e j))

/-- Coordinate derivative ∂ᵢ f. -/
def partialCoord (i : Fin 4) (f : Coord4 → ℝ) (y : Coord4) : ℝ :=
  fderiv ℝ f y (e i)

/-- Christoffel symbol Γᵏᵢⱼ of metric with coefficients h. -/
def christoffel (h : Coord4 → Mat) (k i j : Fin 4) (y : Coord4) : ℝ :=
  ∑ l, (h y)⁻¹ k l *
    (partialCoord i (fun z ↦ h z l j) y +
     partialCoord j (fun z ↦ h z i l) y -
     partialCoord l (fun z ↦ h z i j) y) / 2

/-- Ricci component trace(w ↦ R(w, ∂ᵢ)∂ⱼ) in coordinates. -/
def ricci (h : Coord4 → Mat) (i j : Fin 4) (y : Coord4) : ℝ :=
  let Γ := christoffel h
  ∑ k, (partialCoord k (Γ k i j) y - partialCoord i (Γ k k j) y +
         ∑ l, (Γ k k l y * Γ l i j y - Γ k i l y * Γ l k j y))

/-- Scalar curvature (round sphere positive). -/
def scalarCurvature (g : SmoothMetric X) (x : X) : ℝ :=
  let y := chartAt Coord4 x x
  let h := g.coeff x
  ∑ i, ∑ j, (h y)⁻¹ i j * ricci h i j y

/-- |du|². -/
def gradSq (g : SmoothMetric X) (u : X → ℝ) (x : X) : ℝ :=
  let y := chartAt Coord4 x x
  let f := u ∘ (chartAt Coord4 x).symm
  ∑ i, ∑ j, (g.coeff x y)⁻¹ i j * partialCoord i f y * partialCoord j f y

variable [MeasurableSpace X]

/-- A measure is the volume measure if its coordinate expression in each
chart is sqrt(det g) times Lebesgue measure. -/
def IsVolume (g : SmoothMetric X) (μ : Measure X) : Prop :=
  ∀ (x : X) (s : Set Coord4), MeasurableSet s → s ⊆ (chartAt Coord4 x).target →
    μ ((chartAt Coord4 x).symm '' s) =
      ∫⁻ y in s, ENNReal.ofReal (Real.sqrt (g.coeff x y).det)

/-- Volume measure (when volume exists and is unique). -/
def vol (g : SmoothMetric X) : Measure X :=
  Classical.epsilon g.IsVolume

/-- ‖R⁻‖₂. -/
def negNorm (g : SmoothMetric X) : ℝ :=
  Real.sqrt (∫ x, (max (-g.scalarCurvature x) 0) ^ 2 ∂g.vol)

/-- Four-dimensional Yamabe quotient, to be evaluated on smooth positive u. -/
def yamabeQuotient (g : SmoothMetric X) (u : X → ℝ) : ℝ :=
  (∫ x, 6 * g.gradSq u x + g.scalarCurvature x * (u x) ^ 2 ∂g.vol) /
    Real.sqrt (∫ x, (u x) ^ 4 ∂g.vol)

/-- Infimum of Yamabe quotient on smooth positive functions. -/
def yamabeConstant (g : SmoothMetric X) : EReal :=
  ⨅ (u : X → ℝ) (_ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (_ : ∀ x, 0 < u x), (g.yamabeQuotient u : EReal)

end SmoothMetric

variable (X) [MeasurableSpace X]

/-- The supremum of the Yamabe constants over all smooth metrics. -/
def yamabeInvariant : EReal :=
  ⨆ g : SmoothMetric X, g.yamabeConstant

/-- Uniform curvature and Yamabe bounds, including uniqueness of the volume measure. -/
def YamabeBounds (c : ℝ) : Prop :=
  (∀ g : SmoothMetric X, (∃! μ, g.IsVolume μ) ∧ c ≤ g.negNorm) ∧
    ((-8 * Real.sqrt 2 * Real.pi : ℝ) : EReal) ≤ yamabeInvariant X ∧
    yamabeInvariant X ≤ ((-c : ℝ) : EReal)

end

end OAI.Yamabe


