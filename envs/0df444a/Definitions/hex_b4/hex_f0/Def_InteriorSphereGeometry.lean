-- Prove2me | Definitions.hex_b4.hex_f0.Def_InteriorSphereGeometry
-- name    : InteriorSphereGeometry
-- status  : Definition
-- author  : @BishopWolf
-- created : 2026-12-05T11:41:18.007694+00:00
-- url     : https://prove2.me/theorems/b4f04baa-dd23-5311-80a0-c4b299f9f2f0
-- title:
--   Geometry and fluid data for the interior of a constant-density sphere
-- statement:
--   This file fixes the geometry and the matter data of Schwarzschild's constant-density interior, the static solution of Einstein's equations inside a sphere of incompressible fluid.
--
--   Let $\rho$ be the constant density and let
--
--   $$R_c^2 = \frac{3}{8\pi\rho}$$
--
--   be the curvature radius of the interior three-sphere; the fluid surface sits at the areal radius $R_a$, at polar angle $\chi_a$ with $\sin\chi_a = R_a/R_c$. In areal coordinates $(t,r,\theta,\varphi)$ the interior metric is
--
--   $$ds^2 = -A(r)^2\,dt^2 + \frac{dr^2}{1-r^2/R_c^2} + r^2\left(d\theta^2 + \sin^2\theta\,d\varphi^2\right), \qquad A(r) = \frac{3}{2}\cos\chi_a - \frac{1}{2}\sqrt{1-\frac{r^2}{R_c^2}},$$
--
--   so that the lapse coefficient $A$ takes the value $\sqrt{1-R_a^2/R_c^2}$ at the surface, matching the exterior solution there.
--
--   The definitions assembled here are:
--
--   1. the lapse coefficient $A$ with its first two derivatives in $r$, and the factor $1-r^2/R_c^2$ that appears both in the radial component and in $A$;
--   2. the metric $g_{\mu\nu}$ and its inverse $g^{\mu\nu}$, with $g^{tt} = -1/A^2$, $g^{rr} = 1-r^2/R_c^2$, $g^{\theta\theta} = r^{-2}$ and $g^{\varphi\varphi} = (r^2\sin^2\theta)^{-1}$;
--   3. the coordinate derivatives of the metric, the Christoffel symbols $\Gamma^{i}{}_{jk}$ and their coordinate derivatives, and from them the Ricci tensor $R_{jk}$ and the Ricci scalar $R$;
--   4. the Einstein tensor $G_{\mu\nu} = R_{\mu\nu} - \tfrac{1}{2}R\,g_{\mu\nu}$ and, with both indices raised, $G^{\mu\nu}$;
--   5. the matter content of the fluid at rest in these coordinates: the density $\rho = 3/(8\pi R_c^2)$, the pressure
--
--   $$p = \frac{1}{8\pi R_c^2}\left(\frac{\sqrt{1-r^2/R_c^2}}{A(r)} - 1\right),$$
--
--   the four-velocity $u_t = -A$ (equivalently $u^t = 1/A$), the stress-energy tensor $T_{\mu\nu} = (\rho+p)u_\mu u_\nu + p\,g_{\mu\nu}$ and its raised form;
--   6. the coordinate derivative of a field on the chart and the coordinate divergence $\nabla_\mu T^{\mu\nu} = \partial_\mu T^{\mu\nu} + \Gamma^{\mu}{}_{\mu\lambda}T^{\lambda\nu} + \Gamma^{\nu}{}_{\mu\lambda}T^{\mu\lambda}$, instantiated on the raised stress-energy tensor.
--
--   These are the objects in terms of which the field equations of the interior are stated: the assertions that $G_{\mu\nu} = 8\pi T_{\mu\nu}$ componentwise and that the stress-energy tensor is conserved are theorems about the definitions collected here, not part of this file.
--
--   **Formalization Note** Coordinates are `Fin 4` indices `(0,1,2,3) = (t,r,θ,φ)`; `interiorMetric` is a `Matrix (Fin 4) (Fin 4) ℝ`, and raised tensors are obtained by contracting with `interiorMetricInv` rather than through a bundled inverse-metric structure. No inverse-law proof is included: the file is definitions only.
-- source:
--   Schwarzschild 1916, Über das Gravitationsfeld einer Kugel aus inkompressibler Flüssigkeit, Sitzungsberichte der Preussischen Akademie der Wissenschaften (1916) 424-434; metric in areal coordinates as in the Schwarzschild interior solution. Formalisation: https://github.com/BishopWolf/physics/blob/master/proofs/InteriorSphereFieldEquations.lean

import Mathlib

/-!
# Geometry and fluid data for the interior of a constant-density sphere

This file collects the data of Schwarzschild's incompressible interior in areal
coordinates `(t, r, θ, φ)`: the metric and its inverse, the connection and its
coordinate derivatives, the Ricci and Einstein tensors, and the density,
pressure, four-velocity and stress-energy tensor of the fluid at rest in these
coordinates.

## Notation

`Rc` is the curvature radius of the interior three-sphere, `Rc ^ 2 = 3 / (8 π ρ)`,
and `Ra` is the areal radius of the fluid surface, with `sin χ_a = Ra / Rc`. The
four coordinates are `(t, r, θ, φ)` with `Fin 4` indices `0, 1, 2, 3`.

All index conventions are those of the accompanying theorem file: `Fin 4` numbers
`(t, r, θ, φ)`, index `0` is time, and the metric, Ricci and Einstein tensors are
lowered, their raised counterparts being obtained with `interiorMetricInv`.
-/

noncomputable section

namespace InteriorSphereGeometry

/-- The factor `1 - r²/Rc²` appearing in the radial component of the metric and in
the lapse coefficient. -/
def lapseSq (Rc r : ℝ) : ℝ := 1 - r ^ 2 / Rc ^ 2

/-- The lapse coefficient of the interior, `A = 3/2 cos χ_a - 1/2 √(1 - r²/Rc²)`,
with `cos χ_a = √(1 - Ra²/Rc²)`. At `r = Ra` it equals
`√(1 - Ra²/Rc²)`, which is also the value of the exterior coefficient there. -/
def lapseCoeff (Rc Ra r : ℝ) : ℝ :=
  3 / 2 * Real.sqrt (1 - Ra ^ 2 / Rc ^ 2) - 1 / 2 * Real.sqrt (lapseSq Rc r)

/-- The derivative `A'` of the lapse coefficient in `r`. -/
def lapseCoeffPrime (Rc r : ℝ) : ℝ := r / (2 * Rc ^ 2 * Real.sqrt (lapseSq Rc r))

/-- The second derivative `A''` of the lapse coefficient in `r`. -/
def lapseCoeffSecond (Rc r : ℝ) : ℝ :=
  (1 / (2 * Rc ^ 2)) * (1 / Real.sqrt (lapseSq Rc r)
    + r ^ 2 / (Rc ^ 2 * lapseSq Rc r * Real.sqrt (lapseSq Rc r)))

/-- The interior metric in areal coordinates,
`ds² = -A² dt² + dr²/(1 - r²/Rc²) + r² (dθ² + sin²θ dφ²)`, as the matrix of its
components at `(t, r, θ, φ)`. -/
def interiorMetric (Rc Ra _t r θ _φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-(lapseCoeff Rc Ra r ^ 2), 0, 0, 0],
    ![0, (1 - r ^ 2 / Rc ^ 2)⁻¹, 0, 0],
    ![0, 0, r ^ 2, 0],
    ![0, 0, 0, r ^ 2 * Real.sin θ ^ 2]]

/-- The inverse of `interiorMetric`, with components
`g^{tt} = -1/A²`, `g^{rr} = 1 - r²/Rc²`, `g^{θθ} = 1/r²`, `g^{φφ} = 1/(r² sin²θ)`. -/
def interiorMetricInv (Rc Ra _t r θ _φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-(lapseCoeff Rc Ra r ^ 2)⁻¹, 0, 0, 0],
    ![0, 1 - r ^ 2 / Rc ^ 2, 0, 0],
    ![0, 0, (r ^ 2)⁻¹, 0],
    ![0, 0, 0, (r ^ 2 * Real.sin θ ^ 2)⁻¹]]

/-- The derivative of the component `g_{ij}` in the direction of the coordinate
numbered `n`, at `(t, r, θ, φ)`; the metric does not depend on `t` or `φ`. -/
def metricDeriv (Rc Ra t r θ φ : ℝ) (n i j : Fin 4) : ℝ :=
  if n = 1 then deriv (fun s : ℝ => interiorMetric Rc Ra t s θ φ i j) r
  else if n = 2 then deriv (fun s : ℝ => interiorMetric Rc Ra t r s φ i j) θ
  else 0

/-- The Christoffel symbol `Γⁱⱼₖ` of the interior metric, built from the inverse
metric and the coordinate derivatives of the metric. -/
def christoffel (Rc Ra t r θ φ : ℝ) (i j k : Fin 4) : ℝ :=
  1 / 2 * ∑ m : Fin 4, interiorMetricInv Rc Ra t r θ φ i m *
    (metricDeriv Rc Ra t r θ φ j m k + metricDeriv Rc Ra t r θ φ k m j -
      metricDeriv Rc Ra t r θ φ m j k)

/-- The derivative of a Christoffel symbol in the direction of the coordinate
numbered `n`. -/
def christoffelDeriv (Rc Ra t r θ φ : ℝ) (n i j k : Fin 4) : ℝ :=
  if n = 1 then deriv (fun s : ℝ => christoffel Rc Ra t s θ φ i j k) r
  else if n = 2 then deriv (fun s : ℝ => christoffel Rc Ra t r s φ i j k) θ
  else 0

/-- The Ricci tensor of the interior metric,
`R_{jk} = ∂_m Γ^m_{jk} - ∂_k Γ^m_{jm} + Γ^m_{mn} Γ^n_{jk} - Γ^n_{jm} Γ^m_{kn}`. -/
def ricci (Rc Ra t r θ φ : ℝ) (j k : Fin 4) : ℝ :=
  Finset.univ.sum (fun m : Fin 4 => christoffelDeriv Rc Ra t r θ φ m m j k)
    - Finset.univ.sum (fun m : Fin 4 => christoffelDeriv Rc Ra t r θ φ k m j m)
    + Finset.univ.sum (fun m : Fin 4 => Finset.univ.sum (fun n : Fin 4 =>
        christoffel Rc Ra t r θ φ m m n * christoffel Rc Ra t r θ φ n j k))
    - Finset.univ.sum (fun m : Fin 4 => Finset.univ.sum (fun n : Fin 4 =>
        christoffel Rc Ra t r θ φ n j m * christoffel Rc Ra t r θ φ m k n))

/-- The Ricci scalar, the Ricci tensor contracted with the inverse metric. -/
def ricciScalar (Rc Ra t r θ φ : ℝ) : ℝ :=
  -ricci Rc Ra t r θ φ 0 0 / lapseCoeff Rc Ra r ^ 2
    + lapseSq Rc r * ricci Rc Ra t r θ φ 1 1
    + ricci Rc Ra t r θ φ 2 2 / r ^ 2
    + ricci Rc Ra t r θ φ 3 3 / (r ^ 2 * Real.sin θ ^ 2)

/-- The Einstein tensor `G_{μν} = R_{μν} - ½ R g_{μν}` of the interior. -/
def einstein (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  ricci Rc Ra t r θ φ i j
    - 1 / 2 * interiorMetric Rc Ra t r θ φ i j * ricciScalar Rc Ra t r θ φ

/-- The density of the incompressible interior, `ρ = 3/(8πRc²)`. -/
def interiorDensity (Rc : ℝ) : ℝ := 3 / (8 * Real.pi * Rc ^ 2)

/-- The pressure `p = (√a/A - 1)/(8πRc²)`, with `a = 1 - r²/Rc²`; it vanishes at
`r = Ra`, where `A = √a`. -/
def interiorPressure (Rc Ra r : ℝ) : ℝ :=
  (Real.sqrt (lapseSq Rc r) / lapseCoeff Rc Ra r - 1) / (8 * Real.pi * Rc ^ 2)

/-- The four-velocity of the fluid at rest in the areal coordinates, `u_t = -A`
and the other components zero. -/
def interiorFourVelocity (Rc Ra r : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then -lapseCoeff Rc Ra r else 0

/-- The stress-energy tensor `T_{ij} = (ρ + p) u_i u_j + p g_{ij}` of the fluid at
rest in the areal coordinates. -/
def interiorStressEnergy (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  (interiorDensity Rc + interiorPressure Rc Ra r)
      * interiorFourVelocity Rc Ra r i * interiorFourVelocity Rc Ra r j
    + interiorPressure Rc Ra r * interiorMetric Rc Ra t r θ φ i j

/-- The four-velocity of the fluid with an upper index, `u^t = 1/A`. -/
def velocityUp (Rc Ra r : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then (lapseCoeff Rc Ra r)⁻¹ else 0

/-- The stress-energy tensor with upper indices,
`T^{ij} = (ρ + p) u^i u^j + p g^{ij}`. -/
def stressEnergyUp (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  (interiorDensity Rc + interiorPressure Rc Ra r)
      * velocityUp Rc Ra r i * velocityUp Rc Ra r j
    + interiorPressure Rc Ra r * interiorMetricInv Rc Ra t r θ φ i j

/-- The derivative of a field on the chart in the direction of the coordinate
`μ`, taken along the coordinate line through `x`. -/
def coordDeriv (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun s : ℝ => f (Function.update x μ s)) (x μ)

/-- The raised stress-energy tensor as a field on the coordinate chart. -/
def stressEnergyUpChart (Rc Ra : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  stressEnergyUp Rc Ra (x 0) (x 1) (x 2) (x 3) i j

/-- The coordinate divergence `∇_μ T^{μν}` of a tensor field with a given
connection, `∂_μ T^{μν} + Γ^μ_{μλ} T^{λν} + Γ^ν_{μλ} T^{μλ}`, with partial
derivatives taken with `coordDeriv`. -/
def chartDivergence (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  (∑ μ : Fin 4, coordDeriv μ (fun y => T y μ ν) x)
    + (∑ μ : Fin 4, ∑ k : Fin 4, Γ μ μ k * T x k ν)
    + (∑ μ : Fin 4, ∑ k : Fin 4, Γ ν μ k * T x μ k)

/-- The coordinate divergence of the raised stress-energy tensor. -/
def stressEnergyDivergence (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  chartDivergence (fun i j k => christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) i j k)
    (fun y i j => stressEnergyUpChart Rc Ra y i j) x ν

/-- The Einstein tensor of the interior with both indices raised,
`G^{ij} = g^{iα} g^{jβ} G_{αβ}`. -/
def einsteinUp (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4,
    interiorMetricInv Rc Ra t r θ φ i α * interiorMetricInv Rc Ra t r θ φ j β
      * einstein Rc Ra t r θ φ α β

/-- The raised Einstein tensor as a field on the coordinate chart. -/
def einsteinUpChart (Rc Ra : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  einsteinUp Rc Ra (x 0) (x 1) (x 2) (x 3) i j

end InteriorSphereGeometry


