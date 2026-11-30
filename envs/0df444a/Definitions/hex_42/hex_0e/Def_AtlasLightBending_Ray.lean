-- Prove2me | Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray
-- name    : AtlasLightBending_Ray
-- status  : Definition
-- author  : @He Wang
-- created : 2026-11-29T17:09:38.042878+00:00
-- url     : https://prove2.me/theorems/420ef49e-478f-5bde-8c88-d331dc35a9b9
-- title:
--   First-order null rays and their signed deflection
-- statement:
--   On the background line $q_0(s)=(s,b,0,s)$, define the trial paths, coordinate derivatives, geodesic and null residuals, first-order ray predicate, signed direction angle, and a four-component witness. The finite transverse observable is $D_\xi(L)=\xi^{1\prime}(-L)-\xi^{1\prime}(L)$.
-- source:
--   ATLAS Light Bending, source commit fe20d90a3bdc99e0e2e3745b5f08c0580272c0e9, demos/weak_field_light_bending/WeakFieldLightBending/Spec.lean. Physical context: C. M. Will, The Confrontation between General Relativity and Experiment, Living Reviews in Relativity 17, 4 (2014), section on the deflection of light, https://doi.org/10.12942/lrr-2014-4.

import Definitions.hex_7c.hex_2b.Def_AtlasLightBending_Model

namespace AtlasLightBending

open ExactVacuumAtlas ExactVacuumAtlas.Variation

/-- Background null direction `k = (1, 0, 0, 1)`. -/
def kVec : Pt 4 := ![1, 0, 0, 1]

/-- Background straight ray `q₀(s) = (s, b, 0, s)`. -/
def q0 (b s : ℝ) : Pt 4 := ![s, b, 0, s]

/-- Coordinate velocity `q^μ'(s)` (Mathlib `deriv` of the component). -/
noncomputable def vel (q : ℝ → Pt 4) (s : ℝ) (μ : Fin 4) : ℝ := deriv (fun t => q t μ) s

/-- Coordinate acceleration `q^μ''(s)`. -/
noncomputable def acc (q : ℝ → Pt 4) (s : ℝ) (μ : Fin 4) : ℝ := deriv (fun t => vel q t μ) s

/-- Trial family `q_ε = q₀ + ε ξ`. -/
def qFam (b : ℝ) (ξ : ℝ → Pt 4) (ε s : ℝ) : Pt 4 := q0 b s + ε • ξ s

/-- Geodesic residual of the full metric `g_ε` along `q_ε`:
`E^μ(ε, s) = q_ε^μ'' + Γ^μ_{αβ}[g_ε](q_ε) q_ε^α' q_ε^β'`. -/
noncomputable def rayE (m γ b : ℝ) (ξ : ℝ → Pt 4) (ε s : ℝ) (μ : Fin 4) : ℝ :=
  acc (qFam b ξ ε) s μ + ∑ α : Fin 4, ∑ β : Fin 4,
    christoffel (gFam m γ ε) (ginvFam m γ ε) μ α β (qFam b ξ ε s) *
      vel (qFam b ξ ε) s α * vel (qFam b ξ ε) s β

/-- Null residual `N(ε, s) = g_ε(q_ε)(q_ε', q_ε')`. -/
noncomputable def rayN (m γ b : ℝ) (ξ : ℝ → Pt 4) (ε s : ℝ) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, gFam m γ ε α β (qFam b ξ ε s) * vel (qFam b ξ ε) s α * vel (qFam b ξ ε) s β

/-- First-order ray: `C²` regularity, all four linearised geodesic equations
`ξ^μ'' + Γ⁽¹⁾^μ_{αβ}(q₀) k^α k^β = 0` and the linearised null condition `h(q₀)(k,k) + 2 η(k, ξ') = 0`.
No transverse equation, integral or deflection value is part of the definition. -/
def FirstOrderRay (m γ b : ℝ) (ξ : ℝ → Pt 4) : Prop :=
  ContDiff ℝ 2 ξ ∧
  (∀ s : ℝ, ∀ μ : Fin 4,
    acc ξ s μ + ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ μ α β (q0 b s) * kVec α * kVec β = 0) ∧
  (∀ s : ℝ,
    ∑ α : Fin 4, ∑ β : Fin 4, hPert m γ α β (q0 b s) * kVec α * kVec β +
      2 * ∑ α : Fin 4, ∑ β : Fin 4, eta 3 α β * kVec α * vel ξ s β = 0)

/-- Transverse velocity change `D_ξ(L) = ξ¹'(-L) - ξ¹'(L)`. -/
noncomputable def deflD (ξ : ℝ → Pt 4) (L : ℝ) : ℝ := vel ξ (-L) 1 - vel ξ L 1

/-- Signed direction angle in the chosen chart: `θ_ε(s) = arctan(q_ε¹'(s) / q_ε³'(s))`. -/
noncomputable def rayAngle (b : ℝ) (ξ : ℝ → Pt 4) (ε s : ℝ) : ℝ :=
  Real.arctan (vel (qFam b ξ ε) s 1 / vel (qFam b ξ ε) s 3)

/-- Signed finite angle difference `Θ_ε(L) = θ_ε(-L) - θ_ε(L)`. -/
noncomputable def angleDiff (b : ℝ) (ξ : ℝ → Pt 4) (ε L : ℝ) : ℝ :=
  rayAngle b ξ ε (-L) - rayAngle b ξ ε L

/-- Explicit four-component witness, `A(s) = arsinh(s/b)`, `κ = (1+γ)m`:
`ξ⁰ = 2mA`, `ξ¹ = -(κ/b)(s + √(b² + s²))`, `ξ² = 0`, `ξ³ = (1-γ)mA`. -/
noncomputable def rayWitness (m γ b s : ℝ) : Pt 4 :=
  ![2 * m * Real.arsinh (s / b), -((1 + γ) * m / b) * (s + Real.sqrt (b ^ 2 + s ^ 2)), 0,
    (1 - γ) * m * Real.arsinh (s / b)]

end AtlasLightBending


