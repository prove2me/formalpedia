-- Prove2me | Definitions.hex_7c.hex_2b.Def_AtlasLightBending_Model
-- name    : AtlasLightBending_Model
-- status  : Definition
-- author  : @He Wang
-- created : 2026-11-29T17:05:42.08419+00:00
-- url     : https://prove2.me/theorems/7c2b6bb2-429b-5da1-8fed-a11f483d3362
-- title:
--   A static isotropic weak-field metric and its linearized vacuum condition
-- statement:
--   In a four-dimensional Minkowski background put $U=m/r$, $h_{00}=2U$, $h_{ij}=2\gamma U\delta_{ij}$ and $h_{0i}=0$. The definitions specify the affine metric family, its inverse and positivity domain, its connection and curvature variations, and linearized vacuum on $r>0$.
-- source:
--   ATLAS Light Bending, source commit fe20d90a3bdc99e0e2e3745b5f08c0580272c0e9, demos/weak_field_light_bending/WeakFieldLightBending/Model.lean. Physical context: C. M. Will, The Confrontation between General Relativity and Experiment, Living Reviews in Relativity 17, 4 (2014), section on the deflection of light, https://doi.org/10.12942/lrr-2014-4.

import Definitions.hex_5e.hex_e9.Def_Atlas_EinsteinMaxwell_Variation_Defs

namespace AtlasLightBending

open ExactVacuumAtlas ExactVacuumAtlas.Variation

/-- Euclidean radius `r(x) = √((x¹)² + (x²)² + (x³)²)` of the spatial part of `x`. -/
noncomputable def rad (x : Pt 4) : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)

/-- Potential `U(x) = m / r(x)` (Lean's total division gives `0` at `r = 0`; only `r > 0` is ever used). -/
noncomputable def pot (m : ℝ) (x : Pt 4) : ℝ := m / rad x

/-- `Ω = {x : r(x) > 0}`. -/
def Omega : Set (Pt 4) := {x | 0 < rad x}

/-- Minkowski metric `η = diag(-1, 1, 1, 1)` as a constant coordinate metric (Atlas `eta 3`). -/
def etaM : Metric 4 := fun i j _ => eta 3 i j

/-- Perturbation `h₀₀ = 2U`, `h₀ᵢ = hᵢ₀ = 0`, `hᵢⱼ = 2γUδᵢⱼ` (`i, j ∈ {1,2,3}`). -/
noncomputable def hPert (m γ : ℝ) : Metric 4 := fun i j x =>
  if i = j then (if i = 0 then 2 * pot m x else 2 * γ * pot m x) else 0

/-- Affine metric family `g_ε = η + ε h` (not assumed to solve any field equation for `ε ≠ 0`). -/
noncomputable def gFam (m γ ε : ℝ) : Metric 4 := fun i j x => eta 3 i j + ε * hPert m γ i j x

/-- Inverse of `g_ε`: `g^{00} = -1/(1 - 2εU)`, `g^{ii} = 1/(1 + 2γεU)`, off-diagonal `0`
(a true inverse on `famDom`, proved in `Family.lean`; at `ε = 0` it is `η` everywhere). -/
noncomputable def ginvFam (m γ ε : ℝ) : Metric 4 := fun i j x =>
  if i = j then (if i = 0 then -1 / (1 - 2 * ε * pot m x) else 1 / (1 + 2 * γ * ε * pot m x)) else 0

/-- Open domain `W_{m,γ} = {(ε, x) : r > 0, r - 2εm > 0, r + 2γεm > 0}` of the family. -/
def famDom (m γ : ℝ) : Set (ℝ × Pt 4) :=
  {p | 0 < rad p.2 ∧ 0 < rad p.2 - 2 * p.1 * m ∧ 0 < rad p.2 + 2 * γ * p.1 * m}

/-- First-order Christoffel symbols `Γ⁽¹⁾[h] = chrVar(η, η, h)` (registered IV-03 operator J2). -/
noncomputable def chr1 (m γ : ℝ) : Fin 4 → Fin 4 → Fin 4 → Pt 4 → ℝ := chrVar etaM etaM (hPert m γ)

/-- First-order Ricci tensor `R⁽¹⁾[h] = ricciVar(η, η, h)` (registered IV-03 operator J3). -/
noncomputable def ric1 (m γ : ℝ) : Fin 4 → Fin 4 → Pt 4 → ℝ := ricciVar etaM etaM (hPert m γ)

/-- First-order vacuum condition: `R⁽¹⁾_{μν}[h_{m,γ}](x) = 0` for all `x ∈ Ω` and all `μ, ν`.
It contains no condition on `γ`. -/
def LinearVacuum (m γ : ℝ) : Prop := ∀ x ∈ Omega, ∀ μ ν : Fin 4, ric1 m γ μ ν x = 0

end AtlasLightBending


