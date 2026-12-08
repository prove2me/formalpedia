-- Prove2me | Definitions.hex_4e.hex_c6.Def_QChernoffMetric_Qubit
-- name    : QChernoffMetric_Qubit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:53:50.214994+00:00
-- url     : https://prove2.me/theorems/4ec6f8dc-8564-5626-872c-c986ad405ea3
-- title:
--   Qubit Bloch states, the qubit metrics (74) and (77), spherical coordinates and the quantum Chernoff geodesic distance
-- statement:
--   Bloch vectors $\vec r\in\mathbb R^3$, $\rho(\vec r)=(\mathbb 1+\vec r\cdot\vec\sigma)/2$; a direction $v$ stands for $d\rho=v\cdot\vec\sigma/2$. For $\vec r\ne0$: $dr=\hat r\cdot v$, $r^2d\Omega^2=\|v\|^2-(\hat r\cdot v)^2$. $g_{QC}(\vec r,v)=\tfrac18[dr^2/(1-r^2)+2(1-\sqrt{1-r^2})d\Omega^2]$ (Eq. (77)) and $g_{CC}(\vec r,v)=\tfrac18[dr^2/(1-r^2)+r^2d\Omega^2]$ (Eq. (74)) on the open ball, both $\|v\|^2/8$ at $\vec r=0$. Spherical coordinates $(r,\theta,\phi)\mapsto(r\sin\theta\cos\phi,r\sin\theta\sin\phi,r\cos\theta)$ and the Gram matrix of a pulled-back metric; the box $(0,1)\times(0,\pi)\times(0,2\pi)$. The length of a curve is $\int_0^1\sqrt{g_{QC}(\gamma,\gamma')}\,dt\in[0,\infty]$ and the geodesic distance is its infimum over curves continuous on $[0,1]$, $C^1$ on $(0,1)$, inside the open ball on $(0,1)$, joining the two Bloch vectors.
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, pp. 11-13 (Sec. VI, Eqs. (73)-(83))

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic

/-!
# Qubits: Bloch states, the qubit metrics, spherical coordinates and the geodesic distance

Calsamiglia et al., arXiv:0708.2343v2, pp. 11-13 (Sec. VI, Eqs. (73)-(83)).

* `Vec3 = Fin 3 → ℝ` (Bloch vectors), `dot3`, `nrm3` the Euclidean dot product and norm.
* `blochState r = (𝟙 + r·σ)/2` with the Pauli matrices `σ = (σx, σy, σz)`; a density matrix iff
  `‖r‖ ≤ 1`, pure iff `‖r‖ = 1`. A tangent vector `v` stands for `dρ = v·σ/2`.
* For `r ≠ 0`: `radialD r v = r̂·v` (the differential `dr`) and `tangSq r v = ‖v‖² − (r̂·v)²`
  (`= r² dΩ²`, `dΩ² = dθ² + sin²θ dφ²`).
* `gQC r v`: Eq. (77), `(1/8)[dr²/(1 − r²) + 2(1 − √(1 − r²)) dΩ²]` for `0 < ‖r‖ < 1`, and its limit
  `‖v‖²/8` at `r = 0` (spherical coordinates are singular there).
* `gCC r v`: Eq. (74), `(1/8)[dr²/(1 − r²) + r² dΩ²]` for `0 < ‖r‖ < 1`, and `‖v‖²/8` at `r = 0`.
* `sphMap (r, θ, φ) = (r sin θ cos φ, r sin θ sin φ, r cos θ)` (θ the polar angle);
  `sphGram g x` the Gram matrix in the coordinates `(r, θ, φ)` of the pull-back of the quadratic
  form `g` along `sphMap` (polarization on the coordinate basis); `sphBox = (0,1) × (0,π) × (0,2π)`.
* `qcLength γ = ∫_{(0,1)} √(gQC(γ t, γ′ t)) dt ∈ [0, ∞]` and `qcGeodesicDist r₀ r₁` its infimum
  over curves `γ : ℝ → ℝ³` continuous on `[0,1]`, `C¹` on `(0,1)`, inside the open ball on `(0,1)`,
  from `r₀` to `r₁` (the end points may be pure states).
-/

noncomputable section

namespace QChernoffMetric

open Matrix
open scoped ComplexOrder

/-- Bloch vectors. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Euclidean dot product on `ℝ³`. -/
def dot3 (a b : Vec3) : ℝ := ∑ i, a i * b i

/-- Euclidean norm on `ℝ³`. -/
def nrm3 (a : Vec3) : ℝ := Real.sqrt (dot3 a a)

/-- Pauli matrices `σx, σy, σz`. -/
def pauli : Fin 3 → Mat 2
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

/-- Qubit state with Bloch vector `r`: `(𝟙 + r·σ)/2`. -/
def blochState (r : Vec3) : Mat 2 :=
  (1 / 2 : ℂ) • (1 + ∑ i, (r i : ℂ) • pauli i)

/-- Radial differential `dr = r̂·v`. -/
def radialD (r v : Vec3) : ℝ := dot3 r v / nrm3 r

/-- Tangential part `r² dΩ² = ‖v‖² − (r̂·v)²`. -/
def tangSq (r v : Vec3) : ℝ := dot3 v v - radialD r v ^ 2

/-- Quantum Chernoff qubit metric, Eq. (77) (open Bloch ball; `‖v‖²/8` at `r = 0`). -/
def gQC (r v : Vec3) : ℝ :=
  if r = 0 then dot3 v v / 8 else
    (1 / 8 : ℝ) * (radialD r v ^ 2 / (1 - nrm3 r ^ 2) +
      2 * (1 - Real.sqrt (1 - nrm3 r ^ 2)) * (tangSq r v / nrm3 r ^ 2))

/-- Local (one-half Bures) qubit metric, Eq. (74) (open Bloch ball; `‖v‖²/8` at `r = 0`). -/
def gCC (r v : Vec3) : ℝ :=
  if r = 0 then dot3 v v / 8 else
    (1 / 8 : ℝ) * (radialD r v ^ 2 / (1 - nrm3 r ^ 2) + tangSq r v)

/-- Spherical coordinates `(r, θ, φ) ↦ (r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
def sphMap (x : Vec3) : Vec3 :=
  ![x 0 * Real.sin (x 1) * Real.cos (x 2), x 0 * Real.sin (x 1) * Real.sin (x 2),
    x 0 * Real.cos (x 1)]

/-- Gram matrix, in the coordinates `(r, θ, φ)`, of the pull-back of the quadratic form `g`
along `sphMap` (the metric tensor in spherical coordinates). -/
def sphGram (g : Vec3 → Vec3 → ℝ) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let q : Vec3 → ℝ := fun w => g (sphMap x) (fderiv ℝ sphMap x w)
  fun a b => (q (Pi.single a 1 + Pi.single b 1) - q (Pi.single a 1) - q (Pi.single b 1)) / 2

/-- The coordinate box `(0,1) × (0,π) × (0,2π)`. -/
def sphBox : Set Vec3 :=
  Set.univ.pi ![Set.Ioo 0 1, Set.Ioo 0 Real.pi, Set.Ioo 0 (2 * Real.pi)]

/-- Admissible curves for the geodesic distance from `r₀` to `r₁`. -/
def QCAdmissible (γ : ℝ → Vec3) (r₀ r₁ : Vec3) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ ContDiffOn ℝ 1 γ (Set.Ioo 0 1) ∧ γ 0 = r₀ ∧ γ 1 = r₁ ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, nrm3 (γ t) < 1

/-- Length of a curve for the quantum Chernoff metric (77). -/
def qcLength (γ : ℝ → Vec3) : ENNReal :=
  ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (gQC (γ t) (deriv γ t)))

/-- Geodesic distance of the quantum Chernoff qubit metric. -/
def qcGeodesicDist (r₀ r₁ : Vec3) : ENNReal :=
  ⨅ (γ : ℝ → Vec3) (_ : QCAdmissible γ r₀ r₁), qcLength γ

end QChernoffMetric


