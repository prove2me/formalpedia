-- Prove2me | Definitions.hex_1f.hex_4d.Def_QChernoffMetric_Prior
-- name    : QChernoffMetric_Prior
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:53:59.043214+00:00
-- url     : https://prove2.me/theorems/1f4d55c6-56a0-597b-b9a4-74aee421b027
-- title:
--   The eigenvalue simplex, $C_d$, linear coordinates of density matrices and the volume measure of the quantum Chernoff metric
-- statement:
--   The chart $\{x\in\mathbb R^{d-1}:x_i\ge0,\sum x_i\le1\}$ of the eigenvalue simplex with $\lambda=(x_1,\dots,x_{d-1},1-\sum x_i)$ (Lebesgue measure on it is $\prod d\lambda_i\,\delta(1-\sum\lambda_j)$). $\mathrm{eigDensity}(\lambda)=\prod_i\lambda_i^{-1/2}\prod_{i<j}(\sqrt{\lambda_i}-\sqrt{\lambda_j})^2$, $C_d=\int_{\mathrm{chart}}\mathrm{eigDensity}$ (Eq. (59) at $r=1$) and $P(\lambda)=\mathrm{eigDensity}(\lambda)/C_d$ (Eq. (58)). Linear coordinates $\theta$ of the trace-one Hermitian matrices (first $d-1$ diagonal entries, real and imaginary parts of the entries above the diagonal); the quantum Chernoff line element $\lim_{t\to0}(1-Q(\rho,\rho-tX))/t^2$ (Eq. (40)), its Gram matrix in $\theta$, the volume measure $\sqrt{\det g}\,d\theta$ on the full-rank density matrices, the inverse coordinate map, and the eigenvalues of a matrix in increasing order.
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, pp. 9-10 (Eqs. (52)-(59))

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic

/-!
# The eigenvalue simplex, `C_d`, and the volume element of the quantum Chernoff metric

Calsamiglia et al., arXiv:0708.2343v2, pp. 9-10 (Eqs. (52)-(59)).

* `simplexChart d = {x ∈ ℝ^{d−1} | xᵢ ≥ 0, Σ xᵢ ≤ 1}` and `lamOfChart x = (x₁, …, x_{d−1}, 1 − Σ xᵢ)`:
  Lebesgue measure on this chart is the measure `Πᵢ dλᵢ δ(1 − Σⱼ λⱼ)` of Eqs. (58)-(59).
* `eigDensity λ = Πᵢ λᵢ^{−1/2} Π_{i<j} (√λᵢ − √λⱼ)²` and `Cd d = ∫_{chart} eigDensity` (Eq. (59)
  at `r = 1`); `priorP d λ = eigDensity λ / Cd d` (Eq. (58)).
* Real coordinates of the trace-one Hermitian `d × d` matrices: `HIdx d = Fin (d−1) ⊕
  ({(i,j) | i < j} × Fin 2)`, `rhoOfCoords θ` has diagonal `(θ₁, …, θ_{d−1}, 1 − Σ θᵢ)` and
  upper entries `θ_{ij,0} + i θ_{ij,1}` (lower entries conjugate); `dRho w` is its linear part (the
  traceless Hermitian matrix with coordinates `w`).
* `qcMetric ρ X = lim_{t→0, t≠0} (1 − Q(ρ, ρ − tX))/t²` — the quantum Chernoff line element of
  Eq. (40), defined by the limit (not by its closed form); `qcGram θ` its Gram matrix in the
  coordinates `θ` (polarization), `qcVolume d` the Riemannian volume measure
  `√det(qcGram θ) dθ` on the full-rank density matrices (`rhoOfCoords θ` positive definite).
* `specVec ρ`: the eigenvalues of `ρ` (real parts of the roots of the characteristic polynomial,
  listed in increasing order).
-/

noncomputable section

namespace QChernoffMetric

open Matrix MeasureTheory
open scoped ComplexOrder

/-- The chart `{x ∈ ℝ^{d−1} | xᵢ ≥ 0, Σ xᵢ ≤ 1}` of the eigenvalue simplex. -/
def simplexChart (d : ℕ) : Set (Fin (d - 1) → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- `(x₁, …, x_{d−1}) ↦ (x₁, …, x_{d−1}, 1 − Σ xᵢ)`. -/
def lamOfChart {d : ℕ} (x : Fin (d - 1) → ℝ) : Fin d → ℝ :=
  fun i => if h : i.val < d - 1 then x ⟨i.val, h⟩ else 1 - ∑ k, x k

/-- Ordered pairs `i < j`. -/
def ltPairs (d : ℕ) : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 < p.2)

/-- `Πᵢ λᵢ^{−1/2} Π_{i<j} (√λᵢ − √λⱼ)²`. -/
def eigDensity {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  (∏ i, 1 / Real.sqrt (lam i)) *
    ∏ p ∈ ltPairs d, (Real.sqrt (lam p.1) - Real.sqrt (lam p.2)) ^ 2

/-- The normalization constant `C_d` (Eq. (59) at `r = 1`). -/
def Cd (d : ℕ) : ℝ := ∫ x in simplexChart d, eigDensity (lamOfChart x)

/-- The eigenvalue prior `P({λᵢ})` of Eq. (58), as a density on the simplex chart. -/
def priorP {d : ℕ} (lam : Fin d → ℝ) : ℝ := eigDensity lam / Cd d

/-- Index set of real coordinates of trace-one Hermitian `d × d` matrices. -/
abbrev HIdx (d : ℕ) := Fin (d - 1) ⊕ ({p : Fin d × Fin d // p.1 < p.2} × Fin 2)

/-- The trace-one Hermitian matrix with real coordinates `θ`. -/
def rhoOfCoords {d : ℕ} (θ : HIdx d → ℝ) : Mat d := fun i j =>
  if i = j then
    ((if h : i.val < d - 1 then θ (Sum.inl ⟨i.val, h⟩) else 1 - ∑ k, θ (Sum.inl k) : ℝ) : ℂ)
  else if h : i < j then
    ⟨θ (Sum.inr (⟨(i, j), h⟩, 0)), θ (Sum.inr (⟨(i, j), h⟩, 1))⟩
  else if h' : j < i then
    ⟨θ (Sum.inr (⟨(j, i), h'⟩, 0)), -θ (Sum.inr (⟨(j, i), h'⟩, 1))⟩
  else 0

/-- The traceless Hermitian matrix with coordinates `w` (linear part of `rhoOfCoords`). -/
def dRho {d : ℕ} (w : HIdx d → ℝ) : Mat d := rhoOfCoords w - rhoOfCoords 0

/-- The quantum Chernoff line element at `ρ` in the direction `X` (Eq. (40)), as a limit. -/
def qcMetric {d : ℕ} (ρ X : Mat d) : ℝ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) {0}ᶜ) (fun t : ℝ => (1 - Qchern ρ (ρ - (t : ℂ) • X)) / t ^ 2)

/-- Gram matrix of the quantum Chernoff metric in the coordinates `θ` (polarization). -/
def qcGram {d : ℕ} (θ : HIdx d → ℝ) : Matrix (HIdx d) (HIdx d) ℝ :=
  let q : (HIdx d → ℝ) → ℝ := fun w => qcMetric (rhoOfCoords θ) (dRho w)
  fun a b => (q (Pi.single a 1 + Pi.single b 1) - q (Pi.single a 1) - q (Pi.single b 1)) / 2

/-- Coordinates of the full-rank density matrices. -/
def fullRankCoords (d : ℕ) : Set (HIdx d → ℝ) := {θ | (rhoOfCoords θ).PosDef}

/-- Riemannian volume measure `√det g dθ` of the quantum Chernoff metric on the full-rank
density matrices, in the coordinates `θ`. -/
def qcVolume (d : ℕ) : Measure (HIdx d → ℝ) :=
  (volume.restrict (fullRankCoords d)).withDensity
    (fun θ => ENNReal.ofReal (Real.sqrt (qcGram θ).det))

/-- Eigenvalues of `ρ` in increasing order (real parts of the characteristic roots). -/
def specVec {d : ℕ} (ρ : Mat d) : Fin d → ℝ :=
  fun i => ((ρ.charpoly.roots.map Complex.re).sort (· ≤ ·)).getD i.val 0

/-- The coordinates of `V ρ(θ) V†` (inverse of `rhoOfCoords` on trace-one Hermitian matrices). -/
def coordsOf {d : ℕ} (ρ : Mat d) : HIdx d → ℝ
  | Sum.inl k => (ρ ⟨k.val, by omega⟩ ⟨k.val, by omega⟩).re
  | Sum.inr (p, 0) => (ρ p.1.1 p.1.2).re
  | Sum.inr (p, 1) => (ρ p.1.1 p.1.2).im

end QChernoffMetric


