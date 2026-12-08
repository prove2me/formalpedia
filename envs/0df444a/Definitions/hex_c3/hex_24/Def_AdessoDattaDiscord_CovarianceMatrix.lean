-- Prove2me | Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
-- name    : AdessoDattaDiscord_CovarianceMatrix
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:37:57.087343+00:00
-- url     : https://prove2.me/theorems/c324bace-5bbc-527d-a25c-f5ac9d740f5e
-- title:
--   Covariance matrices, symplectic spectra, standard form (2) and the two-mode invariants $A,B,C,D,\nu_\pm,\tilde\nu_-$
-- statement:
--   Phase space of $n$ modes is indexed by $(j,q)$, $j<n$, $q\in\{x,p\}$, in the order $\hat R=(\hat x_1,\hat p_1,\dots,\hat x_n,\hat p_n)$; a covariance matrix (CM) $\sigma$ has entries $\sigma_{ij}=\mathrm{Tr}[\varrho\{\hat R_i,\hat R_j\}_+]$, so the vacuum CM is $\mathbb 1$. With $\Omega=\begin{pmatrix}0&1\\-1&0\end{pmatrix}^{\oplus n}$:
--
--   1. $\sigma$ is **physical** if it is real symmetric and $\sigma+i\Omega\ge0$.
--   2. $\sigma$ has **symplectic spectrum** $(\nu_1,\dots,\nu_n)$ if $\sigma=S\,(\oplus_j\nu_j\mathbb 1_2)\,S^T$ for a symplectic $S$ ($S\Omega S^T=\Omega$); $\sigma$ is **pure** if it is physical with all $\nu_j=1$.
--   3. $\mathrm{block}(\sigma,i,j)$ is the $2\times2$ block of modes $i,j$; the reduction to modes $e_0,e_1,\dots$ is the principal submatrix.
--   4. **Standard form** (2): $\mathrm{std}(a,b,c,d)$ has $\alpha=a\mathbb 1$, $\beta=b\mathbb 1$, $\gamma=\mathrm{diag}(c,d)$.
--   5. For two modes, $A=\det\alpha$, $B=\det\beta$, $C=\det\gamma$, $D=\det\sigma$, $\Delta=A+B+2C$, $2\nu_\pm^2=\Delta\pm\sqrt{\Delta^2-4D}$, and $\tilde\nu_-$ is $\nu_-$ with $C\mapsto-C$.
--   6. A two-mode CM is **entangled** iff $\tilde\nu_-<1$ and **separable** iff $\tilde\nu_-\ge1$.
--   7. $\mathrm{swapModes}\,\sigma$ exchanges modes $A$ and $B$; $\mathrm{symOfCoords}\,v$ is the symmetric matrix with entries $v\{p,q\}$ (chart of the symmetric matrices by their upper triangle).
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Eq. (2) and the symplectic invariants, p. 2; p. 4 (symplectic spectra, purifications)

import Mathlib

/-!
# Covariance matrices of bosonic modes, two-mode invariants and the standard form

Adesso, Datta, *Quantum versus classical correlations in Gaussian states*, arXiv:1003.4979v2,
p. 2 (Eq. (2) and the symplectic invariants), p. 4 (multimode CMs, symplectic spectra, purity).

* `Idx n = Fin n × Fin 2`: phase-space index of `n` modes, `(j, 0) = x̂_j`, `(j, 1) = p̂_j`, so the
  lexicographic order is `R̂ = (x̂_A, p̂_A, x̂_B, p̂_B, …)`.
* `CM n`: real `2n × 2n` matrices on this index; `σ_ij = Tr[ϱ{R̂_i, R̂_j}_+]`, so the vacuum CM is
  the identity `𝟙` (not `𝟙/2`).
* `Omega n = (0 1; −1 0)^{⊕n}`, `[R̂_i, R̂_j] = iΩ_ij`.
* `IsPhysical σ`: `σ` symmetric and `σ + iΩ ≥ 0` (complex Hermitian PSD).
* `block σ i j`: the `2 × 2` block of modes `i, j`; `marginal σ e`: the CM of the modes `e 0, e 1, …`
  (principal submatrix; reduction to a subset of modes, and mode relabelling).
* `HasSymplecticSpectrum σ ν`: Williamson form `σ = S (⊕ⱼ νⱼ 𝟙₂) Sᵀ` with `S Ω Sᵀ = Ω`.
  `IsPure σ`: physical with all symplectic eigenvalues `1`.
* `std a b c d`: the standard form (2), `α = a𝟙`, `β = b𝟙`, `γ = diag(c, d)`.
* `invA … invD`: `A = det α`, `B = det β`, `C = det γ`, `D = det σ`; `nuMinus`, `nuPlus` with
  `2ν±² = Δ ± √(Δ² − 4D)`, `Δ = A + B + 2C`; `nuTildeMinus` the same with `C ↦ −C`.
* `IsEntangled σ :⇔ ν̃₋ < 1`, `IsSeparable σ :⇔ ν̃₋ ≥ 1` (p. 2).
* `swapModes σ`: the CM with the roles of `A` and `B` exchanged.
* `symOfCoords v`: the symmetric matrix with upper-triangle coordinates `v : Sym2 (Idx n) → ℝ`
  (chart of the space of real symmetric CMs, used for Lebesgue measure).
-/

noncomputable section

namespace AdessoDattaDiscord

open Matrix
open scoped ComplexOrder

/-- Phase-space index of `n` modes: `(j, 0) = x̂_j`, `(j, 1) = p̂_j`. -/
abbrev Idx (n : ℕ) := Fin n × Fin 2

/-- Real `2n × 2n` matrices on the phase space of `n` modes (covariance matrices, symplectic maps). -/
abbrev CM (n : ℕ) := Matrix (Idx n) (Idx n) ℝ

/-- One-mode (`2 × 2`) matrices. -/
abbrev CM1 := Matrix (Fin 2) (Fin 2) ℝ

/-- The one-mode symplectic matrix `(0 1; −1 0)`. -/
def J2 : CM1 := !![0, 1; -1, 0]

/-- `Ω = (0 1; −1 0)^{⊕n}`. -/
def Omega (n : ℕ) : CM n := fun p q => if p.1 = q.1 then J2 p.2 q.2 else 0

/-- Complexification of a real matrix. -/
def cplx {ι : Type} (M : Matrix ι ι ℝ) : Matrix ι ι ℂ := M.map (fun x => (x : ℂ))

/-- Physical (bona fide) covariance matrix: symmetric with `σ + iΩ ≥ 0`. -/
def IsPhysical {n : ℕ} (σ : CM n) : Prop :=
  σ.IsSymm ∧ (cplx σ + Complex.I • cplx (Omega n)).PosSemidef

/-- The `2 × 2` block of modes `i` (rows) and `j` (columns). -/
def block {n : ℕ} (σ : CM n) (i j : Fin n) : CM1 := fun a b => σ (i, a) (j, b)

/-- The CM of the modes `e 0, …, e (m − 1)` (principal submatrix; reduced state of these modes). -/
def marginal {n m : ℕ} (σ : CM n) (e : Fin m → Fin n) : CM m :=
  fun p q => σ (e p.1, p.2) (e q.1, q.2)

/-- Symplectic matrices: `S Ω Sᵀ = Ω`. -/
def IsSymplectic {n : ℕ} (S : CM n) : Prop := S * Omega n * Sᵀ = Omega n

/-- `⊕ⱼ νⱼ 𝟙₂`. -/
def williamsonDiag {n : ℕ} (ν : Fin n → ℝ) : CM n := Matrix.diagonal (fun p => ν p.1)

/-- `ν` is the symplectic spectrum of `σ` (Williamson normal form `σ = S (⊕ⱼ νⱼ 𝟙₂) Sᵀ`). -/
def HasSymplecticSpectrum {n : ℕ} (σ : CM n) (ν : Fin n → ℝ) : Prop :=
  ∃ S : CM n, IsSymplectic S ∧ σ = S * williamsonDiag ν * Sᵀ

/-- Pure Gaussian CM: physical with every symplectic eigenvalue equal to `1`. -/
def IsPure {n : ℕ} (σ : CM n) : Prop := IsPhysical σ ∧ HasSymplecticSpectrum σ (fun _ => 1)

/-- The standard form (2): `α = a𝟙`, `β = b𝟙`, `γ = diag(c, d)`. -/
def std (a b c d : ℝ) : CM 2 := fun p q =>
  if p.2 = q.2 then
    (if p.1 = q.1 then (if p.1 = 0 then a else b) else (if p.2 = 0 then c else d))
  else 0

/-- `A = det α`. -/
def invA (σ : CM 2) : ℝ := (block σ 0 0).det
/-- `B = det β`. -/
def invB (σ : CM 2) : ℝ := (block σ 1 1).det
/-- `C = det γ`. -/
def invC (σ : CM 2) : ℝ := (block σ 0 1).det
/-- `D = det σ`. -/
def invD (σ : CM 2) : ℝ := σ.det

/-- `Δ = A + B + 2C`. -/
def sympDelta (σ : CM 2) : ℝ := invA σ + invB σ + 2 * invC σ

/-- `ν₋`, `2ν₋² = Δ − √(Δ² − 4D)`. -/
def nuMinus (σ : CM 2) : ℝ :=
  Real.sqrt ((sympDelta σ - Real.sqrt (sympDelta σ ^ 2 - 4 * invD σ)) / 2)

/-- `ν₊`, `2ν₊² = Δ + √(Δ² − 4D)`. -/
def nuPlus (σ : CM 2) : ℝ :=
  Real.sqrt ((sympDelta σ + Real.sqrt (sympDelta σ ^ 2 - 4 * invD σ)) / 2)

/-- `ν̃₋`: `ν₋` with `C` replaced by `−C` (partial transposition). -/
def nuTildeMinus (σ : CM 2) : ℝ :=
  Real.sqrt (((invA σ + invB σ - 2 * invC σ) -
    Real.sqrt ((invA σ + invB σ - 2 * invC σ) ^ 2 - 4 * invD σ)) / 2)

/-- Entangled two-mode CM (p. 2): `ν̃₋ < 1`. -/
def IsEntangled (σ : CM 2) : Prop := nuTildeMinus σ < 1

/-- Separable two-mode CM (p. 2): `ν̃₋ ≥ 1`. -/
def IsSeparable (σ : CM 2) : Prop := 1 ≤ nuTildeMinus σ

/-- The CM with modes `A` and `B` exchanged. -/
def swapModes (σ : CM 2) : CM 2 := marginal σ ![1, 0]

/-- The symmetric matrix with coordinates `v`, `σ_pq = v {p, q}`. -/
def symOfCoords {n : ℕ} (v : Sym2 (Idx n) → ℝ) : CM n := fun p q => v s(p, q)

end AdessoDattaDiscord


