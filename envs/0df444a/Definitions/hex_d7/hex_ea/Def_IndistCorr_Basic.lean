-- Prove2me | Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
-- name    : IndistCorr_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:05.137804+00:00
-- url     : https://prove2.me/theorems/d7ea46b3-20c1-5692-9f39-af6e4f341ffd
-- title:
--   Levi-Civita symbol, density matrices, dualisation pairing, concurrence, convex roof (33), Wootters value
-- statement:
--   Basic objects used throughout (Sections 3.2-3.3, pp. 10-16).
--
--   - $\varepsilon_{i_1\dots i_m}$ (`levi`): the totally antisymmetric unit tensor on $n$ labels — the sign of $(i_1,\dots,i_m)$ as a permutation when $m=n$ and the indices are distinct, and $0$ otherwise (repeated index, or a number of indices different from the number of labels). Labels are $0,\dots,n-1$ for the paper's $1,\dots,n$.
--   - Unit vectors, the projector $|x\rangle\langle x|$, density matrices ($\rho\ge0$, $\operatorname{tr}\rho=1$).
--   - For an antiunitary dualisation $D=MK$ ($K$ = complex conjugation in the fixed basis, $Dx=M\bar x$): the pairing $\langle Dx|y\rangle$, the **concurrence** $C(|x\rangle)=|\langle\tilde x|x\rangle|$, and the dualised density matrix $\tilde\rho=D\rho D^{-1}=M\bar\rho M^{-1}$.
--   - The **convex roof** (33): $C(\rho)=\inf\sum_ip_iC(|\varphi_i\rangle)$ over all finite decompositions $\rho=\sum_ip_i|\varphi_i\rangle\langle\varphi_i|$ into normalized, not necessarily orthogonal vectors with $p_i>0$, $\sum_ip_i=1$.
--   - `woottersLambdas A`: the square roots of the eigenvalues of $A$ (roots of the characteristic polynomial, with multiplicity); `woottersValue`: $\max\{0,\lambda_1-\lambda_2-\dots-\lambda_d\}$ for $\lambda_1\ge\dots\ge\lambda_d$.
--
--   **Formalization Note** The infimum is a real `sInf`; for a density matrix the set is nonempty (spectral decomposition) and bounded below by $0$. Square roots are taken of the real parts of the eigenvalues, which for $A=\rho\tilde\rho$ are real and non-negative (p. 16).
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Sections 3.2-3.3, pp. 10-16, Eqs. (15)-(16), (33)-(34)

import Mathlib

/-!
# Basic objects: Levi-Civita symbol, pure and mixed states, convex roof, Wootters' value

K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, *Quantum Correlations in Systems of
Indistinguishable Particles*, arXiv:quant-ph/0203060v1, Sections 3.2-3.3 (pp. 10-16) and the
ε-tensor of Sections 3-4.

* `levi f` — the totally antisymmetric unit tensor `ε_{f(0) … f(m-1)}` on `n` labels: the sign of
  `f` as a permutation when `m = n` and `f` is bijective, `0` otherwise (in particular `0` when an
  index repeats, and `0` when the number of indices differs from the number of labels).
  Labels are `0, …, n-1` (the paper's `1, …, n`).
* `IsUnitVec`, `proj ψ = |ψ⟩⟨ψ|`, `IsDensity` (positive semidefinite, trace one).
* `dualPairing M x y = ⟨D x | y⟩` for an antiunitary `D = M K` (`K` = complex conjugation in the
  fixed basis), `concurrence M x = |⟨D x|x⟩|` (the paper's `C(|ψ⟩) = |⟨ψ̃|ψ⟩|`).
* `dualConj M ρ = D ρ D⁻¹ = M ρ̄ M⁻¹` (the dualised density matrix `ρ̃`).
* `convexRoof conc ρ` — the infimum (33) of `Σ pᵢ conc(φᵢ)` over all finite decompositions
  `ρ = Σ pᵢ |φᵢ⟩⟨φᵢ|` into normalized (not necessarily orthogonal) vectors with positive weights.
* `woottersLambdas A` — the square roots of the eigenvalues (roots of the characteristic
  polynomial, with multiplicity) of `A`; `woottersValue` — `max{0, λ₁ − λ₂ − … − λ_d}` with the
  `λᵢ` in descending order.
-/

noncomputable section

namespace IndistCorr

open Matrix
open scoped ComplexOrder

/-- The Levi-Civita symbol `ε_{f(0) … f(m-1)}` with `n` labels: the sign of `f` as a permutation of
`Fin n` when `m = n` and `f` is a bijection; `0` otherwise. -/
def levi {m n : ℕ} (f : Fin m → Fin n) : ℤ :=
  if h : m = n then
    if hf : Function.Bijective (fun i : Fin n => f (Fin.cast h.symm i)) then
      ((Equiv.Perm.sign (Equiv.ofBijective _ hf) : ℤˣ) : ℤ)
    else 0
  else 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unit vector: `Σᵢ |xᵢ|² = 1`. -/
def IsUnitVec (x : ι → ℂ) : Prop := ∑ i, ‖x i‖ ^ 2 = 1

/-- The (unnormalized) projector `|x⟩⟨x|`. -/
def proj (x : ι → ℂ) : Matrix ι ι ℂ := vecMulVec x (star x)

/-- A density matrix: positive semidefinite with trace one. -/
def IsDensity (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- `⟨D x | y⟩` for the antiunitary dualisation `D = M K`, where `K` is complex conjugation in the
fixed basis: `D x = M x̄`. -/
def dualPairing (M : Matrix ι ι ℂ) (x y : ι → ℂ) : ℂ := star (M *ᵥ star x) ⬝ᵥ y

/-- The concurrence `C(|x⟩) = |⟨x̃|x⟩|` with `|x̃⟩ = D|x⟩`, `D = M K`. -/
def concurrence (M : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := ‖dualPairing M x x‖

/-- The dualised density matrix `ρ̃ = D ρ D⁻¹ = M ρ̄ M⁻¹` for `D = M K`. -/
def dualConj (M ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ := M * ρ.map (starRingEnd ℂ) * M⁻¹

/-- The convex roof (33): the infimum of `Σᵢ pᵢ conc(φᵢ)` over all finite decompositions
`ρ = Σᵢ pᵢ |φᵢ⟩⟨φᵢ|` with `pᵢ > 0`, `Σ pᵢ = 1` and normalized `φᵢ`. -/
def convexRoof (conc : (ι → ℂ) → ℝ) (ρ : Matrix ι ι ℂ) : ℝ :=
  sInf {s : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → ι → ℂ),
    (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsUnitVec (φ i)) ∧
    ρ = ∑ i, (p i : ℂ) • proj (φ i) ∧ s = ∑ i, p i * conc (φ i)}

/-- The square roots of the eigenvalues of `A` (the roots of its characteristic polynomial, with
multiplicity; for `A = ρρ̃` they are real and non-negative). -/
def woottersLambdas (A : Matrix ι ι ℂ) : Multiset ℝ :=
  A.charpoly.roots.map (fun z => Real.sqrt z.re)

/-- `max{0, λ₁ − λ₂ − … − λ_d}` for the elements `λ₁ ≥ λ₂ ≥ … ≥ λ_d` of a finite multiset. -/
def woottersValue (m : Multiset ℝ) : ℝ :=
  let l := m.sort (· ≥ ·)
  max 0 (l.headD 0 - l.tail.sum)

end IndistCorr


