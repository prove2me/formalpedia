-- Prove2me | Definitions.hex_5a.hex_2f.Def_TeleMetrology_Operators
-- name    : TeleMetrology_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:26:48.019856+00:00
-- url     : https://prove2.me/theorems/5a2f883f-ed6a-5eed-9ee7-2a8ea32c20c8
-- title:
--   Operators on $\ell^2(\iota)$: products, traces, spectral functions, trace norm, density operators, root fidelity, trace distance, quantum Chernoff bound, relative entropy in bits, tensor powers
-- statement:
--   Operators on the Hilbert space with orthonormal basis $|i\rangle$, $i\in\iota$ ($\iota$ finite or countably infinite, e.g. a Fock basis) are matrices $A_{ij}=\langle i|A|j\rangle$; infinite sums are $\sum'$ (they converge absolutely for the trace-class and bounded operators where they are used).
--
--   * $AB$ with $(AB)_{ij}=\sum_kA_{ik}B_{kj}$; $\operatorname{Tr}A=\sum_iA_{ii}$. A **unitary** has orthonormal columns and rows. An **eigen-decomposition** $\rho=U\operatorname{diag}(\lambda)U^\dagger$ has $U$ unitary.
--   * Spectral functions $f(\rho)=U\operatorname{diag}(f\circ\lambda)U^\dagger$ (for a chosen eigen-decomposition; independent of the choice): $\sqrt\rho$ and $\rho^s$ ($0^s=0$ for $s>0$).
--   * **Trace norm** $\|A\|_1\in[0,\infty]$: the supremum of the trace norms of the finite compressions $P_sAP_s$; for trace-class $A$ it is $\operatorname{Tr}|A|$.
--   * **Density operator**: every finite compression positive semidefinite and $\operatorname{Tr}\rho=1$.
--   * **Root (Bures) fidelity** $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1=\operatorname{Tr}\sqrt{\sqrt\sigma\rho\sqrt\sigma}$ (footnote 50); **trace distance** $D(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1$ (Eq. (43)).
--   * **Quantum Chernoff bound** $Q(\rho,\sigma)=\inf_{s\in(0,1)}\operatorname{Tr}(\rho^s\sigma^{1-s})$ (Eq. (105), restricted to the open interval as on PDF 19, where $Q_s=1$ at $s=0,1$).
--   * **Relative entropy in bits** $S(\rho\|\sigma)=\operatorname{Tr}[\rho(\log_2\rho-\log_2\sigma)]\in[0,\infty]$ (Eq. (101)), $+\infty$ when $\operatorname{supp}\rho\not\subseteq\operatorname{supp}\sigma$, computed by Lindblad's formula $\sum_{j,k}|\langle e_j|f_k\rangle|^2(\lambda_j\ln\lambda_j-\lambda_j\ln\mu_k+\mu_k-\lambda_j)/\ln2$ from eigen-decompositions of $\rho$ and $\sigma$.
--   * **Tensor power** $(\rho^{\otimes n})_{x,y}=\prod_i\rho_{x_i,y_i}$ on $\iota^n$.
--
--   **Formalization Note** One set of definitions serves the finite-dimensional and the bosonic statements. The Chernoff infimum over $(0,1)$ equals the paper's infimum over $[0,1]$ with its border convention $Q_0=Q_1=1$, since $Q_s\le1$.
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, footnote 50, p. 5; Eq. (43), p. 10; Eqs. (101), (105), pp. 16-17; PDF 19

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

open scoped ENNReal ComplexOrder

/-!
# Operators on `ℓ²(ι)`: products, traces, spectral functions, trace norm, states, divergences

S. Pirandola and C. Lupo, *Ultimate Precision of Adaptive Noise Estimation*, arXiv:1609.02160v3:
fidelity (footnote 50, p. 5; Eq. (1), p. 2), trace distance (Eq. (43), p. 10), quantum Chernoff
bound (Eq. (105), p. 17; the open interval of PDF 19), relative entropy in bits (Eq. (101), p. 16),
tensor powers `ρ^{⊗n}` (Eq. (6), p. 2).

An operator on the Hilbert space with orthonormal basis `|i⟩`, `i : ι` (`ι` finite, e.g.
`Fin d`, or countably infinite, e.g. a Fock basis), is given by its matrix `A i j = ⟨i|A|j⟩`.
Sums over an infinite index are `tsum`s; for the trace-class and bounded operators where they are
used the sums converge absolutely. For finite `ι` every notion below is the usual one.

* `opMul A B = AB` (`(AB)_{ij} = ∑_k A_{ik} B_{kj}`), `opTrace A = ∑_i A_{ii}`.
* `IsUnitaryOp U`: orthonormal columns and orthonormal rows (`U†U = UU† = I`).
* `IsEigenDecomp ρ U λ`: `ρ = U diag(λ) U†` with `U` unitary, i.e. the columns of `U` are an
  orthonormal eigenbasis of `ρ` with eigenvalues `λ` (every positive trace-class operator has one).
* `opFun f ρ = U diag(f ∘ λ) U†` for a chosen eigen-decomposition (independent of the choice);
  `opSqrt ρ = √ρ`, `opRpow s ρ = ρ^s` (`0^s = 0` for `s > 0`).
* `opTraceNorm A = ‖A‖₁ ∈ [0, ∞]`: the supremum of the trace norms of the finite compressions
  `P_s A P_s` (`s` a finite set of basis indices); for a trace-class operator this is its trace
  norm, for finite `ι` it is the trace norm of `A`.
* `IsDensityOp ρ`: a density operator: every finite compression is positive semidefinite and the
  diagonal sums to `1` (`ρ ≥ 0`, `Tr ρ = 1`).
* `fidOp ρ σ = ‖√ρ √σ‖₁ = Tr √(√σ ρ √σ)`, the Bures (root) fidelity (footnote 50: "the
  square-root of the Uhlmann's fidelity").
* `traceDistOp ρ σ = ½‖ρ − σ‖₁` (Eq. (43)).
* `qcbOp ρ σ = inf_{s ∈ (0,1)} Tr(ρ^s σ^{1−s})` (Eq. (105); PDF 19: "the infimum in QCB
  `Q := inf_s Q_s` can always be restricted to the open interval `s ∈ (0, 1)`", `Q_s = 1` at
  `s = 0, 1`).
* `relEntOp ρ σ = S(ρ‖σ) = Tr[ρ(log₂ ρ − log₂ σ)] ∈ [0, ∞]` (Eq. (101)), `+∞` when the support
  of `ρ` is not contained in that of `σ`. It is computed with Lindblad's formula
  `∑_{j,k} |⟨e_j|f_k⟩|² (λ_j ln λ_j − λ_j ln μ_k + μ_k − λ_j) / ln 2` from eigen-decompositions
  `ρ = ∑ λ_j |e_j⟩⟨e_j|`, `σ = ∑ μ_k |f_k⟩⟨f_k|` (every term is `≥ 0`; a term with `λ_j > 0`,
  `μ_k = 0` and nonzero overlap is `+∞`; for density operators the correction terms
  `μ_k − λ_j` sum to `Tr σ − Tr ρ = 0`).
* `tensorPow ρ n = ρ^{⊗n}` on `ι^n` (`Fin n → ι`).
-/

noncomputable section

namespace TeleMetrology

attribute [local instance] Classical.propDecidable

open Matrix

/-- Product of (possibly infinite) matrices: `(AB)_{ij} = ∑_k A_{ik} B_{kj}`. -/
def opMul {ι κ μ : Type} (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) : Matrix ι μ ℂ :=
  fun i j => ∑' k, A i k * B k j

/-- Trace `Tr A = ∑_i A_{ii}`. -/
def opTrace {ι : Type} (A : Matrix ι ι ℂ) : ℂ :=
  ∑' i, A i i

/-- A unitary operator: orthonormal columns (`U†U = I`) and orthonormal rows (`UU† = I`). -/
def IsUnitaryOp {ι : Type} [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  (∀ a b : ι, HasSum (fun i => star (U i a) * U i b) (if a = b then 1 else 0)) ∧
  (∀ i j : ι, HasSum (fun a => U i a * star (U j a)) (if i = j then 1 else 0))

/-- `ρ = U diag(λ) U†` with `U` unitary: the columns of `U` form an orthonormal eigenbasis of `ρ`
with eigenvalues `λ`. -/
def IsEigenDecomp {ι : Type} [DecidableEq ι] (ρ U : Matrix ι ι ℂ) (lam : ι → ℝ) : Prop :=
  IsUnitaryOp U ∧ ∀ a b : ι, HasSum (fun k => U a k * (lam k : ℂ) * star (U b k)) (ρ a b)

/-- Spectral function `f(ρ) = U diag(f ∘ λ) U†` for an eigen-decomposition of `ρ` (chosen; the
result does not depend on the choice). `0` if `ρ` has no eigen-decomposition. -/
def opFun {ι : Type} [DecidableEq ι] (f : ℝ → ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if h : ∃ p : Matrix ι ι ℂ × (ι → ℝ), IsEigenDecomp ρ p.1 p.2 then
    fun a b => ∑' k, h.choose.1 a k * (f (h.choose.2 k) : ℂ) * star (h.choose.1 b k)
  else 0

/-- Square root `√ρ` of a positive operator. -/
def opSqrt {ι : Type} [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  opFun Real.sqrt ρ

/-- Power `ρ^s` of a positive operator (`Real.rpow`; `0^s = 0` for `s > 0`). -/
def opRpow {ι : Type} [DecidableEq ι] (s : ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  opFun (fun x => x ^ s) ρ

/-- Trace norm `‖A‖₁ ∈ [0, ∞]`: supremum of the trace norms of the finite compressions
`P_s A P_s`. Unhalved. -/
def opTraceNorm {ι : Type} [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨆ s : Finset ι,
    ENNReal.ofReal (WildeQIT.traceNorm (A.submatrix (fun i : s => i.val) (fun i : s => i.val)))

/-- A density operator: every finite compression is positive semidefinite and `Tr ρ = 1`
(the diagonal sums to `1`). -/
def IsDensityOp {ι : Type} (ρ : Matrix ι ι ℂ) : Prop :=
  (∀ s : Finset ι,
    (ρ.submatrix (fun i : s => i.val) (fun i : s => i.val)).PosSemidef) ∧
  HasSum (fun i => ρ i i) 1

/-- Bures (root) fidelity `F(ρ, σ) = ‖√ρ √σ‖₁ = Tr √(√σ ρ √σ)` (footnote 50). -/
def fidOp {ι : Type} [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (opTraceNorm (opMul (opSqrt ρ) (opSqrt σ))).toReal

/-- Trace distance `D(ρ, σ) = ½‖ρ − σ‖₁` (Eq. (43)). -/
def traceDistOp {ι : Type} [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (opTraceNorm (ρ - σ)).toReal / 2

/-- Quantum Chernoff bound `Q(ρ, σ) = inf_{s ∈ (0,1)} Tr(ρ^s σ^{1−s})` (Eq. (105), the open
interval of PDF 19). -/
def qcbOp {ι : Type} [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  ⨅ s : Set.Ioo (0 : ℝ) 1, (opTrace (opMul (opRpow (s : ℝ) ρ) (opRpow (1 - (s : ℝ)) σ))).re

/-- The term `λ ln λ − λ ln μ + μ − λ ≥ 0` of Lindblad's formula, `+∞` for `λ > 0 = μ`. -/
def lindbladTerm (x y : ℝ) : ℝ≥0∞ :=
  if 0 < x ∧ y = 0 then ⊤ else ENNReal.ofReal (x * Real.log x - x * Real.log y + y - x)

/-- Quantum relative entropy in bits `S(ρ‖σ) = Tr[ρ(log₂ ρ − log₂ σ)] ∈ [0, ∞]` (Eq. (101)),
by Lindblad's formula over eigen-decompositions `ρ = U diag(λ) U†`, `σ = W diag(μ) W†`;
`+∞` if a decomposition is missing. -/
def relEntOp {ι : Type} [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ≥0∞ :=
  if h : (∃ p : Matrix ι ι ℂ × (ι → ℝ), IsEigenDecomp ρ p.1 p.2) ∧
      (∃ q : Matrix ι ι ℂ × (ι → ℝ), IsEigenDecomp σ q.1 q.2) then
    (∑' jk : ι × ι,
        ENNReal.ofReal (‖∑' a, star (h.1.choose.1 a jk.1) * h.2.choose.1 a jk.2‖ ^ 2) *
          lindbladTerm (h.1.choose.2 jk.1) (h.2.choose.2 jk.2)) / ENNReal.ofReal (Real.log 2)
  else ⊤

/-- Tensor power `ρ^{⊗n}` on `ι^n`: `(ρ^{⊗n})_{x,y} = ∏_i ρ_{x_i, y_i}`. -/
def tensorPow {ι : Type} (ρ : Matrix ι ι ℂ) (n : ℕ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  fun x y => ∏ i, ρ (x i) (y i)

end TeleMetrology


