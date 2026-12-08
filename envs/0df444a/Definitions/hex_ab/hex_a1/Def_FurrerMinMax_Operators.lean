-- Prove2me | Definitions.hex_ab.hex_a1.Def_FurrerMinMax_Operators
-- name    : FurrerMinMax_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:56.320813+00:00
-- url     : https://prove2.me/theorems/aba153d5-c0f5-572e-a935-bb9ade3605f6
-- title:
--   Operators on separable Hilbert spaces $\ell^2(\iota)$: tensor products, partial traces, trace norm, $\tau_1^+$, $\mathcal S$, $\mathcal S_{\le}$, operator convergence
-- statement:
--   Every separable Hilbert space is modelled as $\ell^2(\iota)$ for a finite or countably infinite index set $\iota$, with orthonormal basis $|i\rangle$; the tensor product $H_A\otimes H_B$ is $\ell^2(\alpha\times\beta)$ with $|a\rangle\otimes|b\rangle=|(a,b)\rangle$. Operators are the bounded operators $L(\ell^2(\iota))$ with the operator norm, the C*-algebra structure, the continuous functional calculus and the Loewner order ($S\le T$ iff $\langle\psi,(T-S)\psi\rangle\ge0$ for all $\psi$).
--
--   - $\langle i|T|j\rangle$ is the matrix of $T$. The operator with a given matrix (when it is the matrix of a bounded operator) is unique; tensor products, partial traces and regroupings are defined by their matrices:
--     $\langle (i,k)|S\otimes T|(i',k')\rangle=\langle i|S|i'\rangle\langle k|T|k'\rangle$, $\langle i|\operatorname{tr}_\kappa R|i'\rangle=\sum_k\langle(i,k)|R|(i',k)\rangle$, and similarly $\operatorname{tr}_\iota$.
--   - $x\otimes y$ is the vector with coordinates $x_iy_k$; $|\psi\rangle\langle\psi|$ the rank-one operator.
--   - $\sqrt T$ (functional calculus) and $|T|=\sqrt{T^\dagger T}$.
--   - The trace of a positive operator is $\sum_i\langle i|T|i\rangle\in[0,\infty]$; the trace of a trace-class operator is $\sum_i\langle i|T|i\rangle\in\mathbb C$; the trace norm is $\|T\|_1=\operatorname{tr}|T|\in[0,\infty]$.
--   - $\tau_1(H)=\{T:\|T\|_1<\infty\}$, $\tau_1^+(H)$ its positive elements, $\mathcal S(H)=\{\rho\in\tau_1^+:\operatorname{tr}\rho=1\}$ (density operators), $\mathcal S_\le(H)=\{\rho\in\tau_1^+:\operatorname{tr}\rho\le1\}$.
--   - $T_k\to S$ in the weak operator topology if $\langle\chi|T_k|\psi\rangle\to\langle\chi|S|\psi\rangle$ and in the strong operator topology if $T_k\psi\to S\psi$, for all $\chi,\psi$, as $k\to\infty$. $T_k\to S$ weak* in $\tau_1(H)=K(H)^*$ if $\operatorname{tr}(T_kK)\to\operatorname{tr}(SK)$ for every compact $K$.
--   - $\log_2:[0,\infty]\to[-\infty,+\infty]$ with $\log_20=-\infty$, $\log_2\infty=+\infty$, and $2^x:[-\infty,+\infty]\to[0,\infty]$ with $2^{-\infty}=0$, $2^{+\infty}=\infty$.
--
--   **Formalization Note** The page defines weak and strong operator convergence with "$\lim_{k\to0}$" (p. 3), a typo for $k\to\infty$ (the sequences are indexed by $k\in\mathbb N$; p. 4 says "as $k\to\infty$"); the definitions use $k\to\infty$. Operators given by their matrix use a choice of the (unique) bounded operator with that matrix; they are applied only to matrices of bounded operators (tensor products of bounded operators, partial traces of trace-class operators). Traces and trace norms take values in $[0,\infty]$, so a non-trace-class operator has infinite trace norm, never a junk $0$.
-- source:
--   F. Furrer, J. Åberg, R. Renner, Min- and Max-Entropy in Infinite Dimensions, arXiv:1004.1386v2, Sec. II A, p. 2; Sec. II B, p. 3; Appendix A, p. 13

import Mathlib

set_option autoImplicit false

open scoped ENNReal InnerProductSpace

/-!
# Operators on separable Hilbert spaces `ℓ²(ι)`

Operator layer of the mission *Min- and Max-Entropy in Infinite Dimensions* (F. Furrer, J. Åberg,
R. Renner, arXiv:1004.1386v2, Sec. II A, p. 2; Sec. II B, p. 3; Appendix A, p. 13).

**Model of a separable Hilbert space.** Every separable Hilbert space is unitarily equivalent to
`ℓ²(ι) = Hil ι` for a finite or countably infinite index type `ι` (its orthonormal basis
`|i⟩ = ket i`); theorems assume `[Countable ι]`, and finite `ι` (finite dimensions) is allowed.
The tensor product `H_A ⊗ H_B` is `ℓ²(α × β)` with `|a⟩ ⊗ |b⟩ = |(a, b)⟩`, and every regrouping of
factors is the corresponding regrouping of index types.

**Operators.** `Op ι = ℓ²(ι) →L[ℂ] ℓ²(ι)` is `L(H)` (bounded operators) with the operator norm,
its C*-algebra structure, the Loewner order `S ≤ T ↔ T − S` positive (Mathlib's `StarOrderedRing`
order: `0 ≤ T ↔ ⟨ψ, Tψ⟩ ≥ 0` for all `ψ`), and the continuous functional calculus (`sqrtOp`,
`absOp`). `entry T i j = ⟨i|T|j⟩` is the matrix of `T`.

* `ofEntries f` is the bounded operator whose matrix is `f`. A bounded operator is determined by its
  matrix, so there is at most one such operator; it is used only for matrices of bounded operators
  (tensor products of bounded operators, partial traces of trace-class operators, compressions),
  where it exists. `vecOf f` is the vector of `ℓ²(ι)` with coordinates `f` (used for `f ∈ ℓ²`).
* `kron S T = S ⊗ T` on `ℓ²(ι × κ)`: `⟨(i,k)|S ⊗ T|(i',k')⟩ = ⟨i|S|i'⟩⟨k|T|k'⟩`.
* `ptrR R = tr_κ R` and `ptrL R = tr_ι R` are the partial traces of `R` on `ℓ²(ι × κ)`
  (`⟨i|tr_κ R|i'⟩ = Σ_k ⟨(i,k)|R|(i',k)⟩`), meaningful for trace-class `R`.
* `trPos T = Σ_i ⟨i|T|i⟩ ∈ [0, ∞]` is the trace of a positive operator (`+∞` when it is not trace
  class); `tr T = Σ_i ⟨i|T|i⟩ ∈ ℂ` is the trace of a trace-class operator;
  `traceNorm T = ‖T‖₁ = tr |T| ∈ [0, ∞]`, `|T| = √(T†T)`.
* `IsTraceClass` (`τ₁(H)`: `‖T‖₁ < ∞`), `IsPosTC` (`τ₁⁺(H)`), `IsState` (`S(H)`: positive, trace
  class, trace one), `IsSubState` (`S_≤(H)`: positive, trace class, trace `≤ 1`).
* `ketbra ψ = |ψ⟩⟨ψ|`.
* `WOTTendsto`, `SOTTendsto`: convergence `k → ∞` in the weak / strong operator topology
  (p. 3; the page prints `lim_{k→0}`, a typo for `k → ∞`). `WeakStarTendsto`: weak* convergence in
  `τ₁(H) = K(H)*`, `tr(T_k K) → tr(T K)` for every compact `K` (Lemma 7, p. 13).
* `log2 : [0, ∞] → [−∞, +∞]` (`log2 0 = −∞`, `log2 ∞ = +∞`) and `exp2 : [−∞, +∞] → [0, ∞]`
  (`exp2 (−∞) = 0`, `exp2 (+∞) = ∞`) are the binary logarithm and `2^x` (p. 3: "log" is binary).
-/

noncomputable section

namespace FurrerMinMax

/-- The separable Hilbert space `ℓ²(ι)` (orthonormal basis indexed by `ι`). -/
abbrev Hil (ι : Type*) := lp (fun _ : ι => ℂ) 2

/-- Bounded operators `L(ℓ²(ι))`. -/
abbrev Op (ι : Type*) := Hil ι →L[ℂ] Hil ι

/-- The basis vector `|i⟩ ∈ ℓ²(ι)`. -/
def ket {ι : Type*} (i : ι) : Hil ι := by
  classical exact lp.single 2 i (1 : ℂ)

/-- The matrix entry `⟨i|T|j⟩`. -/
def entry {ι : Type*} (T : Op ι) (i j : ι) : ℂ := ⟪ket i, T (ket j)⟫_ℂ

/-- The bounded operator with matrix `f` (unique when it exists; used only for matrices of
bounded operators). -/
def ofEntries {ι : Type*} (f : ι → ι → ℂ) : Op ι :=
  Classical.epsilon (fun T : Op ι => ∀ i j, entry T i j = f i j)

/-- The vector of `ℓ²(ι)` with coordinates `f` (unique when it exists; used only for `f ∈ ℓ²`). -/
def vecOf {ι : Type*} (f : ι → ℂ) : Hil ι :=
  Classical.epsilon (fun v : Hil ι => ∀ i, (v : ι → ℂ) i = f i)

/-- Positive square root `√T` (continuous functional calculus). -/
def sqrtOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt T

/-- Absolute value `|T| = √(T†T)`. -/
def absOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt (star T * T)

/-- Tensor product `S ⊗ T` of bounded operators on `ℓ²(ι × κ)`. -/
def kron {ι κ : Type*} (S : Op ι) (T : Op κ) : Op (ι × κ) :=
  ofEntries fun p q => entry S p.1 q.1 * entry T p.2 q.2

/-- Tensor product vector `x ⊗ y ∈ ℓ²(ι × κ)`. -/
def tensorVec {ι κ : Type*} (x : Hil ι) (y : Hil κ) : Hil (ι × κ) :=
  vecOf fun p => (x : ι → ℂ) p.1 * (y : κ → ℂ) p.2

/-- Partial trace over the right factor: `⟨i|tr_κ R|i'⟩ = Σ_k ⟨(i,k)|R|(i',k)⟩`. -/
def ptrR {ι κ : Type*} (R : Op (ι × κ)) : Op ι :=
  ofEntries fun i i' => ∑' k, entry R (i, k) (i', k)

/-- Partial trace over the left factor: `⟨k|tr_ι R|k'⟩ = Σ_i ⟨(i,k)|R|(i,k')⟩`. -/
def ptrL {ι κ : Type*} (R : Op (ι × κ)) : Op κ :=
  ofEntries fun k k' => ∑' i, entry R (i, k) (i, k')

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def ketbra {ι : Type*} (ψ : Hil ι) : Op ι := InnerProductSpace.rankOne ℂ ψ ψ

/-- Trace `Σ_i ⟨i|T|i⟩ ∈ ℂ` (of a trace-class operator). -/
def tr {ι : Type*} (T : Op ι) : ℂ := ∑' i, entry T i i

/-- Trace of a positive operator, `Σ_i ⟨i|T|i⟩ ∈ [0, ∞]` (`= ∞` iff `T` is not trace class). -/
def trPos {ι : Type*} (T : Op ι) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (entry T i i).re

/-- Trace norm `‖T‖₁ = tr |T| ∈ [0, ∞]`. -/
def traceNorm {ι : Type*} (T : Op ι) : ℝ≥0∞ := trPos (absOp T)

/-- `T ∈ τ₁(H)`: trace class, `‖T‖₁ < ∞`. -/
def IsTraceClass {ι : Type*} (T : Op ι) : Prop := traceNorm T < ⊤

/-- `T ∈ τ₁⁺(H)`: positive trace-class operator (non-normalized density operator). -/
def IsPosTC {ι : Type*} (T : Op ι) : Prop := 0 ≤ T ∧ IsTraceClass T

/-- `ρ ∈ S(H)`: density operator (normal state), positive trace class with `‖ρ‖₁ = tr ρ = 1`. -/
def IsState {ι : Type*} (ρ : Op ι) : Prop := IsPosTC ρ ∧ trPos ρ = 1

/-- `ρ ∈ S_≤(H)`: positive trace class with `‖ρ‖₁ = tr ρ ≤ 1` (Sec. V, p. 9). -/
def IsSubState {ι : Type*} (ρ : Op ι) : Prop := IsPosTC ρ ∧ trPos ρ ≤ 1

/-- Convergence `T k → S` (`k → ∞`) in the weak operator topology: `⟨χ|T_k|ψ⟩ → ⟨χ|S|ψ⟩`. -/
def WOTTendsto {ι : Type*} (T : ℕ → Op ι) (S : Op ι) : Prop :=
  ∀ χ ψ : Hil ι, Filter.Tendsto (fun k => ⟪χ, T k ψ⟫_ℂ) Filter.atTop (nhds ⟪χ, S ψ⟫_ℂ)

/-- Convergence `T k → S` (`k → ∞`) in the strong operator topology: `‖(S − T_k)ψ‖ → 0`. -/
def SOTTendsto {ι : Type*} (T : ℕ → Op ι) (S : Op ι) : Prop :=
  ∀ ψ : Hil ι, Filter.Tendsto (fun k => T k ψ) Filter.atTop (nhds (S ψ))

/-- Weak* convergence in `τ₁(H) = K(H)*`: `tr(T_k K) → tr(S K)` for every compact `K`. -/
def WeakStarTendsto {ι : Type*} (T : ℕ → Op ι) (S : Op ι) : Prop :=
  ∀ K : Op ι, IsCompactOperator K →
    Filter.Tendsto (fun k => tr (T k * K)) Filter.atTop (nhds (tr (S * K)))

/-- Binary logarithm on `[0, ∞]` with values in `[−∞, +∞]` (`log2 0 = −∞`, `log2 ∞ = +∞`). -/
def log2 (x : ℝ≥0∞) : EReal := ENNReal.log x * (((Real.log 2)⁻¹ : ℝ) : EReal)

/-- `2^x` on `[−∞, +∞]` with values in `[0, ∞]` (`2^{−∞} = 0`, `2^{+∞} = ∞`). -/
def exp2 (x : EReal) : ℝ≥0∞ := EReal.exp (x * ((Real.log 2 : ℝ) : EReal))

end FurrerMinMax


