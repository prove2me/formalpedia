-- Prove2me | Definitions.hex_a8.hex_bc.Def_MultiQHT_Divergences
-- name    : MultiQHT_Divergences
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:03:03.889122+00:00
-- url     : https://prove2.me/theorems/a8bc952e-cf4c-5929-8943-d327dbd69e6f
-- title:
--   Chernoff distances (3)–(4), Petz Rényi divergence (22), relative entropy (23), tilted variance (93)–(94), Cramér conditions (91), error exponent (125), product distributions
-- statement:
--   Natural logarithms throughout; values that can be infinite are in $\overline{\mathbb R}$ or $[0,\infty]$.
--
--   1. **Rényi trace.** $\operatorname{Tr}[A^\alpha B^{1-\alpha}]$ with $A^0$ the support projection (12).
--   2. **Chernoff distances (3), (4).** $C(\rho,\sigma)=\sup_{\alpha\in(0,1)}-\log\operatorname{Tr}[\rho^\alpha\sigma^{1-\alpha}]\in[0,+\infty]$, with $-\log 0=+\infty$, and $C(\rho_1,\dots,\rho_M)=\min_{i\ne j}C(\rho_i,\rho_j)$.
--   3. **Petz Rényi divergence (22).** $D_\alpha(A\|B)=(\alpha-1)^{-1}\log\operatorname{Tr}[A^\alpha B^{1-\alpha}]$ for $\alpha\in[0,1)$, and $+\infty$ when the trace is $0$. At $\alpha=0$ this is $D_0(A\|B)=-\log\operatorname{Tr}[A^0B]$, the continuous extension.
--   4. **Relative entropy (23).** Via Fact 2.2(v), $D(\rho\|\sigma)=D(P\|Q)=\sum_x\big[P\log(P/Q)+Q-P\big]\in[0,\infty]$, with $0\log(0/q)=0$ and $p\log(p/0)=+\infty$. For distributions of equal mass this is $\sum P\log(P/Q)$; it is $+\infty$ unless $\operatorname{supp}P\subseteq\operatorname{supp}Q$.
--   5. **Tilted variance (93)–(94).** $P_\alpha=P^\alpha Q^{1-\alpha}/\sum P^\alpha Q^{1-\alpha}$ on the common support and $V_\alpha=\operatorname{Var}_{P_\alpha}[\log P/Q]$.
--   6. **Cramér's conditions (91).**
--      - (91a) non-orthogonality: some point has $P>0$ and $Q>0$.
--      - (91b) non-degeneracy: $\log(P/Q)$ is not constant on the common support.
--      - (91c) non-lattice: the values $\log(P/Q)$ on the common support lie in no lattice $a+h\mathbb Z$ with $h>0$.
--      - (91d) interiority: $\psi(\alpha)=\log\operatorname{Tr}[\rho^\alpha\sigma^{1-\alpha}]$ has $\psi'(0^+)<0$ and $\psi'(1^-)>0$. This is stated as: some $\alpha\in(0,1)$ has $\psi(\alpha)<\psi(0)$, and some $\alpha\in(0,1)$ has $\psi(\alpha)<\psi(1)$.
--   7. **Error exponent (125).** $E(R)=\sup_{\alpha\in(0,1)}\frac{1-\alpha}{\alpha}(D_\alpha(\rho\|\sigma)-R)$.
--   8. **Product distributions.** $P^{\otimes n}(x_1,\dots,x_n)=\prod_tP(x_t)$, the Nussbaum–Szkoła distribution of $\rho^{\otimes n}$ (Fact 2.2(iv)).
--
--   **Formalization Note** The interiority reading is equivalent to (91d), because $\psi$ is convex on $[0,1]$ and continuous at the endpoints. It avoids Lean's junk value for undefined derivatives and includes infinite one-sided derivatives. $D$ is computed through the Nussbaum–Szkoła expansion: in infinite dimension $\log\sigma$ is unbounded and $\operatorname{Tr}[\rho(\log\rho-\log\sigma)]$ is defined by that expansion.
-- source:
--   arXiv:2606.06246v1, (3), p. 2; (4) and (22)-(23), p. 6; Fact 2.2 (iv)-(v), p. 6; (91)-(94), p. 13; (125)-(130), p. 16

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_10.hex_74.Def_QChernoff_Trace_Power

open QAlgorithms.Papers.Independent.Next46.P02 QChernoff.Trace
open scoped ENNReal

/-!
Divergences, Chernoff distances and Cramér's conditions for H.-C. Cheng and P.-C. Liu,
*Multiple Quantum Hypothesis Testing: One-Shot Pairwise Bounds and Sharp Asymptotics*,
arXiv:2606.06246v1: (3), (4) (pp. 2, 6), Petz's Rényi divergence (22)–(23) (p. 6), Cramér's
conditions (91) and the tilted variance (93)–(94) (p. 13), the error exponent (125) and
(126) (p. 16), and tensor powers of the Nussbaum–Szkoła distributions (Fact 2.2 (iv)).

Conventions.
* Natural logarithm. Quantities that the paper lets be `+∞` take values in `EReal` / `ℝ≥0∞`;
  `negLogE x = −log x` with `−log 0 = +∞`.
* `petzTr A B α = Tr[A^α B^{1−α}]` with the powers `qPow` of (12) (`A^0` the support projection);
  at `α = 0` it is `Tr[A⁰ B]`, the continuous extension of `α ↦ Tr[A^α B^{1−α}]` at `0`.
* Classical (Nussbaum–Szkoła) quantities are functions of `P, Q : X → ℝ` on a countable index
  type; `llr P Q x = log(P(x)/Q(x))` is the log-likelihood ratio on the common support.
-/

noncomputable section

namespace MultiQHT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `−log x` in `EReal`, with the value `+∞` for `x ≤ 0` (the only such case used is `x = 0`). -/
def negLogE (x : ℝ) : EReal :=
  if x ≤ 0 then ⊤ else ((-Real.log x : ℝ) : EReal)

/-- `Tr[A^α B^{1−α}]` (real part; it is real and `≥ 0` for `A, B ≥ 0` trace class and
`α ∈ [0, 1]`), with `A^0 = A⁰` the support projection (12). -/
def petzTr (A B : E →L[ℂ] E) (α : ℝ) : ℝ :=
  (basisOperatorTrace (qPow A α * qPow B (1 - α))).re

/-- (3): the Chernoff distance `C(ρ, σ) = sup_{α ∈ (0,1)} − log Tr[ρ^α σ^{1−α}] ∈ [0, +∞]`
(natural logarithm; `+∞` for orthogonal states). -/
def chernoffDist (ρ σ : E →L[ℂ] E) : EReal :=
  ⨆ α ∈ Set.Ioo (0 : ℝ) 1, negLogE (petzTr ρ σ α)

/-- (4) and Theorem 3.1: the multiple Chernoff distance
`C(ρ_1, …, ρ_M) = min_{i ≠ j} C(ρ_i, ρ_j)` (the minimum over finitely many pairs). -/
def multiChernoff {M : ℕ} (ρ : Fin M → E →L[ℂ] E) : EReal :=
  ⨅ i, ⨅ j, ⨅ (_ : i ≠ j), chernoffDist (ρ i) (ρ j)

/-- (22): Petz's Rényi divergence `D_α(A‖B) = (α − 1)⁻¹ log Tr[A^α B^{1−α}]` for `α ∈ [0, 1)`, with
the value `+∞` when the trace vanishes (orthogonal `A, B`). At `α = 0` this is
`D_0(A‖B) = − log Tr[A⁰ B]`, the continuous extension of (22) at `0`. Used only for `α ∈ [0, 1)`. -/
def petzDiv (A B : E →L[ℂ] E) (α : ℝ) : EReal :=
  if petzTr A B α ≤ 0 then ⊤ else ((Real.log (petzTr A B α) / (α - 1) : ℝ) : EReal)

/-- The summand of the relative entropy `D(P‖Q) = Σ_x P(x) log(P(x)/Q(x))`, written in the
nonnegative form `p log(p/q) + q − p` (the added `q − p` sum to `0` when `Σ P = Σ Q`), with
`0 log(0/q) = 0` and `p log(p/0) = +∞` for `p > 0`. -/
def klTerm (p q : ℝ) : ℝ≥0∞ :=
  if p = 0 then ENNReal.ofReal q else if q = 0 then ⊤ else
    ENNReal.ofReal (p * Real.log (p / q) + q - p)

/-- (23) through Fact 2.2 (v): the relative entropy `D(ρ‖σ) = D(P‖Q) ∈ [0, +∞]` of the
Nussbaum–Szkoła distributions `P, Q` of a pair of density operators (equal to `Tr[ρ(log ρ − log σ)]`
when `supp ρ ⊆ supp σ`, and `+∞` otherwise). -/
def relEntNS {X : Type*} (P Q : X → ℝ) : ℝ≥0∞ :=
  ∑' x, klTerm (P x) (Q x)

/-- The log-likelihood ratio `log(P(x)/Q(x))`. -/
def llr {X : Type*} (P Q : X → ℝ) (x : X) : ℝ :=
  Real.log (P x / Q x)

/-- The unnormalized tilted weight `P(x)^α Q(x)^{1−α}` on the common support of `P` and `Q`. -/
def tiltWeight {X : Type*} (α : ℝ) (P Q : X → ℝ) (x : X) : ℝ :=
  if 0 < P x ∧ 0 < Q x then P x ^ α * Q x ^ (1 - α) else 0

/-- The mean `E_{P_α}[log P/Q]` under the tilted distribution
`P_α = P^α Q^{1−α} / Tr[P^α Q^{1−α}]` (94). -/
def tiltedMean {X : Type*} (α : ℝ) (P Q : X → ℝ) : ℝ :=
  (∑' x, tiltWeight α P Q x * llr P Q x) / ∑' x, tiltWeight α P Q x

/-- (93), (129): `V_α = Var_{P_α}[log P/Q]`, the variance of the log-likelihood ratio under the
tilted distribution `P_α` (94), (130). -/
def tiltedVar {X : Type*} (α : ℝ) (P Q : X → ℝ) : ℝ :=
  (∑' x, tiltWeight α P Q x * (llr P Q x - tiltedMean α P Q) ^ 2) / ∑' x, tiltWeight α P Q x

/-- (91a) non-orthogonality `P ⊥̸ Q`: the common support is nonempty. -/
def NonOrthogonal {X : Type*} (P Q : X → ℝ) : Prop :=
  ∃ x, 0 < P x ∧ 0 < Q x

/-- (91b) non-degeneracy `P ∝̸ Q` on the common support: `log(P/Q)` is not constant there. -/
def NonDegenerate {X : Type*} (P Q : X → ℝ) : Prop :=
  ∃ x y, 0 < P x ∧ 0 < Q x ∧ 0 < P y ∧ 0 < Q y ∧ llr P Q x ≠ llr P Q y

/-- (91c), (126b) non-lattice: the values of `log(P/Q)` on the common support lie in no lattice
`a + hℤ` with `h > 0`. -/
def NonLattice {X : Type*} (P Q : X → ℝ) : Prop :=
  ¬ ∃ a h : ℝ, 0 < h ∧ ∀ x, 0 < P x → 0 < Q x → ∃ z : ℤ, llr P Q x = a + z * h

/-- (91d) interiority: `ψ(α) = log Tr[ρ^α σ^{1−α}]` has right derivative `< 0` at `0⁺` and left
derivative `> 0` at `1⁻`. Since `ψ` is convex on `[0, 1]` and continuous at the endpoints (with
`ψ(0) = log Tr[ρ⁰ σ]`, `ψ(1) = log Tr[ρ σ⁰]`), this is equivalent to: some `α ∈ (0, 1)` has
`ψ(α) < ψ(0)`, and some `α ∈ (0, 1)` has `ψ(α) < ψ(1)` (one-sided derivatives `−∞`, `+∞` included). -/
def Interiority (ρ σ : E →L[ℂ] E) : Prop :=
  (∃ α ∈ Set.Ioo (0 : ℝ) 1, petzTr ρ σ α < petzTr ρ σ 0) ∧
    (∃ α ∈ Set.Ioo (0 : ℝ) 1, petzTr ρ σ α < petzTr ρ σ 1)

/-- Cramér's conditions (91a)–(91d) for the pair `(ρ, σ)` with Nussbaum–Szkoła distributions
`(P, Q)` (Fact 5.1, p. 13). -/
def CramerSymm {X : Type*} (ρ σ : E →L[ℂ] E) (P Q : X → ℝ) : Prop :=
  NonOrthogonal P Q ∧ NonDegenerate P Q ∧ NonLattice P Q ∧ Interiority ρ σ

/-- (125): the error exponent `E(R) = sup_{α ∈ (0,1)} ((1 − α)/α) (D_α(ρ‖σ) − R)` (in `EReal`). -/
def errExponent (ρ σ : E →L[ℂ] E) (R : ℝ) : EReal :=
  ⨆ α ∈ Set.Ioo (0 : ℝ) 1, (((1 - α) / α : ℝ) : EReal) * (petzDiv ρ σ α - (R : EReal))

/-- The `n`-fold product `P^{⊗n}(x_1, …, x_n) = Π_t P(x_t)` of a classical distribution (Fact 2.2
(iv): the Nussbaum–Szkoła distributions of `(ρ^{⊗n}, σ^{⊗n})` are `(P^{⊗n}, Q^{⊗n})`). -/
def nsPow {X : Type*} (P : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ :=
  fun x => ∏ t, P (x t)

end MultiQHT


