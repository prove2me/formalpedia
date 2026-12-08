-- Prove2me | Definitions.hex_67.hex_34.Def_QRandSelfRed_Basics
-- name    : QRandSelfRed_Basics
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:08.852739+00:00
-- url     : https://prove2.me/theorems/6734f45a-6b00-5f29-b239-9c1326af82ef
-- title:
--   Vectors over a finite field, support and weight, uniform probability, agreement, and the explicit-constant reading of O, Õ and (q/ε)^{O(log 1/ε)} (Section 3, p. 12)
-- statement:
--   Conventions of Section 3 (p. 12). Vectors are $v\in\mathbb F^n$ (`Fin n → 𝔽`); $\mathrm{supp}(v)=\{j: v_j\neq0\}$ and $\mathrm{wt}(v)=|\mathrm{supp}(v)|$. `unifProb P` is the probability of the event $P$ under the uniform distribution on a finite type, and `agreement M 𝒪` $=\Pr_{z\sim\mathbb F^n}[\mathcal O(z)=Mz]$ (Eq. (1)).
--
--   Asymptotic notation is made explicit with one universal constant $C>0$: `polylog C X` $=(\log_2(2+X))^C$ is the factor hidden by $\widetilde O(\cdot)$ when $X$ is the sum of the parameters whose logarithms are hidden ($n$, $q$, $1/\varepsilon$ and the inverse error parameters); `qeFactor C q ε` $=(q/\varepsilon)^{C\log_2(1/\varepsilon)}$ is $(q/\varepsilon)^{O(\log(1/\varepsilon))}$; `logInv η` $=\log_2(2/\eta)=1+\log_2(1/\eta)$ is the factor $\log(1/\eta)$ of the resource bounds; `Psi n b κ` $=n+(n/\kappa)^{3/2}+b\sqrt{n\kappa}$ is $\Psi(n,b,\kappa)$ of Eq. (2).
--
--   **Formalization Note** The additive $1$ in `logInv` keeps the factor $\ge1$ as $\eta\to1$; for $\eta\le1/2$ it is within a factor $2$ of $\log_2(1/\eta)$.
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Section 3 and Eq. (2), p. 12

import Mathlib

/-!
# Conventions of the paper (Section 3, p. 12)

Asadi, Hirahara, Shimizu, *Improved Quantum Random Self-Reduction for Linear Problems*,
arXiv:2609.39823v1, Section 3 "Preliminaries", p. 12, and Eq. (2), p. 12.

* `𝔽 = 𝔽_q` is a finite field, vectors are `Fin n → 𝔽`; `supp v = {j : v j ≠ 0}`,
  `wt v = |supp v|`; all logarithms are base 2.
* `agreement M 𝒪 = Pr_{z ∼ 𝔽^n}[𝒪(z) = Mz]` (Eq. (1), p. 3), `z` uniform.
* Asymptotic notation. Every `O(·)`, `Θ(·)`, `Õ(·)` and every exponent `O(log(1/ε))` of the
  paper is read with one universal constant `C > 0` chosen before every parameter:
  `Õ(f) ≤ C · f · polylog C X` with `polylog C X = (log₂(2 + X))^C`, where `X` is the sum of
  the parameters whose logarithms `Õ` hides (`n`, `q`, `1/ε` and the inverse error
  parameters of the statement), and `(q/ε)^{O(log(1/ε))} ≤ qeFactor C q ε =
  (q/ε)^{C · log₂(1/ε)}`.
* `logInv η = log₂(2/η) = 1 + log₂(1/η)`: the factor written `log(1/η)` in the paper's
  resource bounds, read with an additive `1` so that it stays `≥ 1` as `η → 1`.
* `Psi n b κ = n + (n/κ)^{3/2} + b √(nκ)` is `Ψ(n, b, κ)` of Eq. (2), p. 12.
-/

namespace QRandSelfRed

open Matrix

/-- Support of a vector `v ∈ 𝔽^n` (Section 3, p. 12): `supp(v) = {j ∈ [n] : v_j ≠ 0}`. -/
def supp {𝔽 : Type} [Zero 𝔽] [DecidableEq 𝔽] {n : ℕ} (v : Fin n → 𝔽) : Finset (Fin n) :=
  Finset.univ.filter (fun j => v j ≠ 0)

/-- Hamming weight `wt(v) = |supp(v)|` (Section 3, p. 12). -/
def wt {𝔽 : Type} [Zero 𝔽] [DecidableEq 𝔽] {n : ℕ} (v : Fin n → 𝔽) : ℕ :=
  (supp v).card

open Classical in
/-- Probability of an event under the uniform distribution on a finite type. -/
noncomputable def unifProb {α : Type} [Fintype α] (P : α → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ)

/-- Agreement of an average-case oracle with `M` (Eq. (1), p. 3; Section 3, p. 12):
`Pr_{z ∼ 𝔽^n}[𝒪(z) = Mz]`, `z` uniform on `𝔽^n`. -/
noncomputable def agreement {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)) : ℝ :=
  unifProb (fun z : Fin n → 𝔽 => O z = M *ᵥ z)

/-- The polylogarithmic factor hidden by `Õ(·)`: `(log₂(2 + X))^C`. -/
noncomputable def polylog (C X : ℝ) : ℝ :=
  (Real.logb 2 (2 + X)) ^ C

/-- The factor `(q/ε)^{O(log(1/ε))}` with its exponent constant made explicit:
`(q/ε)^{C · log₂(1/ε)}`. -/
noncomputable def qeFactor (C : ℝ) (q : ℕ) (ε : ℝ) : ℝ :=
  ((q : ℝ) / ε) ^ (C * Real.logb 2 (1 / ε))

/-- The factor `log(1/η)` of the resource bounds, read as `log₂(2/η) = 1 + log₂(1/η)`. -/
noncomputable def logInv (η : ℝ) : ℝ :=
  Real.logb 2 (2 / η)

/-- `Ψ(n, b, κ) = n + (n/κ)^{3/2} + b √(nκ)`, Eq. (2), p. 12. -/
noncomputable def Psi (n b κ : ℕ) : ℝ :=
  (n : ℝ) + ((n : ℝ) / κ) ^ ((3 : ℝ) / 2) + (b : ℝ) * Real.sqrt ((n : ℝ) * κ)

end QRandSelfRed


