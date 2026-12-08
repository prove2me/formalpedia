-- Prove2me | Definitions.hex_85.hex_71.Def_HarrowThesis_QuantumTypes_Basic
-- name    : HarrowThesis_QuantumTypes_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:12:13.472477+00:00
-- url     : https://prove2.me/theorems/85719395-dca2-5abf-a7c4-289460c4f4c5
-- title:
--   Classical types and type classes, base-2 entropy and relative entropy, $\Pi_\lambda$-weights, $r^\lambda$ and the typical projector $\Pi^n_{r,\delta}$ (§§6.1–6.2)
-- statement:
--   Objects of Chapter 6, §§6.1–6.2. Throughout, $\exp$ and $\log$ are base 2 (p. 24); letters $[d]=\{1,\dots,d\}$ are `Fin d` (zero-based).
--
--   - **Probability vector** $P$ on $[d]$: $P_j\ge0$, $\sum_jP_j=1$.
--   - **Shannon entropy** $H(p)=-\sum_jp_j\log p_j$ ($0\log0=0$) and **relative entropy** $D(p\|q)=\sum_jp_j\log(p_j/q_j)\in\mathbb R\cup\{+\infty\}$, with $0\log(0/q)=0$ and $D=+\infty$ as soon as $p_j>0=q_j$ for some $j$; $\exp(-nD)$ is $2^{-nD}$, and $0$ when $D=+\infty$.
--   - **Types** (p. 126): the type $t(x^n)\in\mathbb N^d$ of $x^n\in[d]^n$ counts the occurrences of each letter; $t\in\mathcal T^n_d$ means $\sum_jt_j=n$; the **type class** $T_t=\{x^n:t(x^n)=t\}$; $\bar t=t/n$; $P^{\otimes n}(S)=\sum_{x^n\in S}P(x_1)\cdots P(x_n)$.
--   - For $\lambda\in\mathcal I_{d,n}$ (partitions of $n$ into at most $d$ parts): the row vector $(\lambda_1,\dots,\lambda_d)$, the multinomial $\binom n\lambda=n!/(\lambda_1!\cdots\lambda_d!)$, $\dim\mathcal P_\lambda$ (Specht module), $\operatorname{Tr}\Pi_\lambda$ and $\operatorname{Tr}\Pi_\lambda\rho^{\otimes n}\Pi_\lambda$, where $\Pi_\lambda$ is the projector onto $\mathcal Q^d_\lambda\otimes\mathcal P_\lambda\subset(\mathbb C^d)^{\otimes n}$ (Eq. (6.18)), and $r^\lambda=r_1^{\lambda_1}\cdots r_d^{\lambda_d}$ ($0^0=1$).
--   - $\|p-q\|_1=\sum_j|p_j-q_j|$ and the **typical projector** (Eq. (6.22)) $\Pi^n_{r,\delta}=\sum_{\lambda\in\mathcal I_{d,n}:\ \|\bar\lambda-r\|_1\le\delta}\Pi_\lambda$.
--   - The thesis's **Fannes function** (Lemma 1.1): $\eta(\epsilon)=-\epsilon\log\epsilon$ for $\epsilon\le1/e$ and $(\log e)/e$ otherwise.
--
--   **Formalization Note** $\Pi_\lambda$ is the published `isotypicProjector` (the $\lambda$-isotypic central idempotent of the $S_n$ action, whose range is $\mathcal Q^d_\lambda\otimes\mathcal P_\lambda$), $\rho^{\otimes n}$ the published `piKron`, $\bar\lambda=\lambda/n$ the published `youngFrac`, and $\mathcal I_{d,n}$ the published `Partition d n`. Traces of operators that are real in the thesis are real parts of complex traces. $D$ is `EReal`-valued and takes only real values or $\top$; `expNegMul n D` is $2^{-nD}$ on real $D$ and $0$ on $\top$. $\log_2 0=0$ in Lean, so $\eta(0)=0$ and $0\cdot\log(0/q)=0$ as in the thesis.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, §6.1 (p. 126), §6.2 (pp. 128–129, Eqs. (6.18), (6.22)), Lemma 1.1 (p. 25), §1.1.2 (p. 24)

import Mathlib
import Definitions.hex_14.hex_8e.Def_QAlgorithms_Defs_SchurWeylDecomposition
import Definitions.hex_92.hex_de.Def_QAlgorithms_Defs_GradientMethods
import Definitions.hex_ef.hex_da.Def_KWSpectrum_Estimator_Model

noncomputable section

open scoped Matrix

/-!
# Harrow, Ch. 6 (§§6.1–6.2): classical types and the quantum method of types

Objects of arXiv:quant-ph/0512255v1, pp. 125–129. Throughout the thesis `exp` and `log` are
base 2 (p. 24). Letters and rows are zero-based: Lean's `j : Fin d` is the thesis's `j + 1`.

Reused published objects (no condition added):
* `QAlgorithms.Schur.Partition d n` — `I_{d,n}`, partitions of `n` into at most `d` parts;
* `QAlgorithms.Schur.isotypicProjector λ` — `Π_λ`, the projector onto `Q^d_λ ⊗ P_λ`
  (Eq. (6.18)), the `λ`-isotypic central idempotent of the `S_n` action on `(ℂ^d)^{⊗n}`;
* `QAlgorithms.Schur.spechtSpace λ` — `P_λ`; `QAlgorithms.Schur.schurModule λ` — `Q^d_λ`;
* `QAlgorithms.piKron n ρ` — `ρ^{⊗n}` on `Fin n → Fin d`;
* `KWSpectrum.Estimator.youngFrac λ` — `λ̄ = λ/n`;
* `KWSpectrum.Estimator.IsSpectrumOf ρ r` — `ρ` is a density matrix with eigenvalues
  `r₁ ≥ ⋯ ≥ r_d ≥ 0` (`r = spec ρ`); `SpectrumSet d` — such sorted probability vectors.
-/

namespace HarrowThesis.QuantumTypes

open QAlgorithms QAlgorithms.Schur KWSpectrum.Estimator

/-- p. 126: a probability distribution `P` on `[d]` (`Fin d`): nonnegative entries summing
to one. -/
def IsProbVec {d : ℕ} (P : Fin d → ℝ) : Prop :=
  (∀ j, 0 ≤ P j) ∧ ∑ j, P j = 1

/-- p. 126: the Shannon entropy in bits, `H(p) = −Σ_j p_j log₂ p_j`, with `0 log 0 = 0`. -/
def shannonEntropy {d : ℕ} (p : Fin d → ℝ) : ℝ :=
  ∑ j, Real.negMulLog (p j) / Real.log 2

/-- p. 126: the relative entropy in bits, `D(p‖q) = Σ_j p_j log₂ (p_j / q_j)`, with
`0 log(0/q) = 0`, and `D(p‖q) = +∞` as soon as `p_j > 0 = q_j` for some `j`. Its value is
either a real number or `⊤`; it is never `⊥`. -/
def relEntropy {d : ℕ} (p q : Fin d → ℝ) : EReal :=
  if ∃ j, 0 < p j ∧ q j = 0 then ⊤ else ((∑ j, p j * Real.logb 2 (p j / q j) : ℝ) : EReal)

/-- `exp(−n D) = 2^{−n D}` (base 2, p. 24) for `D` a real number or `+∞`, with
`exp(−n · ∞) = 0`. (On the values of `relEntropy`, which are real or `⊤`, this is exact.) -/
def expNegMul (n : ℕ) (D : EReal) : ℝ :=
  if D = ⊤ then 0 else (2 : ℝ) ^ (-((n : ℝ) * D.toReal))

/-- p. 126: the type `t(xⁿ) = Σ_j e_{x_j}` of a string `xⁿ ∈ [d]ⁿ`: `t(xⁿ)_j` counts the
positions carrying the letter `j`. -/
def typeOf {d n : ℕ} (x : Fin n → Fin d) : Fin d → ℕ :=
  fun j => (Finset.univ.filter fun k => x k = j).card

/-- p. 126: `t ∈ T^n_d`, a weak `d`-composition of `n` (`t_j ≥ 0`, `Σ_j t_j = n`). -/
def IsType (d n : ℕ) (t : Fin d → ℕ) : Prop :=
  ∑ j, t j = n

/-- p. 126: the type class `T_t = {xⁿ ∈ [d]ⁿ : t(xⁿ) = t}`. -/
def typeClass {d : ℕ} (n : ℕ) (t : Fin d → ℕ) : Finset (Fin n → Fin d) :=
  Finset.univ.filter fun x => typeOf x = t

/-- p. 126: the empirical distribution `t̄ = t/n` of a type. -/
def typeFrac {d : ℕ} (n : ℕ) (t : Fin d → ℕ) : Fin d → ℝ :=
  fun j => (t j : ℝ) / n

/-- p. 126: `P^{⊗n}(S) = Σ_{xⁿ ∈ S} P(x₁)⋯P(xₙ)`, the i.i.d. probability of a set of strings. -/
def iidProb {d n : ℕ} (P : Fin d → ℝ) (S : Finset (Fin n → Fin d)) : ℝ :=
  ∑ x ∈ S, ∏ k, P (x k)

/-- The row lengths `(λ₁, …, λ_d)` of `λ ∈ I_{d,n}` (zero-padded to length `d`). -/
def rows {d n : ℕ} (lam : Partition d n) : Fin d → ℕ :=
  fun i => lam.val.rowLen i.val

/-- p. 126: the multinomial coefficient `(n choose λ) = n!/(λ₁!⋯λ_d!)`. -/
def multinomialOf {d n : ℕ} (lam : Partition d n) : ℕ :=
  Nat.multinomial Finset.univ (rows lam)

/-- `dim P_λ`, the dimension of the Specht module (the `S_n` irrep labelled by `λ`). -/
def dimP {d n : ℕ} (lam : Partition d n) : ℕ :=
  Module.finrank ℂ (spechtSpace lam)

/-- p. 129: `Tr Π_λ`, the dimension of the `λ`-isotypic subspace `Q^d_λ ⊗ P_λ ⊂ (ℂ^d)^{⊗n}`
(real part of the complex trace). -/
def trProj {d n : ℕ} (lam : Partition d n) : ℝ :=
  (isotypicProjector lam).trace.re

/-- p. 129, Eq. (6.20): `Tr Π_λ ρ^{⊗n} Π_λ` (real part of the complex trace). -/
def frameWeight {d n : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (lam : Partition d n) : ℝ :=
  (isotypicProjector lam * piKron n ρ * isotypicProjector lam).trace.re

/-- p. 129: `r^λ = r₁^{λ₁} ⋯ r_d^{λ_d}` (with `0⁰ = 1`). -/
def rowPow {d n : ℕ} (r : Fin d → ℝ) (lam : Partition d n) : ℝ :=
  ∏ i, r i ^ rows lam i

/-- The `ℓ¹` distance `‖p − q‖₁ = Σ_j |p_j − q_j|` on `ℝ^d` (pp. 127, 129). -/
def l1Dist {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  ∑ j, |p j - q j|

open Classical in
/-- p. 129, Eq. (6.22): the typical projector
`Π^n_{r,δ} = Σ_{λ ∈ I_{d,n} : λ̄ ∈ B_δ(r)} Π_λ`, `B_δ(r) = {λ̄ : ‖λ̄ − r‖₁ ≤ δ}`. -/
def typicalProjector (d n : ℕ) (r : Fin d → ℝ) (δ : ℝ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ lam ∈ Finset.univ.filter (fun lam : Partition d n => l1Dist (youngFrac lam) r ≤ δ),
    isotypicProjector lam

/-- p. 25, Lemma 1.1: the thesis's (extended) Fannes function `η(ε) = −ε log₂ ε` for
`ε ≤ 1/e` and `η(ε) = (log₂ e)/e` otherwise (with `η(0) = 0`). -/
def fannesEta (ε : ℝ) : ℝ :=
  if ε ≤ 1 / Real.exp 1 then -ε * Real.logb 2 ε else Real.logb 2 (Real.exp 1) / Real.exp 1

/-- Sanity check: the entropy of a point mass is zero. -/
example : shannonEntropy (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
  simp [shannonEntropy]

/-- Sanity check: `D(p‖q) = +∞` when `p` charges a letter `q` does not. -/
example : relEntropy (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) = ⊤ := by
  simp [relEntropy]

/-- Sanity check: `exp(−n · ∞) = 0`. -/
example (n : ℕ) : expNegMul n ⊤ = 0 := by
  simp [expNegMul]

end HarrowThesis.QuantumTypes


