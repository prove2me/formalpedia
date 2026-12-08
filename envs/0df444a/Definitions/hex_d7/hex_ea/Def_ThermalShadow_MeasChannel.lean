-- Prove2me | Definitions.hex_d7.hex_ea.Def_ThermalShadow_MeasChannel
-- name    : ThermalShadow_MeasChannel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:35.761384+00:00
-- url     : https://prove2.me/theorems/d7ea3cda-ab4b-5791-b9ff-cc1f644cf268
-- title:
--   KMS detailed balance, Definition 1 (detailed-balanced $w$-weak measurement channel), and the law of sequential outcomes
-- statement:
--   Let $\{K_i\}_{i\in O}$ be a finite family of matrices.
--
--   * $N[\sigma]=\sum_iK_i\sigma K_i^\dagger$ is the averaged channel; the family is complete if $\sum_iK_i^\dagger K_i=I$.
--   * A map $N$ satisfies **KMS detailed balance** with respect to $\rho$ if $N^\dagger[X]=\rho^{-1/2}N[\rho^{1/2}X\rho^{1/2}]\rho^{-1/2}$ for all $X$, where $N^\dagger$ is the Hilbert–Schmidt adjoint.
--   * **Definition 1.** $\{K_i\}$ is a $\rho$-detailed-balanced $w$-weak measurement channel for $A$ with coefficients $\lambda_i\in[-1,1]$ and bound $b$ if: $\sum_iK_i^\dagger K_i=I$; $N$ is KMS-detailed-balanced w.r.t. $\rho$; $w\langle A\rangle_\rho=\sum_i\lambda_i\langle K_i^\dagger K_i\rangle_\rho$; and $\|\sum_{\lambda_i\neq0}K_i^\dagger K_i\|\le b$. The paper's bound is $O(w)$; Lemma 1 uses $b=(2/\sqrt3)w$.
--   * The full channel $E[\sigma]=\sum_iK_i\sigma K_i^\dagger\otimes|i\rangle\langle i|$ keeps the outcome.
--   * Applying instruments $K^{(1)},\dots,K^{(k)}$ in this order gives the outcome string $o$ with probability $\operatorname{Tr}[K^{(k)}_{o_k}\cdots K^{(1)}_{o_1}\rho K^{(1)\dagger}_{o_1}\cdots K^{(k)\dagger}_{o_k}]$ (Born rule). Outcomes on one copy are in general not independent.
--   * Lemma 1's outcomes are $\{+,0,-\}$ with coefficients $(1,0,-1)$.
--   * Estimator (3) sets $a=1/w$ on $+$, $-1/w$ on $-$, $0$ on $0$. The sample mean of $k$ repetitions on one copy is $s=(a_1+\dots+a_k)/k$. Over $S$ independent copies the estimate is $(s^{(1)}+\dots+s^{(S)})/S$, and the law of the outcome array is the product of the per-copy sequential laws.
--
--   **Formalization Note** $\rho^{1/2}$ is the continuous-functional-calculus square root and $\rho^{-1/2}$ its matrix inverse; KMS balance is used for full-rank $\rho$. The adjoint is expressed through its defining identity $\operatorname{Tr}[X^\dagger N[Y]]=\operatorname{Tr}[(N^\dagger[X])^\dagger Y]$. The $O(w)$ bound of Definition 1 is an explicit parameter, so that Lemma 1 can state its constant $2/\sqrt3$.
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Definition 1, p. 5; full channel $E$, p. 5; estimator (3), p. 10; proof of Lemma 2, p. 11; KMS detailed balance [CKG23]

import Mathlib
import Definitions.hex_d2.hex_ea.Def_ThermalShadow_Basic

/-!
# KMS detailed balance, detailed-balanced weak measurement channels (Definition 1) and the law of
sequential measurement outcomes

Chen, Gilyén, arXiv:2603.16845v2: KMS detailed balance ([CKG23], used in Definition 1, p. 5, and
Definition 2, p. 12), Definition 1 (p. 5), the full measurement channel `E` (p. 5), the
estimator (3) (p. 10) and the repeated measurement of the proof of Lemma 2 (p. 11).

* `krausMap K σ = ∑ᵢ Kᵢ σ Kᵢ†`, the averaged channel `N` of a finite Kraus family; `IsKraus K`
  means `∑ᵢ Kᵢ†Kᵢ = I` (trace preservation).
* `IsKMSBalanced ρ N`: with `N†` the Hilbert–Schmidt adjoint (`Tr[X† N[Y]] = Tr[(N†[X])† Y]`),
  `N†[X] = ρ^{-1/2} N[ρ^{1/2} X ρ^{1/2}] ρ^{-1/2}` for all `X`. It is stated through the defining
  property of `N†`. `ρ^{1/2}` is the continuous-functional-calculus square root and `ρ^{-1/2}` its
  matrix inverse; the notion is used for full-rank `ρ`.
* `IsWeakMeasChannel ρ A w bnd K lam` (Definition 1, with the `O(w)` bound as an explicit
  parameter `bnd`): `∑ᵢ Kᵢ†Kᵢ = I`; `N = ∑ᵢ Kᵢ · Kᵢ†` is KMS-detailed-balanced w.r.t. `ρ`;
  `w ⟨A⟩_ρ = ∑ᵢ λᵢ ⟨Kᵢ†Kᵢ⟩_ρ` with `λᵢ ∈ [−1, 1]`; and `‖∑_{λᵢ ≠ 0} Kᵢ†Kᵢ‖ ≤ bnd`.
* The full channel `E[σ] = ∑ᵢ Kᵢ σ Kᵢ† ⊗ |i⟩⟨i|` keeps the outcome `i`; its outcome-`i` branch is
  `σ ↦ Kᵢ σ Kᵢ†`. Applying instruments `K_0, K_1, …, K_{k−1}` in this order to `ρ` gives the outcome
  string `o` with the Born-rule probability `seqProb ρ K o = Tr[K_{o_{k−1}} ⋯ K_{o_0} ρ (⋯)†]`, and the
  unnormalized post-measurement state `seqPost ρ K o`. Outcomes on one copy are in general not
  independent.
* `Outcome3` is the outcome alphabet `{+, 0, −}` of Lemma 1; `lam3 = (1, 0, −1)` are the
  coefficients of Lemma 1 (`Tr[ρK₊†K₊] − Tr[ρK₋†K₋] = w Tr[ρA]`).
* Estimator (3): `aVal w (+) = 1/w`, `aVal w (−) = −1/w`, `aVal w 0 = 0`; on one copy the sample
  mean of `k` repeated outcomes is `s = (a₁ + ⋯ + a_k)/k`, and over `S` copies the estimate is
  `(s⁽¹⁾ + ⋯ + s⁽ˢ⁾)/S`. The `S` copies are independent, so the law of the outcome array
  `o : Fin S → Fin k → Outcome3` is the product of the per-copy sequential laws (`repeatArrayProb`).
-/

namespace ThermalShadow

open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The averaged channel `N[σ] = ∑ᵢ Kᵢ σ Kᵢ†` of a finite Kraus family. -/
noncomputable def krausMap {O : Type*} [Fintype O] (K : O → Matrix ι ι ℂ) (σ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  ∑ o, K o * σ * (K o)ᴴ

/-- Completeness of a Kraus family: `∑ᵢ Kᵢ†Kᵢ = I`. -/
def IsKraus {O : Type*} [Fintype O] (K : O → Matrix ι ι ℂ) : Prop :=
  ∑ o, (K o)ᴴ * K o = 1

/-- **KMS detailed balance** ([CKG23]; used in Definitions 1 and 2) of a map `N` on matrices with
respect to `ρ`: `N†[X] = ρ^{-1/2} N[ρ^{1/2} X ρ^{1/2}] ρ^{-1/2}`, stated through the defining
property of the Hilbert–Schmidt adjoint, `Tr[X† N[Y]] = Tr[(N†[X])† Y]` for all `X, Y`. -/
def IsKMSBalanced (ρ : Matrix ι ι ℂ) (N : Matrix ι ι ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ X Y : Matrix ι ι ℂ, (Xᴴ * N Y).trace =
    (((CFC.sqrt ρ)⁻¹ * N (CFC.sqrt ρ * X * CFC.sqrt ρ) * (CFC.sqrt ρ)⁻¹)ᴴ * Y).trace

/-- **Definition 1** (p. 5), with the `O(w)` bound written as the explicit parameter `bnd`:
`{Kᵢ}` is a `ρ`-detailed-balanced `w`-weak measurement channel for `A` with coefficients `λ`. -/
def IsWeakMeasChannel {O : Type*} [Fintype O] (ρ A : Matrix ι ι ℂ) (w bnd : ℝ)
    (K : O → Matrix ι ι ℂ) (lam : O → ℝ) : Prop :=
  IsKraus K ∧
  IsKMSBalanced ρ (krausMap K) ∧
  (∀ o, -1 ≤ lam o ∧ lam o ≤ 1) ∧
  w * expect ρ A = ∑ o, lam o * expect ρ ((K o)ᴴ * K o) ∧
  opNorm (∑ o ∈ Finset.univ.filter (fun o => lam o ≠ 0), (K o)ᴴ * K o) ≤ bnd

/-- The outcome alphabet `{+, 0, −}` of the weak measurement channel of Lemma 1. -/
inductive Outcome3
  | plus
  | zero
  | minus
  deriving DecidableEq

instance : Fintype Outcome3 :=
  ⟨{.plus, .zero, .minus}, by intro x; cases x <;> simp⟩

/-- The coefficients `λ₊ = 1`, `λ₀ = 0`, `λ₋ = −1` of Lemma 1. -/
def lam3 : Outcome3 → ℝ
  | .plus => 1
  | .zero => 0
  | .minus => -1

/-- The operator `K_{o_{k−1}}^{(k−1)} ⋯ K_{o_0}^{(0)}` of the outcome string `o` when the instruments
`K^{(0)}, …, K^{(k−1)}` are applied in this order. -/
noncomputable def seqOp {k : ℕ} {X : Type*} (K : Fin k → X → Matrix ι ι ℂ) (o : Fin k → X) :
    Matrix ι ι ℂ :=
  (List.ofFn fun j => K j (o j)).reverse.prod

/-- The unnormalized post-measurement state after observing the outcome string `o`. -/
noncomputable def seqPost {k : ℕ} {X : Type*} (ρ : Matrix ι ι ℂ) (K : Fin k → X → Matrix ι ι ℂ)
    (o : Fin k → X) : Matrix ι ι ℂ :=
  seqOp K o * ρ * (seqOp K o)ᴴ

/-- The Born-rule probability `Tr[K_{o_{k−1}} ⋯ K_{o_0} ρ K_{o_0}† ⋯ K_{o_{k−1}}†]` of the outcome
string `o` of the sequential measurement. -/
noncomputable def seqProb {k : ℕ} {X : Type*} (ρ : Matrix ι ι ℂ) (K : Fin k → X → Matrix ι ι ℂ)
    (o : Fin k → X) : ℝ :=
  (seqPost ρ K o).trace.re

/-- Estimator (3) (p. 10): `a = 1/w` on `+`, `−1/w` on `−`, `0` otherwise. -/
noncomputable def aVal (w : ℝ) : Outcome3 → ℝ
  | .plus => 1 / w
  | .zero => 0
  | .minus => -1 / w

/-- The per-copy sample mean `s = (a₁ + ⋯ + a_k)/k` of `k` repeated outcomes (proof of Lemma 2). -/
noncomputable def copyMean (w : ℝ) {k : ℕ} (o : Fin k → Outcome3) : ℝ :=
  (∑ j, aVal w (o j)) / k

/-- The estimate `O = (s⁽¹⁾ + ⋯ + s⁽ˢ⁾)/S` from the outcome array of `S` copies (proof of
Lemma 2). -/
noncomputable def arrayMean (w : ℝ) {S k : ℕ} (o : Fin S → Fin k → Outcome3) : ℝ :=
  (∑ s, copyMean w (o s)) / S

/-- The law of the outcome array when the same channel `K` is applied `k` times to each of `S`
independent copies of `ρ`: the product over copies of the sequential Born-rule laws. -/
noncomputable def repeatArrayProb {S k : ℕ} (ρ : Matrix ι ι ℂ) (K : Outcome3 → Matrix ι ι ℂ)
    (o : Fin S → Fin k → Outcome3) : ℝ :=
  ∏ s, seqProb ρ (fun _ : Fin k => K) (o s)

end ThermalShadow


