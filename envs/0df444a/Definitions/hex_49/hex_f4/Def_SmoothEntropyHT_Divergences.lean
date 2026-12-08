-- Prove2me | Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences
-- name    : SmoothEntropyHT_Divergences
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:19.636233+00:00
-- url     : https://prove2.me/theorems/49f42bc0-554b-5177-a6f6-41d185368d4a
-- title:
--   Fidelity, $d_{op}$, $D_{\max}$, the smooth max-relative entropy $D^\varepsilon_{\max}$ (Definition 2), relative and Petz–Rényi entropies
-- statement:
--   Finite-dimensional Hilbert spaces are $\mathbb C^d$ for finite types $d$; operators are $d\times d$ complex matrices; logarithms are base $2$ (p. 4).
--
--   * A **state** (density operator) is a positive semidefinite operator of trace one (p. 3).
--   * The **fidelity** of $\rho,\sigma\ge0$ is $F(\rho,\sigma)=\operatorname{Tr}\sqrt{\sqrt\rho\,\sigma\sqrt\rho}$, and the **distance of optimal purifications** is $d_{op}(\rho,\sigma)=\sqrt{(\operatorname{Tr}\rho+\operatorname{Tr}\sigma)^2/4-F(\rho,\sigma)^2}$, which is $\sqrt{1-F^2}$ on states (p. 3).
--   * **Definition 2.** $D_{\max}(\rho\|\sigma)=\inf\{\gamma\in\mathbb R:\rho\le2^\gamma\sigma\}$ ($+\infty$ if no $\gamma$ works). For $0\le\varepsilon\le1$, a state $\rho$ and $\sigma\ge0$, $D^\varepsilon_{\max}(\rho\|\sigma)=\min_{\bar\rho\in B_\varepsilon(\rho)}D_{\max}(\bar\rho\|\sigma)$ over the ball of **normalized** states $B_\varepsilon(\rho)=\{\bar\rho\ge0,\operatorname{Tr}\bar\rho=1,d_{op}(\bar\rho,\rho)\le\varepsilon\}$ (5).
--   * **Eq. (3)** and p. 4: $D(\rho\|\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)$ and the Petz–Rényi $D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log\operatorname{Tr}\rho^\alpha\sigma^{1-\alpha}$ ($\alpha>1$) when $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, and $+\infty$ otherwise.
--   * Auxiliary: positive part $A_+$, powers $A^t$, $\sqrt A$, $\log A$ by the functional calculus; partial traces; tensor powers $\rho^{\otimes n}$ on $\mathbb C^{(\mathrm{Fin}\,n\to d)}$; the regrouping $(H_A\otimes H_B)^{\otimes n}\cong H_A^{\otimes n}\otimes H_B^{\otimes n}$; and the classical-quantum operator $\sum_xp_x|x\rangle\langle x|\otimes\rho_x$ with the standard basis $|x\rangle$ (Eqs. (7), (27)).
--
--   **Formalization Note** Divergences take values in `EReal`: $D_{\max}$ is the infimum over real $\gamma$ ($\inf\emptyset=+\infty$, and $-\infty$ for $\rho=0$), and `elog2` sends $0$ to $-\infty$. The paper's minimum in Definition 2 is written as an infimum (it is attained by compactness). $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ is `SuppLE`, the kernel inclusion $\ker\sigma\subseteq\ker\rho$. Functional calculus is Mathlib's `cfc`: powers use `Real.rpow` with $0^t=0$ for $t\ne0$, so $\sigma^{1-\alpha}$ and $\sigma^{-1/2}$ are generalized inverse powers on $\operatorname{supp}\sigma$; $\log_2$ is $0$ on the kernel, which together with the support condition gives the convention $0\log0=0$. No published definition is reused: the platform's smoothed max-relative entropies smooth over subnormalized states with the purified or trace distance (rule 9 of the captain brief), while Definition 2 smooths over normalized states in the $d_{op}$-ball.
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Sec. II, Definition 2 and Eqs. (3), (5), (7), pp. 3–5

import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-!
# Operators, fidelity, `d_op`, (smoothed) max-relative entropy, Petz–Rényi and relative entropy

Datta, Mosonyi, Hsieh, Brandão, *A smooth entropy approach to quantum hypothesis testing and the
classical capacity of quantum channels*, arXiv:1106.3089v4, Sec. II, pp. 3–4 (Definition 2,
Eq. (3), Eq. (5)).

Finite-dimensional Hilbert spaces are `ℂ^d` for finite types `d`; operators are `Matrix d d ℂ`.
Logarithms are base 2 throughout (p. 4). Every divergence takes values in `EReal`, so that `+∞`
(no admissible `γ`, support violation) and `log 0 = −∞` are values, never junk.
-/

variable {d e : Type} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

/-- `D(H) ⊂ B(H)+`: a density operator (state) is positive semidefinite with trace one (p. 3). -/
def IsDensity (ρ : Matrix d d ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The real trace `Tr A` of an operator (the real part; for Hermitian `A` the trace is real). -/
noncomputable def rtr (A : Matrix d d ℂ) : ℝ := (Matrix.trace A).re

/-- Logarithm to base 2 with values in `EReal`: `log₂ x` for `x > 0` and `log 0 = −∞`
(also `−∞` for the never-used `x < 0`). -/
noncomputable def elog2 (x : ℝ) : EReal :=
  if 0 < x then ((Real.logb 2 x : ℝ) : EReal) else ⊥

/-- `supp ρ ⊆ supp σ` for positive semidefinite `ρ, σ`: equivalently `ker σ ⊆ ker ρ`. -/
def SuppLE (ρ σ : Matrix d d ℂ) : Prop :=
  ∀ v : d → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

/-- The power `A^t` of a positive semidefinite operator by the functional calculus, with
`0^t = 0` for `t ≠ 0` (Mathlib's `Real.rpow`): for `t < 0` this is the generalized inverse power
on the support, as in `σ^{1−α}` (p. 4) and `σ^{−1/2}` (p. 8). -/
noncomputable def rpowM (A : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ => x ^ t) A

/-- The square root `√A` of a positive semidefinite operator. -/
noncomputable def sqrtM (A : Matrix d d ℂ) : Matrix d d ℂ :=
  cfc Real.sqrt A

/-- The base-2 logarithm `log A` of a positive semidefinite operator, taken on its support
(`log₂ 0 := 0` on the kernel, Mathlib's `Real.logb`); in `Tr ρ(log ρ − log σ)` with
`supp ρ ⊆ supp σ` this is the usual convention `0 log 0 = 0`. -/
noncomputable def log2M (A : Matrix d d ℂ) : Matrix d d ℂ :=
  cfc (fun x : ℝ => Real.logb 2 x) A

/-- The positive part `A₊ = A{A > 0}` of a self-adjoint operator (p. 3). -/
noncomputable def posPart (A : Matrix d d ℂ) : Matrix d d ℂ :=
  cfc (fun x : ℝ => max x 0) A

/-- Fidelity `F(ρ, σ) = Tr √(√ρ σ √ρ)` of positive semidefinite operators (p. 3). -/
noncomputable def fidelity (ρ σ : Matrix d d ℂ) : ℝ :=
  rtr (sqrtM (sqrtM ρ * σ * sqrtM ρ))

/-- The distance of optimal purifications on `B(H)+` (p. 3),
`d_op(ρ, σ) = √((Tr ρ + Tr σ)²/4 − F(ρ, σ)²)`; on states `d_op = √(1 − F²)` (2). -/
noncomputable def dop (ρ σ : Matrix d d ℂ) : ℝ :=
  Real.sqrt ((rtr ρ + rtr σ) ^ 2 / 4 - fidelity ρ σ ^ 2)

/-- Definition 2 (p. 4): the max-relative entropy `D_max(ρ‖σ) = inf {γ : ρ ≤ 2^γ σ}` over real
`γ`, as an `EReal` (`+∞` when no `γ` works, i.e. `supp ρ ⊄ supp σ`; `−∞` for `ρ = 0`). -/
noncomputable def Dmax (ρ σ : Matrix d d ℂ) : EReal :=
  sInf {x : EReal | ∃ γ : ℝ, x = (γ : EReal) ∧ (((2 : ℝ) ^ γ) • σ - ρ).PosSemidef}

/-- Eq. (5) (p. 4): the `ε`-ball `B_ε(ρ) = {ρ̄ ≥ 0, Tr ρ̄ = 1, d_op(ρ̄, ρ) ≤ ε}` of normalized
states around `ρ` with respect to `d_op`. -/
def smoothBall (ε : ℝ) (ρ : Matrix d d ℂ) : Set (Matrix d d ℂ) :=
  {ρbar | IsDensity ρbar ∧ dop ρbar ρ ≤ ε}

/-- Definition 2 (p. 4): the `ε`-smooth max-relative entropy
`D^ε_max(ρ‖σ) = min_{ρ̄ ∈ B_ε(ρ)} D_max(ρ̄‖σ)`, written as the infimum (the paper's minimum is
attained by compactness, so the value is the same). -/
noncomputable def Dsmooth (ε : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  sInf ((fun ρbar => Dmax ρbar σ) '' smoothBall ε ρ)

open Classical in
/-- Eq. (3) (p. 4): the relative entropy `D(ρ‖σ) = Tr ρ(log ρ − log σ)` (base 2) if
`supp ρ ⊆ supp σ`, and `+∞` otherwise. -/
noncomputable def relEnt (ρ σ : Matrix d d ℂ) : EReal :=
  if SuppLE ρ σ then ((rtr (ρ * (log2M ρ - log2M σ)) : ℝ) : EReal) else ⊤

open Classical in
/-- p. 4: the (Petz) Rényi `α`-relative entropy
`D_α(ρ‖σ) = (1/(α−1)) log Tr ρ^α σ^{1−α}` if `supp ρ ⊆ supp σ` and `+∞` otherwise
(`σ^{1−α}` on the support of `σ`; `log 0 = −∞`). -/
noncomputable def renyiRelEnt (α : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  if SuppLE ρ σ then (((1 / (α - 1) : ℝ)) : EReal) * elog2 (rtr (rpowM ρ α * rpowM σ (1 - α)))
  else ⊤

/-- The partial trace over the first factor, `ρ_B = Tr_A ρ_{AB}`. -/
def ptraceA (ρ : Matrix (d × e) (d × e) ℂ) : Matrix e e ℂ :=
  fun i j => ∑ k, ρ (k, i) (k, j)

/-- The partial trace over the second factor, `ρ_A = Tr_B ρ_{AB}`. -/
def ptraceB (ρ : Matrix (d × e) (d × e) ℂ) : Matrix d d ℂ :=
  fun i j => ∑ k, ρ (i, k) (j, k)

/-- The `n`-fold tensor power `ρ^{⊗n}` on `H^{⊗n} = ℂ^{(Fin n → d)}`. -/
def tensorPow (n : ℕ) (ρ : Matrix d d ℂ) : Matrix (Fin n → d) (Fin n → d) ℂ :=
  fun i j => ∏ k, ρ (i k) (j k)

/-- The canonical identification `(H_A ⊗ H_B)^{⊗n} ≅ H_A^{⊗n} ⊗ H_B^{⊗n}`, used to compare
`ρ_{AB}^{⊗n}` with `σ_A^{⊗n} ⊗ ω_n` (Lemma 8). -/
def regroup (n : ℕ) (A : Matrix ((Fin n → d) × (Fin n → e)) ((Fin n → d) × (Fin n → e)) ℂ) :
    Matrix (Fin n → d × e) (Fin n → d × e) ℂ :=
  A.submatrix (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => d) (fun _ => e))
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => d) (fun _ => e))

/-- The classical-quantum operator `Σ_x p_x |x⟩⟨x| ⊗ ρ_x` on `K ⊗ H` with `{|x⟩}` the standard
orthonormal basis of `K = ℂ^ι` (Eq. (7), p. 5; Eq. (27), p. 10). -/
noncomputable def cqOp {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (ρ : ι → Matrix d d ℂ) : Matrix (ι × d) (ι × d) ℂ :=
  ∑ x, ((p x : ℝ) : ℂ) • (Matrix.single x x (1 : ℂ) ⊗ₖ ρ x)

end SmoothEntropyHT


