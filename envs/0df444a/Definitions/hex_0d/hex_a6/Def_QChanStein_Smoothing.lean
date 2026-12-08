-- Prove2me | Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing
-- name    : QChanStein_Smoothing
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:11.178581+00:00
-- url     : https://prove2.me/theorems/0da665a2-e72b-5b51-ac6e-399058e2bb74
-- title:
--   Choi sets $K_{\bullet,n}$ (3.1), modified smooth max-relative entropy $\widetilde D^\delta_{\max,\bullet}$ (3.3), parallel score $\Delta_n(\lambda)$ (4.2), $g_n$ (4.6), amplitude norm $\nu_k$ (5.2)
-- statement:
--   With the conventions of `QChanStein.Testers`:
--
--   * $P_n=\{J^{\mathcal C_1}\otimes\cdots\otimes J^{\mathcal C_n}:\mathcal C_i:A\to B\text{ CPTP}\}$ (`prodChoiSet`); $K_{\mathrm{all},n}=\{Q\ge0:\operatorname{Tr}_{B^n}Q=1_{A^n}\}$, $K_{\mathrm{aff},n}=\operatorname{aff}_{\mathbb R}(P_n)\cap\{Q\ge0\}$ (real affine hull), $K_{\mathrm{prod},n}=\operatorname{conv}(P_n)$, $K_{\mathrm{iid},n}=\operatorname{conv}\{(J^{\mathcal C})^{\otimes n}:\mathcal C\text{ CPTP}\}$ (3.1); `Kset s n` for $s\in\{\mathrm{all},\mathrm{aff},\mathrm{prod},\mathrm{iid}\}$.
--   * $\widetilde D^\delta_{\max,\bullet}(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})=\log\inf\{\lambda\ge0:N_n\le\lambda M_n+\delta Q,\ Q\in K_{\bullet,n}\}$, $+\infty$ if no finite $\lambda$ is feasible (3.3) (`modSmoothDmax`, in $[-\infty,+\infty]$).
--   * $\Delta_n(\lambda)=\max\{\operatorname{Tr}T(N_n-\lambda M_n):\sigma=\sigma^\dagger,\ \operatorname{Tr}\sigma=1,\ 0\le T\le\sigma\otimes1_{B^n}\}$ (4.2) (`Delta`).
--   * $g_n=\binom{n+d_A^2d_B^2-1}{n}$ (4.6) (`gFactor`), $d_A=|a|$, $d_B=|b|$.
--   * $\nu_k(X)=\|(\operatorname{Tr}_{B^k}XX^\dagger)^{1/2}\|_\infty$ (5.2) (`nu`), the operator norm.
--
--   **Formalization Note** `Delta` is the real supremum of the set of parallel scores; that set is nonempty ($T=0$) and bounded above by $1$ ($\operatorname{Tr}TN_n\le\operatorname{Tr}(\sigma\otimes1)N_n=\operatorname{Tr}\sigma=1$), and the paper's maximum is attained, so the supremum is the maximum. `modSmoothDmax` takes the infimum in $[0,\infty]$ (empty set $\mapsto\infty$, $\log\infty=+\infty$). The operator norm in `nu` is the norm of the Euclidean continuous linear map of the matrix.
-- source:
--   arXiv:2609.30268v1, (3.1)-(3.3), p. 6; (4.2), p. 9; (4.6), p. 10; (5.2), p. 12

import Mathlib
import Definitions.hex_f8.hex_4b.Def_QChanStein_Testers

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Kronecker

noncomputable section

open Classical

/-!
# Choi sets `K_{•,n}`, the modified smooth max-relative entropy, `Δ_n(λ)`, `g_n` and `ν_k`

Zhu–Wang, arXiv:2609.30268v1, (3.1)-(3.3) (p. 6), (4.2) (p. 9), (4.6) (p. 10), (5.2) (p. 12).

* `prodChoiSet n = P_n = {J^{C_1} ⊗ ⋯ ⊗ J^{C_n} : C_i CPTP}`;
  `Kall n = {Q ≥ 0 : Tr_{B^n} Q = 1_{A^n}}`, `Kaff n = aff_ℝ(P_n) ∩ {Q ≥ 0}` (real affine hull),
  `Kprod n = conv(P_n)`, `Kiid n = conv{(J^C)^{⊗n} : C CPTP}` (3.1).
* `modSmoothDmax • δ n N M = log inf{λ ≥ 0 : N_n ≤ λ M_n + δ Q, Q ∈ K_{•,n}}` (3.3), in `EReal`,
  `+∞` when no finite `λ` is feasible.
* `Delta n λ N M = Δ_n(λ) = max {Tr T(N_n − λ M_n) : σ = σ†, Tr σ = 1, 0 ≤ T ≤ σ ⊗ 1_{B^n}}`
  (4.2), the best score `a − λ b` of a parallel test; taken as the supremum of the (nonempty,
  bounded) set of scores.
* `gFactor a b n = binom(n + d_A² d_B² − 1, n)` (4.6).
* `nu X = ‖(Tr_{B^k} X X†)^{1/2}‖_∞` (5.2), the operator norm.
-/

namespace QChanStein

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- `P_n = {J^{C_1} ⊗ ⋯ ⊗ J^{C_n} : C_1, …, C_n : A → B CPTP}` (p. 6). -/
def prodChoiSet (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (n : ℕ) :
    Set (Matrix (Idx a b n) (Idx a b n) ℂ) :=
  {X | ∃ C : Fin n → MatrixMap a b ℂ, (∀ i, IsCPTP (C i)) ∧ X = prodChoi C}

/-- `K_{all,n} = {Q ≥ 0 : Tr_{B^n} Q = 1_{A^n}}`: Choi operators of channels `A^n → B^n` (3.1). -/
def Kall (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (n : ℕ) :
    Set (Matrix (Idx a b n) (Idx a b n) ℂ) :=
  {Q | Q.PosSemidef ∧ ptraceB Q = 1}

/-- `K_{aff,n} = aff_ℝ(P_n) ∩ {Q ≥ 0}` (3.1), with the real affine hull. -/
def Kaff (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (n : ℕ) :
    Set (Matrix (Idx a b n) (Idx a b n) ℂ) :=
  {Q | Q ∈ affineSpan ℝ (prodChoiSet a b n) ∧ Q.PosSemidef}

/-- `K_{prod,n} = conv(P_n)` (3.1). -/
def Kprod (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (n : ℕ) :
    Set (Matrix (Idx a b n) (Idx a b n) ℂ) :=
  convexHull ℝ (prodChoiSet a b n)

/-- `K_{iid,n} = conv{(J^C)^{⊗n} : C : A → B CPTP}` (3.1). -/
def Kiid (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (n : ℕ) :
    Set (Matrix (Idx a b n) (Idx a b n) ℂ) :=
  convexHull ℝ {X | ∃ C : MatrixMap a b ℂ, IsCPTP C ∧ X = choiPow C n}

/-- The four smoothing sets `• ∈ {all, aff, prod, iid}`. -/
inductive SmoothSet
  | all
  | aff
  | prod
  | iid

/-- `K_{•,n}`. -/
def Kset (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    SmoothSet → (n : ℕ) → Set (Matrix (Idx a b n) (Idx a b n) ℂ)
  | .all => Kall a b
  | .aff => Kaff a b
  | .prod => Kprod a b
  | .iid => Kiid a b

/-- The modified smooth max-relative entropy (3.3):
`D̃^δ_{max,•}(N^{⊗n}‖M^{⊗n}) = log inf{λ ≥ 0 : N_n ≤ λ M_n + δ Q, Q ∈ K_{•,n}}`, with value
`+∞` if no finite `λ` is feasible (`inf ∅ = ∞`, `log ∞ = +∞`). -/
def modSmoothDmax (s : SmoothSet) (δ : ℝ) (n : ℕ) (N M : MatrixMap a b ℂ) : EReal :=
  ENNReal.log (⨅ (l : ℝ) (_ : 0 ≤ l ∧ ∃ Q ∈ Kset a b s n,
      (l • choiPow M n + δ • Q - choiPow N n).PosSemidef), ENNReal.ofReal l)

/-- The optimal parallel score (4.2):
`Δ_n(λ) = max {Tr T(N_n − λ M_n) : σ = σ†, Tr σ = 1, 0 ≤ T ≤ σ ⊗ 1_{B^n}}`. The set of scores is
nonempty (`T = 0`) and bounded above by `1`; the maximum is its supremum. -/
def Delta (n : ℕ) (l : ℝ) (N M : MatrixMap a b ℂ) : ℝ :=
  sSup {s : ℝ | ∃ (σ : Matrix (Fin n → a) (Fin n → a) ℂ) (T : Matrix (Idx a b n) (Idx a b n) ℂ),
    σ.IsHermitian ∧ σ.trace = 1 ∧ T.PosSemidef ∧
    (σ ⊗ₖ (1 : Matrix (Fin n → b) (Fin n → b) ℂ) - T).PosSemidef ∧
    s = (T * (choiPow N n - l • choiPow M n)).trace.re}

/-- `g_n = binom(n + d_A² d_B² − 1, n)` (4.6), `d_A = |a|`, `d_B = |b|`. -/
def gFactor (a b : Type) [Fintype a] [Fintype b] (n : ℕ) : ℕ :=
  Nat.choose (n + Fintype.card a ^ 2 * Fintype.card b ^ 2 - 1) n

/-- The amplitude norm (5.2): `ν_k(X) = ‖(Tr_{B^k} X X†)^{1/2}‖_∞`, the operator norm of the
square root of the partial trace over the output factor. -/
def nu {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Matrix (α × β) (α × β) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (msqrt (ptraceB (X * Xᴴ)))‖

end QChanStein


