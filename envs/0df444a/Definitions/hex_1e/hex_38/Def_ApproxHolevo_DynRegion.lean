-- Prove2me | Definitions.hex_1e.hex_38.Def_ApproxHolevo_DynRegion
-- name    : ApproxHolevo_DynRegion
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:29.911982+00:00
-- url     : https://prove2.me/theorems/1e388463-373c-56f2-816c-3a199bca4b90
-- title:
--   Dynamic capacity region $\mathcal C_{CQE}$ (formula (17)) and the $\varepsilon$-enlarged regions of Theorem III.16
-- statement:
--   Rates $(C,Q,E)\in\mathbb R^3$. For a channel $\mathcal K:A'\to B$ and a cq state $\sigma_{XAB}=\sum_xp_X(x)|x\rangle\langle x|_X\otimes\mathcal K_{A'\to B}(\varphi^x_{AA'})$ with pure $\varphi^x$ and $A\cong A'$, $\mathcal C^{(1)}_{CQE}(\mathcal K,\sigma)$ is the set of rates with
--   $$C+2Q\le I(AX;B)_\sigma,\quad Q+E\le I(A\rangle BX)_\sigma,\quad C+Q+E\le I(X;B)_\sigma+I(A\rangle BX)_\sigma.$$
--   $\mathcal C^{(1)}_{CQE}(\mathcal K)=\overline{\bigcup_\sigma\mathcal C^{(1)}_{CQE}(\mathcal K,\sigma)}$, and the dynamic capacity region is formula (17):
--   $$\mathcal C_{CQE}(\mathcal N)=\overline{\bigcup_{k\ge1}\tfrac1k\mathcal C^{(1)}_{CQE}(\mathcal N^{\otimes k})},$$
--   with inputs on $A'^k$ (reference $A^k$). For Theorem III.16: $f_1(\varepsilon)=2\varepsilon\log|B|+g(\varepsilon)$ (18), $f_2(\varepsilon)=2\varepsilon\log|B|+g(\varepsilon)+2\sqrt{2\varepsilon}\log|E|+g(\sqrt{2\varepsilon})$ (19); $\mathcal C^{(1)}_{CQE}(\mathcal M,\tau,\varepsilon)$ adds $f_1(\varepsilon),f_2(\varepsilon),f_2(\varepsilon)$ to the three right-hand sides (all evaluated at $\tau$), and $\mathcal C^{(1)}_{CQE}(\mathcal M,\varepsilon)=\overline{\bigcup_\tau\mathcal C^{(1)}_{CQE}(\mathcal M,\tau,\varepsilon)}$.
--
--   **Formalization Note** Formula (17) is the statement of the quoted Theorem III.15 ([49, 51]); the paper uses it as the region, and it is taken here as the definition of $\mathcal C_{CQE}(\mathcal N)$ (operational codes are not formalized). Alphabets are $\{0,\dots,m-1\}$ for every $m$. The closures are in the product topology of $\mathbb R^3$.
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Theorem III.15, Eq. (17), pp. 10-11; Theorem III.16, Eqs. (18)-(19), p. 11

import Mathlib
import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_55.hex_82.Def_ApproxHolevo_Entropic

/-!
# The dynamic (triple trade-off) capacity region and its `ε`-enlarged single-letter outer region

arXiv:1709.01111v3: formula (17) of Theorem III.15 (pp. 10-11), used as the definition of
`C_CQE(N)`, and the regions `C^(1)_CQE(M, τ, ε)`, `C^(1)_CQE(M, ε)` and `f₁`, `f₂` of
Theorem III.16, Eqs. (18)-(19) (p. 11). A rate triple `(C, Q, E)` is an element of `ℝ × ℝ × ℝ`
(classical, quantum, entanglement rate), with the product topology.
-/

noncomputable section

namespace ApproxHolevo

open Matrix
open scoped ComplexOrder

/-- The cq state `σ_{XAB} = ∑ₓ p(x)|x⟩⟨x|_X ⊗ K_{A'→B}(φˣ_{AA'})` for inputs `φˣ` on `A ⊗ A'`
with `A ≅ A'` (here both `α`, the reference first). -/
def cqOut {α β : Type} [Fintype α] [DecidableEq α] (K : Matrix α α ℂ → Matrix β β ℂ) {m : ℕ}
    (p : Fin m → ℝ) (φ : Fin m → Matrix (α × α) (α × α) ℂ) :
    Matrix (Fin m × (α × β)) (Fin m × (α × β)) ℂ :=
  cqState p (fun x => idTensor K (φ x))

/-- The state-dependent region, enlarged by `c₁, c₂, c₃`: all `(C, Q, E)` with
`C + 2Q ≤ I(AX;B)_σ + c₁`, `Q + E ≤ I(A⟩BX)_σ + c₂`, `C + Q + E ≤ I(X;B)_σ + I(A⟩BX)_σ + c₃`. -/
def rateRegion {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (σ : Matrix (X × (A × B)) (X × (A × B)) ℂ) (c₁ c₂ c₃ : ℝ) :
    Set (ℝ × ℝ × ℝ) :=
  {v | v.1 + 2 * v.2.1 ≤ mutInfAX_B σ + c₁ ∧ v.2.1 + v.2.2 ≤ cohA_BX σ + c₂ ∧
    v.1 + v.2.1 + v.2.2 ≤ mutInfX_B σ + cohA_BX σ + c₃}

/-- The one-shot region `C^(1)_CQE(K)`: the closure of the union over all cq states `σ`
(finite alphabets `Fin m`, probability vectors `p`, pure `φˣ_{AA'}`) of the state-dependent
regions `C^(1)_CQE(K, σ)` (p. 10). -/
def oneShotRegion {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (K : Matrix α α ℂ → Matrix β β ℂ) : Set (ℝ × ℝ × ℝ) :=
  closure (⋃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Matrix (α × α) (α × α) ℂ)
    (_ : IsProbVec p ∧ ∀ x, IsPureState (φ x)), rateRegion (cqOut K p φ) 0 0 0)

/-- The dynamic capacity region `C_CQE(N) = closure (⋃_{k ≥ 1} (1/k) C^(1)_CQE(N^{⊗k}))`,
formula (17) (inputs on `A'^k`, reference `A^k`). -/
def dynRegion {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Matrix A A ℂ → Matrix B B ℂ) : Set (ℝ × ℝ × ℝ) :=
  closure (⋃ (k : ℕ) (_ : 1 ≤ k),
    (fun v : ℝ × ℝ × ℝ => ((k : ℝ)⁻¹) • v) '' oneShotRegion (chanPow k N))

/-- `f₁(ε) = 2ε log |B| + g(ε)` (Eq. (18)), with `dB = |B|`. -/
def f1 (dB ε : ℝ) : ℝ :=
  2 * ε * Real.logb 2 dB + g ε

/-- `f₂(ε) = 2ε log |B| + g(ε) + 2√(2ε) log |E| + g(√(2ε))` (Eq. (19)), with `dB = |B|`,
`dE = |E|`; `g` is formula (8). -/
def f2 (dB dE ε : ℝ) : ℝ :=
  2 * ε * Real.logb 2 dB + g ε + 2 * Real.sqrt (2 * ε) * Real.logb 2 dE + g (Real.sqrt (2 * ε))

/-- The region `C^(1)_CQE(M, ε) = closure (⋃_τ C^(1)_CQE(M, τ, ε))` of Theorem III.16, where
`C^(1)_CQE(M, τ, ε)` is the set of `(C, Q, E)` with `C + 2Q ≤ I(AX;B)_τ + f₁(ε)`,
`Q + E ≤ I(A⟩BX)_τ + f₂(ε)`, `C + Q + E ≤ I(X;B)_τ + I(A⟩BX)_τ + f₂(ε)`, for the cq states
`τ = ∑ₓ p(x)|x⟩⟨x| ⊗ M_{A'→B}(φˣ_{AA'})` with pure `φˣ`; `dB = |B|`, `dE = |E|`. -/
def approxRegion {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix α α ℂ → Matrix β β ℂ) (dB dE ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  closure (⋃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Matrix (α × α) (α × α) ℂ)
    (_ : IsProbVec p ∧ ∀ x, IsPureState (φ x)),
      rateRegion (cqOut M p φ) (f1 dB ε) (f2 dB dE ε) (f2 dB dE ε))

end ApproxHolevo


