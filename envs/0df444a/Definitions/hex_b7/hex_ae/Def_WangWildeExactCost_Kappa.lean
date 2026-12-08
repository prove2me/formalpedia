-- Prove2me | Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
-- name    : WangWildeExactCost_Kappa
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:11.470691+00:00
-- url     : https://prove2.me/theorems/b7ae1f4f-3b39-55d3-93ab-419a5db86709
-- title:
--   κ-entanglement of states (Def. 1) and channels (Def. 2), dual programs (4), (86), amortized κ-entanglement (Def. 3), logarithmic negativity (9)
-- statement:
--   All values lie in $[-\infty,\infty]$ (`EReal`), with $\inf\emptyset=+\infty$, $\sup\emptyset=-\infty$, $\log_2 0=-\infty$.
--
--   * (Definition 1, Eq. (1), p. 3) $E_\kappa(\rho_{AB})=\inf_{S\ge0}\{\log_2\operatorname{Tr}S:-S^{T_B}\le\rho^{T_B}\le S^{T_B}\}$.
--   * (Eq. (4), p. 4) $E^{\rm dual}_\kappa(\rho)=\sup\{\log_2\operatorname{Tr}\rho(V-W):V^{T_B},W^{T_B}\ge0,\ V+W\le 1\}$ over bounded self-adjoint $V,W$.
--   * $\|\operatorname{Tr}_BQ\|_\infty\in[0,\infty]$ for $Q\ge0$: the supremum of $\langle z|\operatorname{Tr}_BQ|z\rangle=\sum_b\langle z\otimes b|Q|z\otimes b\rangle$ over finitely supported unit vectors $z$.
--   * (Definition 2, Eq. (45), p. 7) $E_\kappa(N_{A\to B})=\inf_{Q_{AB}\ge0}\{\log_2\|\operatorname{Tr}_BQ\|_\infty:-Q^{T_B}\le(J^N)^{T_B}\le Q^{T_B}\}$.
--   * (Eq. (86), p. 10) $E^{\rm dual}_\kappa(N)=\sup\{\log_2\operatorname{Tr}J^N(V-W):V^{T_B},W^{T_B}\ge0,\ \rho_A\text{ a state},\ V+W\le\rho_A\otimes1_B\}$.
--   * (Definition 3, Eq. (73), p. 9) $E^A_\kappa(N)=\sup_{\rho_{A'AB'}}[E_\kappa(N(\rho_{A'AB'}))-E_\kappa(\rho_{A'AB'})]$ over all separable $A',B'$ and states $\rho$ (Alice $A'A$, Bob $B'$); the difference is taken in `EReal`, so a state with $E_\kappa(\rho)=+\infty$ contributes $-\infty$.
--   * (Eq. (9), p. 4) $E_N(\rho)=\log_2\|\rho^{T_B}\|_1$ ($\|\cdot\|_1=+\infty$ off trace class).
--
--   **Formalization Note** The supremum in Definition 3 is over countable index types $A',B'$. The paper's difference (73) is undefined when $E_\kappa(\rho)=+\infty$; such states contribute $-\infty$ here. The operators $V,W$ of the dual programs are bounded self-adjoint kernels.
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Definitions 1-3, Eqs. (1), (4), (9), (45), (73), (86), pp. 3-10

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels

/-!
# κ-entanglement of states and channels, their duals, amortized κ-entanglement, logarithmic negativity

X. Wang and M. M. Wilde, arXiv:1809.09592v2: Definition 1 (Eq. (1), p. 3), Eq. (4) (p. 4),
Eq. (9) (p. 4), Definition 2 (Eq. (45), p. 7), Definition 3 (Eq. (73), p. 9), Eq. (86) (p. 10).

All quantities take values in `EReal = [−∞, ∞]`; the infimum of an empty set is `+∞`, the
supremum of an empty set is `−∞`, and `log₂ 0 = −∞` (`log2E`).

* `kappaState ρ = inf_{S ≥ 0} {log₂ Tr S : −S^{T_B} ≤ ρ^{T_B} ≤ S^{T_B}}` (Eq. (1)).
* `kappaDualState ρ = sup {log₂ Tr ρ(V − W) : V^{T_B}, W^{T_B} ≥ 0, V + W ≤ 1}` (Eq. (4)), `V, W`
  bounded self-adjoint operators.
* `partialTraceNorm Q = ‖Tr_B Q‖_∞ ∈ [0, ∞]` for positive `Q`, the supremum of
  `⟨z|Tr_B Q|z⟩ = Σ_b ⟨z ⊗ b|Q|z ⊗ b⟩` over finitely supported unit vectors `z`.
* `kappaChannel N = inf_{Q ≥ 0} {log₂ ‖Tr_B Q‖_∞ : −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B}}` (Eq. (45)).
* `kappaDualChannel N` (Eq. (86)), `amortizedKappa N` (Eq. (73)), `logNeg ρ = log₂ ‖ρ^{T_B}‖₁`
  (Eq. (9), the published nuclear `traceSize`, `+∞` off trace class).
-/

noncomputable section

open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel traceSize)

namespace WangWildeExactCost

attribute [local instance] Classical.propDecidable

/-- **Definition 1** (Eq. (1), p. 3): the κ-entanglement of a bipartite state `ρ_{AB}`,
`E_κ(ρ) = inf_{S ≥ 0} {log₂ Tr S : −S^{T_B} ≤ ρ^{T_B} ≤ S^{T_B}}` (`+∞` if no `S` is feasible). -/
def kappaState {α β : Type} (ρ : Op (α × β)) : EReal :=
  ⨅ (S : Op (α × β)) (_ : IsPSD S ∧ KLE (-ptB S) (ptB ρ) ∧ KLE (ptB ρ) (ptB S)),
    log2E (traceE S)

/-- Eq. (4) (p. 4): the dual program
`E_κ^dual(ρ) = sup {log₂ Tr ρ(V − W) : V^{T_B}, W^{T_B} ≥ 0, V + W ≤ 1}` over bounded
self-adjoint `V, W` (`log₂` of a nonpositive number is `−∞`). -/
def kappaDualState {α β : Type} (ρ : Op (α × β)) : EReal :=
  ⨆ (V : Op (α × β)) (W : Op (α × β))
    (_ : IsBoundedHerm V ∧ IsBoundedHerm W ∧ IsPSD (ptB V) ∧ IsPSD (ptB W) ∧
      KLE (V + W) (idOp (α × β))),
    log2E (ENNReal.ofReal (traceProd ρ (V - W)).re)

/-- `‖Tr_B Q‖_∞ ∈ [0, ∞]` for a positive kernel `Q` on `α × β`: the supremum over finite
`s ⊆ α` and unit vectors `z` supported on `s` of `⟨z|Tr_B Q|z⟩ = Σ_b ⟨z ⊗ b|Q|z ⊗ b⟩`. -/
def partialTraceNorm {α β : Type} (Q : Op (α × β)) : ℝ≥0∞ :=
  ⨆ (s : Finset α) (z : α → ℂ) (_ : ∑ a ∈ s, ‖z a‖ ^ 2 = 1),
    ∑' b, ENNReal.ofReal (∑ a ∈ s, ∑ a' ∈ s, star (z a) * Q (a, b) (a', b) * z a').re

/-- **Definition 2** (Eq. (45), p. 7): the κ-entanglement of a channel `N_{A→B}`,
`E_κ(N) = inf_{Q_{AB} ≥ 0} {log₂ ‖Tr_B Q‖_∞ : −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B}}`. -/
def kappaChannel {A B : Type} (N : Op A → Op B) : EReal :=
  ⨅ (Q : Op (A × B))
    (_ : IsPSD Q ∧ KLE (-ptB Q) (ptB (choi N)) ∧ KLE (ptB (choi N)) (ptB Q)),
    log2E (partialTraceNorm Q)

/-- Eq. (86) (p. 10): the dual program for a channel,
`E_κ^dual(N) = sup {log₂ Tr J^N(V − W) : V^{T_B}, W^{T_B} ≥ 0, ρ_A ≥ 0, Tr ρ_A = 1,
V + W ≤ ρ_A ⊗ 1_B}` over bounded self-adjoint `V, W`. -/
def kappaDualChannel {A B : Type} (N : Op A → Op B) : EReal :=
  ⨆ (V : Op (A × B)) (W : Op (A × B)) (ρ : Op A)
    (_ : IsBoundedHerm V ∧ IsBoundedHerm W ∧ IsPSD (ptB V) ∧ IsPSD (ptB W) ∧ IsDensity ρ ∧
      KLE (V + W) (fun p q => ρ p.1 q.1 * idOp B p.2 q.2)),
    log2E (ENNReal.ofReal (traceProd (choi N) (V - W)).re)

/-- **Definition 3** (Eq. (73), p. 9): the amortized κ-entanglement
`E_κ^A(N) = sup_{ρ_{A'AB'}} [E_κ(N(ρ_{A'AB'})) − E_κ(ρ_{A'AB'})]` over all separable `A'`, `B'`
(countable index types) and states `ρ` of Alice's `A' A` and Bob's `B'`; the difference is in
`EReal`, so a state with `E_κ(ρ) = +∞` contributes `−∞`. -/
def amortizedKappa {A B : Type} (N : Op A → Op B) : EReal :=
  ⨆ (A' : Type) (B' : Type) (_ : Countable A') (_ : Countable B') (ρ : Op ((A' × A) × B'))
    (_ : IsDensity ρ),
    kappaState (applyMid N ρ) - kappaState ρ

/-- Eq. (9) (p. 4): logarithmic negativity `E_N(ρ) = log₂ ‖ρ^{T_B}‖₁` (`‖·‖₁ = +∞` off trace
class). -/
def logNeg {α β : Type} (ρ : Op (α × β)) : EReal := log2E (traceSize (ptB ρ))

end WangWildeExactCost


