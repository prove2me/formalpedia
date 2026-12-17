-- Prove2me | Definitions.hex_2e.hex_05.Def_EqTransfers_Algorithm1
-- name    : EqTransfers_Algorithm1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:03:17.127585+00:00
-- url     : https://prove2.me/theorems/2e051cdb-3b7e-5917-90cf-a2dde052c822
-- title:
--   Algorithm 1 (Learning Dynamics) and the law of its sampled actions
-- statement:
--   Algorithm 1 on a polymatrix game $(N(\cdot),U_{\cdot,\cdot})$ with learning rate $\eta$, exploration $\gamma$ and $T$ rounds:
--
--   1. $\pi^{e}_i=(1-\gamma)\pi_i+\frac{\gamma}{|A_i|}\mathbf 1$ (`explore`).
--   2. $\tilde p_{i\to j}=U_{i,j}(a_i,a_j)-\min_{\hat a_j}U_{i,j}(a_i,\hat a_j)$ (6.1) (`edgePayment`).
--   3. $\tilde u_i(a_i)=\frac{1}{\pi^e_i(a^{(t)}_i)}\sum_{j\in N(i)}\big(U_{i,j}(a^{(t)}_i,a^{(t)}_j)+\tilde p_{j\to i}\big)$ if $a_i=a^{(t)}_i$, else $0$ (6.2) (`estimate`).
--   4. $\pi^{(t+1)}_i=\mathrm{Proj}_{\Delta_{A_i}}(\pi^{(t)}_i+\eta\tilde u^{(t)}_i)$ (6.3) (`alg1Step`), from the uniform $\pi^{(1)}$.
--   5. A run is a history $w=(a^{(1)},\dots,a^{(T)})$, and `alg1Pi … T w t` $=\pi^{(t)}$ along it. Its probability is $\prod_{t=1}^T\prod_i\pi^{e,(t)}_i(a^{(t)}_i)$ (`alg1Prob`): each round's actions are drawn independently from the current exploration policy.
--   6. `alg1Expect … T F` $=\sum_w \Pr(w)F(w)$ is the expectation over the sampled actions.
--
--   **Formalization Note** The algorithm box does not restate $\pi^{(1)}$; the uniform start of (5.3) is used. Values of `alg1Pi` outside $1\le t\le T+1$ are never used.
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Algorithm 1, (6.1)–(6.3), p. 16

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_ca.hex_e2.Def_EqTransfers_PGA

namespace EqTransfers

/-!
# Algorithm 1 (Learning Dynamics) and the law of its sampled actions

Liu, Farina and Ozdaglar, *Equilibrium with Internal Transfers*, arXiv:2606.20960v1,
Algorithm 1, (6.1)–(6.3), p. 16.

**Formalization Note.**
* The game is a polymatrix game given by neighbour sets `nbr` and pairwise utilities `V`
  (`IsPolymatrix`); `V i j` is `U_{i,j}`.
* `explore γ π i = π_i^e = (1 − γ)π_i + (γ/|A_i|)·1` (Line 3).
* `edgePayment V i j a_i a_j = U_{i,j}(a_i, a_j) − min_{â_j} U_{i,j}(a_i, â_j)` is the transfer
  `p̃_{i→j}` of (6.1) when `i` played `a_i` and `j` played `a_j`.
* `estimate nbr V γ π s i` is `ũ_i` of (6.2) at the realized joint action `s = a^(t)`:
  `ũ_i(a_i) = (1/π_i^e(s_i)) ∑_{j∈N(i)} (U_{i,j}(s_i, s_j) + p̃_{j→i})` if `a_i = s_i`, else `0`,
  with `p̃_{j→i} = edgePayment V j i (s j) (s i)`.
* `alg1Step` is (6.3): `π_i ↦ Proj_{Δ_{A_i}}(π_i + η ũ_i)`.
* A run of `T` rounds is a history `w : Fin T → (∀ i, S i)`, `w k = a^(k+1)`.
  `alg1Pi … T w t` is `π^(t)` for `1 ≤ t ≤ T + 1`: `π^(1)` is uniform (the start of (5.3), which
  Algorithm 1's box does not restate) and `π^(t+1)` is the update with the sampled `a^(t)`.
  Values outside `1 ≤ t ≤ T + 1` are never used.
* `alg1Prob … T w = ∏_{t=1}^T ∏_i π_i^{e,(t)}(a_i^(t))` is the probability of the history: in
  round `t` the players sample independently from `π^{e,(t)}`, which depends on the earlier
  rounds. `alg1Expect … T F = ∑_w alg1Prob … T w · F w` is the expectation of a function `F` of
  the history over the randomness of sampling `a^(1), …, a^(T)`.
-/

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- The exploration policy `π^e_i = (1 − γ) π_i + (γ / |A_i|) 1` (Algorithm 1, Line 3). -/
noncomputable def explore (γ : ℝ) (π : ∀ i, S i → ℝ) : ∀ i, S i → ℝ :=
  fun i a => (1 - γ) * π i a + γ / (Fintype.card (S i) : ℝ)

/-- The transfer `p̃_{i→j} = U_{i,j}(a_i, a_j) − min_{â_j ∈ A_j} U_{i,j}(a_i, â_j)` (6.1). -/
def edgePayment (V : ∀ i j, S i → S j → ℝ) (i j : Fin N) (ai : S i) (aj : S j) : ℝ :=
  V i j ai aj - univ.inf' univ_nonempty (fun b : S j => V i j ai b)

/-- The importance-weighted estimate `ũ_i` of (6.2) at the realized joint action `s`. -/
noncomputable def estimate (nbr : Fin N → Finset (Fin N)) (V : ∀ i j, S i → S j → ℝ) (γ : ℝ)
    (π : ∀ i, S i → ℝ) (s : ∀ i, S i) : ∀ i, S i → ℝ :=
  fun i a =>
    if a = s i then
      (1 / explore γ π i (s i)) * ∑ j ∈ nbr i, (V i j (s i) (s j) + edgePayment V j i (s j) (s i))
    else 0

/-- One round of Algorithm 1 after sampling `s`: `π_i ↦ Proj_{Δ_{A_i}}(π_i + η ũ_i)` (6.3). -/
noncomputable def alg1Step (nbr : Fin N → Finset (Fin N)) (V : ∀ i j, S i → S j → ℝ)
    (η γ : ℝ) (π : ∀ i, S i → ℝ) (s : ∀ i, S i) : ∀ i, S i → ℝ :=
  fun i => projSimplex (fun a => π i a + η * estimate nbr V γ π s i a)

/-- The iterate `π^(t)` of Algorithm 1 along the history `w` (`w k = a^(k+1)`), `1 ≤ t ≤ T+1`. -/
noncomputable def alg1Pi (nbr : Fin N → Finset (Fin N)) (V : ∀ i j, S i → S j → ℝ)
    (η γ : ℝ) (T : ℕ) (w : Fin T → (∀ i, S i)) : ℕ → (∀ i, S i → ℝ)
  | 0 => uniformProfile
  | 1 => uniformProfile
  | (t + 2) =>
      if h : t < T then alg1Step nbr V η γ (alg1Pi nbr V η γ T w (t + 1)) (w ⟨t, h⟩)
      else alg1Pi nbr V η γ T w (t + 1)

/-- The probability of the history `w`: `∏_{t=1}^T ∏_i π_i^{e,(t)}(a_i^(t))`. -/
noncomputable def alg1Prob (nbr : Fin N → Finset (Fin N)) (V : ∀ i j, S i → S j → ℝ)
    (η γ : ℝ) (T : ℕ) (w : Fin T → (∀ i, S i)) : ℝ :=
  ∏ k : Fin T, AGT.profileProb (explore γ (alg1Pi nbr V η γ T w ((k : ℕ) + 1))) (w k)

/-- The expectation of `F` over the randomness of sampling `a^(1), …, a^(T)` in Algorithm 1. -/
noncomputable def alg1Expect (nbr : Fin N → Finset (Fin N)) (V : ∀ i j, S i → S j → ℝ)
    (η γ : ℝ) (T : ℕ) (F : (Fin T → (∀ i, S i)) → ℝ) : ℝ :=
  ∑ w, alg1Prob nbr V η γ T w * F w

end EqTransfers


