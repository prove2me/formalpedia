-- Prove2me | Definitions.hex_04.hex_ed.Def_ChanTomoPT_Weingarten
-- name    : ChanTomoPT_Weingarten
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:36.843486+00:00
-- url     : https://prove2.me/theorems/04ed73aa-a511-5955-99f7-4f32f3caabc8
-- title:
--   The Weingarten function $\mathrm{Wg}(\sigma,d)$ and the cycle traces $\operatorname{tr}_\sigma$ (Lemma 7.11)
-- statement:
--   $\mathrm{Wg}(\sigma,d)=G^{+}(\sigma,e)$ for the Gram matrix $G(\sigma,\tau)=d^{\#\mathrm{cycles}(\sigma\tau^{-1})}$ on $S_n$ ($G^+$ the pseudo-inverse; for $d\ge n$ it is the inverse); $\operatorname{tr}_\sigma(M_1,\dots,M_n)=\prod_{\text{cycles }C}\operatorname{tr}\prod_{i\in C}M_i$, the product along $i,\sigma(i),\sigma^2(i),\dots$.
--
--   **Formalization Note** The pseudo-inverse definition is the Weingarten function of [CŚ06] for every $d$ (Collins–Matsumoto 2017).
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 7.11, p. 71

import Mathlib
import Definitions.hex_8c.hex_4f.Def_ChanTomoPT_matrixNorms

open Matrix

namespace ChanTomoPT

/-!
# The Weingarten function and the cycle traces `tr_σ` (Section 7.1, Lemma 7.11)

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, Lemma 7.11, p. 71 ([CŚ06]).
-/

/-- The number of cycles of a permutation, fixed points included. -/
def numCycles {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : ℕ :=
  σ.cycleType.card + (Fintype.card α - σ.support.card)

/-- The Gram matrix `G(σ, τ) = d^{#cycles(σ τ⁻¹)}` on `S_n`. -/
def gramPerm (n d : ℕ) : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℂ :=
  Matrix.of fun σ τ => (d : ℂ) ^ numCycles (σ * τ⁻¹)

/-- The **Weingarten function** `Wg(σ, d)` of `U_d` on `S_n` ([CŚ06]):
`Wg(σ, d) = G⁺(σ, e)`, where `G⁺` is the Moore–Penrose pseudo-inverse of the Gram matrix
`G(σ, τ) = d^{#cycles(σ τ⁻¹)}`; then `G⁺(σ, τ) = Wg(σ τ⁻¹, d)`.

**Formalization Note.** For `d ≥ n`, `G` is invertible and `Wg` is the inverse of the Gram matrix;
for every `d` the pseudo-inverse is the Weingarten function of [CŚ06] (Collins–Matsumoto, *Weingarten
calculus via orthogonality relations*, 2017). The Gram matrix is real symmetric (a permutation and
its inverse have the same number of cycles), so `herPinv` is its Moore–Penrose pseudo-inverse. -/
noncomputable def Wg (n d : ℕ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  herPinv (gramPerm n d) σ 1

/-- `tr_σ(M_1, …, M_n) = ∏_{cycles C of σ} tr(∏_{i ∈ C} M_i)` (p. 71), the product inside each
cycle `(i, σ(i), σ²(i), …)` taken in that order.

**Formalization Note.** Written in coordinates:
`tr_σ(M) = ∑_{k : [n] → [d]} ∏_i (M_i)_{k_i, k_{σ(i)}}`; expanding `tr(M_i M_{σ(i)} ⋯)` cycle by
cycle gives exactly this sum. -/
def trPerm {n d : ℕ} (σ : Equiv.Perm (Fin n)) (M : Fin n → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ∑ k : Fin n → Fin d, ∏ i, M i (k i) (k (σ i))

end ChanTomoPT


