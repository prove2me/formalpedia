-- Prove2me | Definitions.hex_4f.hex_98.Def_InteractionPictureSim_RiemannSum
-- name    : InteractionPictureSim_RiemannSum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:10.978432+00:00
-- url     : https://prove2.me/theorems/4f989628-c232-513e-bc5a-5654808f0296
-- title:
--   Time-ordered Riemann sums $B_k=\sum_{0\le m_1<\cdots<m_k<M}H(m_kt/M)\cdots H(m_1t/M)$
-- statement:
--   For $H:\mathbb R\to\mathbb C^{N\times N}$, $t\in\mathbb R$, a number of time steps $M\in\mathbb N$ and an order $k$, with $\Delta=t/M$,
--   $$B_k=\sum_{0\le m_1<\cdots<m_k<M}H(m_k\Delta)\cdots H(m_1\Delta)$$
--   (`riemannDyson H t M k`): the sum over strictly increasing tuples, the factor with the largest index (latest time) on the left. $B_0=I$ and $B_k=0$ for $k>M$.
--
--   **Formalization Note** Appendix A's (A1) prints the index order $0\le m_k<\cdots<m_1<M$ with the same product, which is anti-time-ordered; Eq. (16), Lemma 5, (B11) and the proof of Lemma 12 use the time-ordered form defined here.
-- source:
--   Low, Wiebe, Hamiltonian Simulation in the Interaction Picture, arXiv:1805.00675v2, p. 6 (Eq. (16), Lemma 5); p. 17 ((A1), index order read as (16))

import Mathlib
import Definitions.hex_bc.hex_a6.Def_InteractionPictureSim_Dyson

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace InteractionPictureSim

open Classical in
/-- The time-ordered Riemann sum of Eq. (16) and Lemma 5 (p. 6), with `M` time steps of size
`Δ = t/M` sampled at the left endpoints `mΔ`:
`B_k = Σ_{0 ≤ m_1 < ⋯ < m_k < M} H(m_k t/M) ⋯ H(m_1 t/M)`.
A strictly increasing `m : Fin k → Fin M` is the tuple `(m_1, …, m_k)`; the product is taken with
the largest index on the left (`List.ofFn` of `j ↦ H(m_{k−j} t/M)`), i.e. later times to the left.
`B_0 = I` (one empty tuple) and `B_k = 0` for `k > M` (no tuple). -/
def riemannDyson {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (M k : ℕ) : Mat N :=
  ∑ m ∈ (Finset.univ.filter fun m : Fin k → Fin M => StrictMono m),
    (List.ofFn fun j : Fin k => H (((m (Fin.rev j) : ℕ) : ℝ) * t / M)).prod

end InteractionPictureSim


