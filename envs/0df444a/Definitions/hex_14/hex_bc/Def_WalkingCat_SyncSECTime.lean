-- Prove2me | Definitions.hex_14.hex_bc.Def_WalkingCat_SyncSECTime
-- name    : WalkingCat_SyncSECTime
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:33.561143+00:00
-- url     : https://prove2.me/theorems/14bcbc57-facf-5875-8160-298894b7e8ae
-- title:
--   Synchronized SEC time $T_{\mathrm{SEC}}^{(N_{\mathrm{blk}})}=\mathbb E[\max_i C_i]$
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space and $N_{\mathrm{blk}}\ge1$ memory blocks, and let $C_i:\Omega\to\mathbb R$ be the completion time of block $i$ during one syndrome-extraction cycle (SEC). Because the blocks must remain synchronized, every block waits for the slowest one, and the **synchronized SEC time** is
--   $$T_{\mathrm{SEC}}^{(N_{\mathrm{blk}})}=\mathbb E\Big[\max_{1\le i\le N_{\mathrm{blk}}} C_i\Big].$$
--
--   This is the quantity bounded in Proposition 4, which shows that loss-triggered local reloading barely lengthens the SEC of a synchronized memory.
--
--   **Formalization Note** Blocks are indexed by $\mathrm{Fin}\,N$ with $N\neq0$, so the maximum is over a nonempty finite set; the expectation is the Bochner integral, which is meaningful when $\max_i C_i$ is integrable (Proposition 4 assumes what makes it so).
-- source:
--   arXiv:2604.19481v1, Sec. X C, Proposition 4 and its proof, pp. 32-33

import Mathlib

/-!
The synchronized SEC time of `N_blk` memory blocks, Tripier et al., arXiv:2604.19481v1,
Sec. X C, Proposition 4 and its proof, pp. 32-33.
-/

namespace WalkingCat

open MeasureTheory

/-- The synchronized ("average") SEC time `T_SEC^(N_blk)` of `N ≥ 1` memory blocks whose
completion times in one SEC are the random variables `C i` on the probability space `(Ω, P)`:
synchronization makes every block wait for the slowest one, so the synchronized SEC lasts
`max_i C i`, and `T_SEC^(N_blk)` is its expectation `E[max_i C_i]`. -/
noncomputable def syncSECTime {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ} [NeZero N]
    (C : Fin N → Ω → ℝ) : ℝ :=
  ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => C i ω) ∂P

end WalkingCat


