-- Prove2me | Definitions.hex_e8.hex_a0.Def_TransducerLCU_FiniteReuse
-- name    : TransducerLCU_FiniteReuse
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:30.887135+00:00
-- url     : https://prove2.me/theorems/e8a0d94e-46f5-5cc3-a549-1add13c8f33f
-- title:
--   The length-$N$ finite reuse recursion, $P_N$ (Eqs. (88), (91)) and $G_N(z)=\frac1N\sum_{k<N}z^k$
-- statement:
--   For $S=[D,E;B,T]$ and a length $N\ge1$ the reuse circuit feeds the public input $\psi/\sqrt N$ into $N$ successive applications of $S$ that share one private register, started at $0$:
--   $$q_0=0,\qquad o_j=\tfrac1{\sqrt N}D\psi+Eq_j,\qquad q_{j+1}=\tfrac1{\sqrt N}B\psi+Tq_j\quad(0\le j\le N-1)$$
--   (Eq. (88)). Then $P_N\psi=\frac1{\sqrt N}\sum_{j=0}^{N-1}o_j$ (Eq. (91)) is the upper-left block of the circuit (Eqs. (86)-(90)). Every $q_j$ and $o_j$ is linear in $\psi$ and is represented as a matrix. $G_N(T)=\frac1N\sum_{k=0}^{N-1}T^k$ (Eq. (92)).
-- source:
--   arXiv:2609.40073v1, Section 3.2, Eqs. (86)-(92), pp. 21-22

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer

open Matrix

noncomputable section

namespace TransducerLCU

/-!
# The length-`N` finite reuse circuit and `P_N` (Section 3.2, Eqs. (86)–(91))

arXiv:2609.40073v1, Section 3.2, Eqs. (86)–(92), pp. 21–22.

For `S = [D, E; B, T]` on `H_pub ⊕ H_priv` and `N ≥ 1`, the reuse circuit feeds the public input
`ψ/√N` into `N` successive applications of `S` sharing one private register that starts at `0`:

  `q_0 = 0`, `o_j = Dψ/√N + E q_j`, `q_{j+1} = Bψ/√N + T q_j`   (`0 ≤ j ≤ N − 1`, Eq. (88)),

and `P_N ψ = (1/√N) Σ_{j=0}^{N−1} o_j` (Eq. (91)) is the upper-left block of the circuit
(Eqs. (86)–(90)). Every `q_j`, `o_j` is linear in `ψ`; here they are matrices (`reuseQ`, `reuseO`).
`G_N(z) = (1/N) Σ_{k=0}^{N−1} z^k` (Eq. (92)) is evaluated at the matrix `T` (`reuseG`).
-/

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The private vector `q_j` (as a matrix in `ψ`) of the reuse recursion (88) of length `N`. -/
def reuseQ (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (N : ℕ) : ℕ → Matrix κ ι ℂ
  | 0 => 0
  | j + 1 => ((Real.sqrt N : ℂ)⁻¹) • bBlock S + tBlock S * reuseQ S N j

/-- The public output `o_j = Dψ/√N + E q_j` (Eq. (88)). -/
def reuseO (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (N j : ℕ) : Matrix ι ι ℂ :=
  ((Real.sqrt N : ℂ)⁻¹) • dBlock S + eBlock S * reuseQ S N j

/-- `P_N = (1/√N) Σ_{j=0}^{N−1} o_j` (Eq. (91)). -/
def reuseP (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (N : ℕ) : Matrix ι ι ℂ :=
  ((Real.sqrt N : ℂ)⁻¹) • ∑ j ∈ Finset.range N, reuseO S N j

/-- `G_N(T) = (1/N) Σ_{k=0}^{N−1} T^k` (Eq. (92)). -/
def reuseG (T : Matrix κ κ ℂ) (N : ℕ) : Matrix κ κ ℂ :=
  ((N : ℂ)⁻¹) • ∑ k ∈ Finset.range N, T ^ k

end TransducerLCU


